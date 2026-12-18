// Executes single instructions in Ghidra's p-code emulator (PcodeEmulator), or with the argument
// "jit" in its JIT-accelerated form (JitPcodeEmulator), for tools/lsp_test/lsp_tests.py.
// Input lines:  addr r0..r7 cr0..cr7 spefscr   (hex, tab separated)
// Output lines: addr status r0..r9 cr0..cr7 spefscr memdiff
//   memdiff: comma separated addr=byte for bytes of [memLo, memHi) that changed
// Args: <tests.tsv> <results.tsv> <memLo> <memHi> [pcode|jit]
//
// The tests lie 4 bytes apart, so for the JIT each distinct instruction word is copied once to a
// slot of its own, 8 bytes apart from SLOTS, with an empty inject after it that ends its passage,
// and each test runs the passage of its word once. The JIT reads memory at a constant address
// (rA=0) directly, without the emulator's callbacks, so the start of the image is copied into
// the emulator beforehand.
//@category Test
import java.io.*;
import java.lang.invoke.MethodHandles;
import java.util.*;

import ghidra.app.script.GhidraScript;
import ghidra.pcode.emu.PcodeEmulationCallbacks;
import ghidra.pcode.emu.PcodeEmulator;
import ghidra.pcode.emu.PcodeThread;
import ghidra.pcode.emu.jit.*;
import ghidra.pcode.emu.jit.JitPassage.AddrCtx;
import ghidra.pcode.emu.jit.gen.tgt.JitCompiledPassage.EntryPoint;
import ghidra.pcode.exec.PcodeArithmetic;
import ghidra.pcode.exec.PcodeArithmetic.Purpose;
import ghidra.pcode.exec.PcodeExecutorState;
import ghidra.pcode.exec.PcodeExecutorStatePiece;
import ghidra.pcode.exec.PcodeExecutorStatePiece.Reason;
import ghidra.pcode.exec.PcodeStateCallbacks;
import ghidra.program.model.address.*;
import ghidra.program.model.lang.Register;
import ghidra.program.model.mem.MemoryAccessException;

public class RunLspTests extends GhidraScript {
	/** The JIT's defaults, except that a passage holds one stride */
	static final JitConfiguration ONE_INSTRUCTION =
		new JitConfiguration(1, 5000, 1, true, true, true, true, false);

	/** For the JIT: the first of the slots the distinct instruction words run from */
	static final long SLOTS = 0x200000L;

	/** Where the JIT thread's stub passage is: an empty inject, never run */
	static final long STUB = 0x20000000L;

	/** For the JIT: the bytes from 0 copied into the emulator, which rA=0 loads read directly */
	static final int DIRECT = 0x1000;

	/**
	 * A JIT thread that translates no passage but the instruction's: an exit asks for the passage
	 * at its target, which the test never runs, and gets a stub.
	 */
	static class OneStepThread extends JitPcodeThread {
		/** The instruction under test */
		Address under;
		private EntryPoint stub;

		OneStepThread(String name, JitPcodeEmulator machine) {
			super(name, machine);
		}

		@Override
		public EntryPoint getEntry(AddrCtx pcCtx) {
			if (pcCtx.address.equals(under)) {
				return super.getEntry(pcCtx);
			}
			if (stub == null) {
				Address at = pcCtx.address.getNewAddress(STUB);
				inject(at, "");
				stub = super.getEntry(new AddrCtx(pcCtx.rvCtx, at));
			}
			return stub;
		}
	}

	private AddressSpace ram;
	private boolean jit;
	/** Bytes the current test stored */
	private final SortedSet<Long> stored = new TreeSet<>();
	private PcodeEmulator emulator;
	private PcodeThread<byte[]> thread;
	private PcodeArithmetic<byte[]> arithmetic;
	/** For the JIT: the slot of each instruction word it has run */
	private final Map<Integer, Address> slots = new HashMap<>();

	/** A fresh emulator whose memory is the imported test image until something stores to it */
	private void newEmulator() {
		PcodeEmulationCallbacks<byte[]> callbacks = new PcodeEmulationCallbacks<>() {
			@Override
			public <A, U> AddressSetView readUninitialized(PcodeThread<byte[]> t,
					PcodeExecutorStatePiece<A, U> piece, AddressSetView set, Reason reason) {
				PcodeExecutorStatePiece<A, byte[]> bytes =
					PcodeStateCallbacks.checkValueDomain(piece, byte[].class);
				if (bytes == null || set.isEmpty() ||
					!set.getMinAddress().getAddressSpace().equals(ram)) {
					return set; // registers start at zero
				}
				for (AddressRange range : set) {
					byte[] data = new byte[(int) range.getLength()];
					try {
						// outside the image (and in any gap) the bytes stay zero
						currentProgram.getMemory().getBytes(range.getMinAddress(), data);
					}
					catch (MemoryAccessException e) {
						// zeros
					}
					bytes.setVarInternal(ram, range.getMinAddress().getOffset(), data.length, data);
				}
				return new AddressSet();
			}

			@Override
			public <A, U> void dataWritten(PcodeThread<byte[]> t,
					PcodeExecutorStatePiece<A, U> piece, Address address, int length, U value) {
				if (address.getAddressSpace().equals(ram)) {
					for (int i = 0; i < length; i++) {
						stored.add(address.getOffset() + i);
					}
				}
			}
		};
		emulator = jit ? new JitPcodeEmulator(currentProgram.getLanguage(), ONE_INSTRUCTION,
			MethodHandles.lookup()) {
			@Override
			protected PcodeExecutorState<byte[]> createSharedState() {
				return new JitDefaultBytesPcodeExecutorState(language, callbacks.wrapFor(null));
			}

			@Override
			protected PcodeExecutorState<byte[]> createLocalState(PcodeThread<byte[]> t) {
				return new JitDefaultBytesPcodeExecutorState(language, callbacks.wrapFor(t));
			}

			@Override
			protected JitPcodeThread createThread(String name) {
				return new OneStepThread(name, this);
			}
		} : new PcodeEmulator(currentProgram.getLanguage(), callbacks);
		thread = emulator.newThread();
		arithmetic = emulator.getArithmetic();
		slots.clear();
		if (jit) {
			byte[] start = new byte[DIRECT];
			try {
				currentProgram.getMemory().getBytes(ram.getAddress(0), start);
			}
			catch (MemoryAccessException e) {
				throw new AssertionError(e);
			}
			emulator.getSharedState().setVar(ram, 0, start.length, true, start);
		}
	}

	/**
	 * For the JIT: the slot that runs the test instruction at the address. The first test of a
	 * word copies it there and puts an empty inject after it, which ends its passage.
	 */
	private Address slot(long addr) throws MemoryAccessException {
		int word = currentProgram.getMemory().getInt(ram.getAddress(addr));
		Address slot = slots.get(word);
		if (slot == null) {
			slot = ram.getAddress(SLOTS + 8L * slots.size());
			byte[] bytes = { (byte) (word >>> 24), (byte) (word >>> 16), (byte) (word >>> 8),
				(byte) word };
			emulator.getSharedState().setVar(slot, bytes.length, true, bytes);
			((JitPcodeThread) thread).inject(slot.add(4), "");
			slots.put(word, slot);
		}
		return slot;
	}

	private void set(Register r, long value) {
		thread.getState().setVar(r, arithmetic.fromConst(value, r.getMinimumByteSize()));
	}

	private long get(Register r) {
		return arithmetic.toLong(thread.getState().getVar(r, Reason.INSPECT), Purpose.INSPECT);
	}

	@Override
	protected void run() throws Exception {
		String[] args = getScriptArgs();
		long memLo = Long.parseLong(args[2], 16);
		long memHi = Long.parseLong(args[3], 16);
		jit = args.length > 4 && args[4].equals("jit");
		if (args.length > 4 && !args[4].equals("jit") && !args[4].equals("pcode")) {
			throw new IllegalArgumentException("Engine must be pcode or jit: " + args[4]);
		}
		ram = currentProgram.getAddressFactory().getDefaultAddressSpace();
		newEmulator();
		Register spefscr = currentProgram.getRegister("SPEFSCR");
		if (spefscr == null) {
			spefscr = currentProgram.getRegister("spr200");
		}
		println("SPEFSCR register: " + spefscr);
		Register[] gpr = new Register[10];
		for (int i = 0; i < gpr.length; i++) {
			gpr[i] = currentProgram.getRegister("r" + i);
		}
		Register[] cr = new Register[8];
		for (int i = 0; i < cr.length; i++) {
			cr[i] = currentProgram.getRegister("cr" + i);
		}
		int count = 0, errors = 0;
		try (BufferedReader in = new BufferedReader(new FileReader(args[0]));
				BufferedWriter out = new BufferedWriter(new FileWriter(args[1]), 1 << 20)) {
			String line;
			while ((line = in.readLine()) != null) {
				if ((count++ & 0xfff) == 0) {
					monitor.checkCancelled();
				}
				String[] f = line.split("\t");
				long addr = Long.parseLong(f[0], 16);
				for (int i = 0; i < 8; i++) {
					set(gpr[i], Long.parseLong(f[1 + i], 16));
				}
				set(gpr[8], 0x88888888L);
				set(gpr[9], 0x99999999L);
				for (int i = 0; i < 8; i++) {
					set(cr[i], Long.parseLong(f[9 + i], 16));
				}
				set(spefscr, Long.parseLong(f[17], 16));
				stored.clear();
				String status = "ok";
				try {
					if (thread instanceof OneStepThread one) {
						one.under = slot(addr);
						thread.overrideCounter(one.under);
						thread.overrideContextWithDefault();
						one.getEntry(new AddrCtx(one.getContext(), one.getCounter())).run();
					}
					else {
						thread.overrideCounter(ram.getAddress(addr));
						thread.overrideContextWithDefault();
						thread.stepInstruction();
					}
				}
				catch (Exception e) {
					status = "fault:" + e.getMessage();
					errors++;
				}
				StringBuilder sb = new StringBuilder();
				sb.append(f[0]).append('\t').append(status.replace('\t', ' ').replace('\n', ' '));
				for (Register r : gpr) {
					sb.append('\t').append(Long.toHexString(get(r)));
				}
				for (Register r : cr) {
					sb.append('\t').append(Long.toHexString(get(r)));
				}
				sb.append('\t').append(Long.toHexString(get(spefscr)));
				StringBuilder diff = new StringBuilder();
				for (long a : List.copyOf(stored)) {
					Address at = ram.getAddress(a);
					byte now = emulator.getSharedState().getVar(ram, a, 1, true, Reason.INSPECT)[0];
					byte before = 0;
					try {
						before = currentProgram.getMemory().getByte(at);
					}
					catch (MemoryAccessException e) {
						// zero outside the image
					}
					if (a >= memLo && a < memHi && now != before) {
						if (diff.length() > 0) {
							diff.append(',');
						}
						diff.append(Long.toHexString(a)).append('=')
								.append(Integer.toHexString(now & 0xff));
					}
					// put memory back for the next test
					emulator.getSharedState().setVar(ram, a, 1, true, new byte[] { before });
				}
				sb.append('\t').append(diff);
				out.write(sb.toString());
				out.write('\n');
				if (!status.equals("ok")) {
					newEmulator(); // a fault leaves the thread inside the instruction
				}
			}
		}
		println("tests=" + count + " errors=" + errors + " in " +
			(jit ? "JitPcodeEmulator, " + slots.size() + " passages" : "PcodeEmulator"));
	}
}
