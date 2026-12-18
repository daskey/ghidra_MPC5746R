// Executes single instructions in Ghidra's p-code emulator (PcodeEmulator) for
// tools/lsp_test/lsp_tests.py.
// Input lines:  addr r0..r7 cr0..cr7 spefscr   (hex, tab separated)
// Output lines: addr status r0..r9 cr0..cr7 spefscr memdiff
//   memdiff: comma separated addr=byte for bytes of [memLo, memHi) that changed
// Args: <tests.tsv> <results.tsv> <memLo> <memHi>
//@category Test
import java.io.*;
import java.util.*;

import ghidra.app.script.GhidraScript;
import ghidra.pcode.emu.PcodeEmulationCallbacks;
import ghidra.pcode.emu.PcodeEmulator;
import ghidra.pcode.emu.PcodeThread;
import ghidra.pcode.exec.PcodeArithmetic;
import ghidra.pcode.exec.PcodeArithmetic.Purpose;
import ghidra.pcode.exec.PcodeExecutorStatePiece;
import ghidra.pcode.exec.PcodeExecutorStatePiece.Reason;
import ghidra.pcode.exec.PcodeStateCallbacks;
import ghidra.program.model.address.*;
import ghidra.program.model.lang.Register;
import ghidra.program.model.mem.MemoryAccessException;

public class RunLspTests extends GhidraScript {
	private AddressSpace ram;
	/** Bytes the current test stored */
	private final SortedSet<Long> stored = new TreeSet<>();
	private PcodeEmulator emulator;
	private PcodeThread<byte[]> thread;
	private PcodeArithmetic<byte[]> arithmetic;

	/** A fresh emulator whose memory is the imported test image until something stores to it */
	private void newEmulator() {
		emulator = new PcodeEmulator(currentProgram.getLanguage(), new PcodeEmulationCallbacks<>() {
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
		});
		thread = emulator.newThread();
		arithmetic = emulator.getArithmetic();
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
				thread.overrideCounter(ram.getAddress(addr));
				thread.overrideContextWithDefault();
				String status = "ok";
				try {
					thread.stepInstruction();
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
		println("tests=" + count + " errors=" + errors);
	}
}
