// Runs VLE instructions with random register states in Ghidra's p-code emulator (PcodeEmulator,
// with the module's userop library) or its JIT-accelerated form (JitPcodeEmulator) for
// tools/vle_test/vle_tests.py, which checks the results against an independent model.
//
// Encodings are random 16- and 32-bit words that Ghidra decodes as one of the mnemonics in
// the list (the decoding itself is checked against GNU objdump, see the module README); X-form
// and EFPU2 words get more tries, and mfspr and mtspr words name mostly XER, LR and CTR, the
// special registers the state holds. Each is run once per state from a fresh set of registers.
// Memory holds the test image (zeros, with the encodings 8 bytes apart from the start of the
// program) and, outside it, a pattern that the model reproduces; stores are recorded and then
// undone.
//
// The JIT translates each instruction into a passage of its own and runs it once per state: an
// empty inject after the instruction ends the passage there, a counter stops a branch back to
// it, and the passages its exits lead to are not translated. It reads and writes memory at a
// constant address (d(0)) directly, without the emulator's callbacks, so the 64 KiB at each end
// of memory are filled beforehand and compared afterwards; elsewhere it reads and stores through
// the callbacks, as the interpreter does.
//
// Args: <mnemonics.txt> <results.tsv> <seed> <encodings per mnemonic> <states per encoding>
//       <random words to try> [pcode|jit]
//@category Test
import java.io.*;
import java.lang.invoke.MethodHandles;
import java.nio.file.*;
import java.util.*;

import ghidra.app.script.GhidraScript;
import ghidra.app.util.PseudoDisassembler;
import ghidra.app.util.PseudoInstruction;
import ghidra.generic.util.datastruct.SemisparseByteArray;
import ghidra.pcode.emu.PcodeEmulationCallbacks;
import ghidra.pcode.emu.PcodeEmulator;
import ghidra.pcode.emu.PcodeThread;
import ghidra.pcode.emu.jit.*;
import ghidra.pcode.emu.jit.JitBytesPcodeExecutorStatePiece.JitBytesPcodeExecutorStateSpace;
import ghidra.pcode.emu.jit.JitPassage.AddrCtx;
import ghidra.pcode.emu.jit.gen.tgt.JitCompiledPassage.EntryPoint;
import ghidra.pcode.exec.PcodeArithmetic;
import ghidra.pcode.exec.PcodeArithmetic.Purpose;
import ghidra.pcode.exec.PcodeExecutorState;
import ghidra.pcode.exec.PcodeExecutorStatePiece;
import ghidra.pcode.exec.PcodeExecutorStatePiece.Reason;
import ghidra.pcode.exec.PcodeStateCallbacks;
import ghidra.pcode.exec.SuspendedPcodeExecutionException;
import ghidra.program.model.address.*;
import ghidra.program.model.lang.Register;

public class RunVleTests extends GhidraScript {

	static final String[] STATE = stateNames();

	private AddressSpace ram;
	private long imageBase;
	/** The test image: what memory holds at the program's addresses before any store */
	private byte[] image;

	static String[] stateNames() {
		List<String> names = new ArrayList<>();
		for (int i = 0; i < 32; i++) {
			names.add("r" + i);
		}
		for (int i = 0; i < 8; i++) {
			names.add("cr" + i);
		}
		names.addAll(List.of("xer_so", "xer_ov", "xer_ca", "LR", "CTR"));
		return names.toArray(new String[0]);
	}

	/** Contents of memory outside the test image; vle_model.pattern must agree. */
	static byte pattern(long address) {
		int h = (int) address * 0x9E3779B1;
		return (byte) (h >>> 24);
	}

	/** What memory holds before any store: the test image, and the pattern outside it */
	byte memory(long address) {
		long offset = (address & 0xffffffffL) - imageBase;
		return offset >= 0 && offset < image.length ? image[(int) offset] : pattern(address);
	}

	/** Which emulator runs the instructions: "pcode" (PcodeEmulator) or "jit" (JitPcodeEmulator) */
	private String engine = "pcode";

	/** The JIT's defaults, except that a passage holds one stride */
	static final JitConfiguration ONE_INSTRUCTION =
		new JitConfiguration(1, 5000, 1, true, true, true, true, false);

	/** Where the JIT thread's stub passage is: an empty inject, never run */
	static final long STUB = 0x20000000L;

	/**
	 * A JIT thread for one instruction at a time. It stops at the first basic block after the
	 * instruction completes, and it translates no passage but the instruction's: an exit asks
	 * for the passage at its target, which the test never runs, and gets a stub.
	 */
	static class OneStepThread extends JitPcodeThread {
		/** Whether the instruction under test branches to itself */
		boolean toItself;
		boolean started;
		/** The instruction under test */
		Address under;
		private EntryPoint stub;

		OneStepThread(String name, JitPcodeEmulator machine) {
			super(name, machine);
		}

		/**
		 * Called before each basic block with the number of instructions that start in it. The
		 * passage's first block starts the instruction. For an instruction that branches to
		 * itself, a later block that starts one is either that branch, taken, or the inject after
		 * the instruction, and the run stops there, on the block's address. (Any other
		 * instruction runs on to the inject, which may share a block with its last ops.)
		 */
		@Override
		public void count(int instructions, int trailingOps) {
			if (toItself && instructions > 0 && started) {
				throw new SuspendedPcodeExecutionException(null, null);
			}
			started |= instructions > 0;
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

	/** Blocks of memory the JIT may read or write directly: those d(0) reaches, and a margin */
	static final long[] DIRECT_BLOCKS = directBlocks();

	static long[] directBlocks() {
		int size = SemisparseByteArray.BLOCK_SIZE;
		int n = 0x10000 / size;
		long[] blocks = new long[2 * n];
		for (int i = 0; i < n; i++) {
			blocks[i] = (long) i * size;
			blocks[n + i] = 0xffff0000L + (long) i * size;
		}
		return blocks;
	}

	/**
	 * The emulator with one thread. Memory it has not been given reads as {@link #memory}, and the
	 * bytes each run stores are recorded.
	 */
	class Machine {
		final SortedSet<Long> stored = new TreeSet<>();
		final PcodeEmulationCallbacks<byte[]> callbacks = new PcodeEmulationCallbacks<byte[]>() {
				@Override
				public <A, U> AddressSetView readUninitialized(PcodeThread<byte[]> thread,
						PcodeExecutorStatePiece<A, U> piece, AddressSetView set, Reason reason) {
					PcodeExecutorStatePiece<A, byte[]> bytes =
						PcodeStateCallbacks.checkValueDomain(piece, byte[].class);
					if (bytes == null || set.isEmpty() ||
						!set.getMinAddress().getAddressSpace().equals(ram)) {
						return set; // registers start at zero
					}
					for (AddressRange range : set) {
						long start = range.getMinAddress().getOffset();
						byte[] data = new byte[(int) range.getLength()];
						for (int i = 0; i < data.length; i++) {
							data[i] = memory(start + i);
						}
						bytes.setVarInternal(ram, start, data.length, data);
					}
					return new AddressSet();
				}

				@Override
				public <A, U> void dataWritten(PcodeThread<byte[]> thread,
						PcodeExecutorStatePiece<A, U> piece, Address address, int length,
						U value) {
					if (address.getAddressSpace().equals(ram)) {
						for (int i = 0; i < length; i++) {
							stored.add((address.getOffset() + i) & 0xffffffffL);
						}
					}
				}
			};
		final PcodeEmulator emulator = engine.equals("jit") ? jit()
				: new PcodeEmulator(currentProgram.getLanguage(), callbacks);
		final PcodeThread<byte[]> thread = emulator.newThread();
		final PcodeArithmetic<byte[]> arithmetic = emulator.getArithmetic();
		/** For the JIT: the blocks it may access directly, and what each held before the run */
		final Map<Long, byte[]> direct = new TreeMap<>();
		final Map<Long, byte[]> before = new TreeMap<>();

		Machine() {
			if (emulator instanceof JitPcodeEmulator) {
				JitBytesPcodeExecutorStateSpace space =
					((JitDefaultBytesPcodeExecutorState) emulator.getSharedState()).getForSpace(ram);
				int size = SemisparseByteArray.BLOCK_SIZE;
				for (long block : DIRECT_BLOCKS) {
					byte[] data = new byte[size];
					for (int i = 0; i < size; i++) {
						data[i] = memory(block + i);
					}
					space.write(block, data, 0, size);
					direct.put(block, space.getDirect(block));
					before.put(block, data);
				}
				stored.clear();
			}
		}

		/** The JIT emulator, with the callbacks its public constructor leaves out */
		private PcodeEmulator jit() {
			return new JitPcodeEmulator(currentProgram.getLanguage(), ONE_INSTRUCTION,
				MethodHandles.lookup()) {
				@Override
				protected PcodeExecutorState<byte[]> createSharedState() {
					return new JitDefaultBytesPcodeExecutorState(language, callbacks.wrapFor(null));
				}

				@Override
				protected PcodeExecutorState<byte[]> createLocalState(PcodeThread<byte[]> thread) {
					return new JitDefaultBytesPcodeExecutorState(language, callbacks.wrapFor(thread));
				}

				@Override
				protected JitPcodeThread createThread(String name) {
					return new OneStepThread(name, this);
				}
			};
		}

		/** Addresses that hold an empty inject, so a passage ends before them */
		final Set<Long> stops = new HashSet<>();

		void set(String name, long value) {
			Register r = register(name);
			thread.getState().setVar(r, arithmetic.fromConst(value, r.getMinimumByteSize()));
		}

		long get(String name) {
			byte[] value = thread.getState().getVar(register(name), Reason.INSPECT);
			return arithmetic.toLong(value, Purpose.INSPECT);
		}

		/** Run the instruction at its address in VLE mode; null if it completed, else why not */
		String step(PseudoInstruction instruction) {
			long address = instruction.getAddress().getOffset();
			stored.clear();
			thread.overrideCounter(ram.getAddress(address));
			thread.overrideContextWithDefault();
			try {
				if (thread instanceof OneStepThread jit) {
					// the passage is this one instruction: whatever its length, the next address
					// holds an empty inject, which ends the stride and exits there
					for (long next : new long[] { address + 2, address + 4 }) {
						if (stops.add(next)) {
							jit.inject(ram.getAddress(next), "");
						}
					}
					jit.started = false;
					jit.under = ram.getAddress(address);
					jit.toItself = Arrays.asList(instruction.getFlows()).contains(jit.under);
					try {
						jit.getEntry(new AddrCtx(jit.getContext(), jit.getCounter())).run();
					}
					catch (SuspendedPcodeExecutionException e) {
						// a branch to itself, taken, or its end: stopped there
					}
				}
				else {
					thread.stepInstruction();
				}
				return null;
			}
			catch (Exception e) {
				return e.getMessage() == null ? e.toString() : e.getMessage();
			}
		}

		long pc() {
			return thread.getCounter().getOffset();
		}

		/** The bytes the last run stored, in address order; memory is then as it was */
		SortedMap<Long, Integer> takeStores() {
			// the JIT's direct stores raise no callback: compare the blocks it may store to
			direct.forEach((block, bytes) -> {
				byte[] was = before.get(block);
				int i = Arrays.mismatch(bytes, was);
				while (i >= 0) {
					stored.add(block + i);
					int next = Arrays.mismatch(bytes, i + 1, bytes.length, was, i + 1, was.length);
					i = next < 0 ? -1 : i + 1 + next;
				}
			});
			SortedMap<Long, Integer> values = new TreeMap<>();
			for (long a : stored) {
				byte[] b = emulator.getSharedState().getVar(ram, a, 1, true, Reason.INSPECT);
				values.put(a, b[0] & 0xff);
			}
			for (long a : values.keySet()) {
				emulator.getSharedState().setVar(ram, a, 1, true, new byte[] { memory(a) });
			}
			stored.clear();
			return values;
		}
	}

	static String emulatorName(PcodeEmulator emulator) {
		return emulator instanceof JitPcodeEmulator ? "JitPcodeEmulator" : "PcodeEmulator";
	}

	Register register(String name) {
		Register r = currentProgram.getLanguage().getRegister(name);
		if (r == null) {
			throw new IllegalArgumentException("No register " + name);
		}
		return r;
	}

	@Override
	protected void run() throws Exception {
		String[] args = getScriptArgs();
		Set<String> wanted = new TreeSet<>();
		for (String line : Files.readAllLines(Path.of(args[0]))) {
			if (!line.isBlank() && !line.startsWith("#")) {
				wanted.add(line.trim());
			}
		}
		Random rng = new Random(Long.parseLong(args[2]));
		int perMnemonic = Integer.parseInt(args[3]);
		int states = Integer.parseInt(args[4]);
		long attempts = Long.parseLong(args[5]);
		engine = args.length > 6 ? args[6] : "pcode";
		if (!engine.equals("pcode") && !engine.equals("jit")) {
			throw new IllegalArgumentException("Engine must be pcode or jit: " + engine);
		}
		ram = currentProgram.getAddressFactory().getDefaultAddressSpace();

		// Collect encodings: decode random words at an aligned address.
		Address codeBase = currentProgram.getMinAddress();
		PseudoDisassembler pd = new PseudoDisassembler(currentProgram);
		Map<String, List<byte[]>> encodings = new TreeMap<>();
		Set<String> seen = new HashSet<>();
		byte[] word = new byte[4];
		for (long i = 0; i < attempts; i++) {
			if ((i & 0xffff) == 0) {
				monitor.checkCancelled();
			}
			rng.nextBytes(word);
			// X-form (opcode 31) and EFPU2 (opcode 4) instructions are a small share of
			// random words; give them more tries
			int major = rng.nextInt(4);
			if (major < 2) {
				word[0] = (byte) ((major == 0 ? 31 : 4) << 2 | (word[0] & 3));
				if (rng.nextInt(4) == 0) {
					// operand fields zero, as in single-operand forms (mfcr, efsabs, ...)
					word[1] &= (byte) 0xe0;
					word[2] &= 0x07;
				}
			}
			if (major == 0 && rng.nextInt(16) == 0) {
				// mfspr or mtspr of XER, LR or CTR, the special registers the state holds, or
				// now and then of any other; the field holds the SPR number's halves swapped
				int spr = rng.nextInt(4) == 0 ? rng.nextInt(1024) : new int[] { 1, 8, 9 }[rng.nextInt(3)];
				int w = 31 << 26 | rng.nextInt(32) << 21 | ((spr & 0x1f) << 5 | spr >> 5) << 11 |
					(rng.nextBoolean() ? 339 : 467) << 1;
				for (int k = 0; k < 4; k++) {
					word[k] = (byte) (w >>> (24 - 8 * k));
				}
			}
			PseudoInstruction instruction;
			try {
				instruction = pd.disassemble(codeBase, word);
			}
			catch (Exception e) {
				continue;
			}
			if (instruction == null) {
				continue;
			}
			String mnemonic = instruction.getMnemonicString();
			List<byte[]> list = encodings.computeIfAbsent(mnemonic, m -> new ArrayList<>());
			if (!wanted.contains(mnemonic) || list.size() >= perMnemonic) {
				continue;
			}
			byte[] bytes = Arrays.copyOf(word, instruction.getLength());
			if (seen.add(HexFormat.of().formatHex(bytes))) {
				list.add(bytes);
			}
		}
		for (String m : wanted) {
			if (encodings.getOrDefault(m, List.of()).isEmpty()) {
				println("No encoding found for " + m);
			}
		}

		// Lay the encodings out 8 bytes apart and run them.
		List<byte[]> all = new ArrayList<>();
		encodings.forEach((m, list) -> {
			if (wanted.contains(m)) {
				all.addAll(list);
			}
		});
		long size = currentProgram.getMemory().getSize();
		if (all.size() * 8L > size) {
			throw new IllegalArgumentException("Test image too small for " + all.size() + " encodings");
		}
		imageBase = codeBase.getOffset();
		image = new byte[(int) size];
		for (int n = 0; n < all.size(); n++) {
			System.arraycopy(all.get(n), 0, image, 8 * n, all.get(n).length);
		}
		Machine machine = new Machine();
		PseudoDisassembler check = new PseudoDisassembler(currentProgram);
		int id = 0;
		try (BufferedWriter out = new BufferedWriter(new FileWriter(args[1]), 1 << 20)) {
			out.write("id\taddress\tbytes\tmnemonic\toperands\tstatus\t" + String.join("\t", STATE) + "\t" +
				String.join("\t", Arrays.stream(STATE).map(s -> "out_" + s).toList()) +
				"\tout_pc\tmemory\n");
			for (int n = 0; n < all.size(); n++) {
				Address address = codeBase.add(8L * n);
				PseudoInstruction instruction = check.disassemble(address, Arrays.copyOf(all.get(n), 4));
				StringBuilder operands = new StringBuilder();
				for (int i = 0; i < instruction.getNumOperands(); i++) {
					if (i > 0) {
						operands.append('|');
					}
					operands.append(instruction.getDefaultOperandRepresentation(i));
				}
				String mnemonic = instruction.getMnemonicString();
				for (int s = 0; s < states; s++) {
					monitor.checkCancelled();
					long[] initial = randomState(rng, mnemonic);
					for (int i = 0; i < STATE.length; i++) {
						machine.set(STATE[i], initial[i]);
					}
					String fault = machine.step(instruction);
					String status = fault == null ? "ok" : "fault:" + fault;
					StringBuilder line = new StringBuilder();
					line.append(id++).append('\t').append(address).append('\t')
							.append(HexFormat.of().formatHex(all.get(n))).append('\t')
							.append(mnemonic).append('\t').append(operands).append('\t')
							.append(status.replace('\t', ' ').replace('\n', ' '));
					for (long v : initial) {
						line.append('\t').append(Long.toHexString(v));
					}
					for (String r : STATE) {
						line.append('\t').append(Long.toHexString(machine.get(r)));
					}
					line.append('\t').append(Long.toHexString(machine.pc()));
					StringBuilder memory = new StringBuilder();
					machine.takeStores().forEach((a, v) -> {
						if (memory.length() > 0) {
							memory.append(',');
						}
						memory.append(Long.toHexString(a)).append('=').append(String.format("%02x", v));
					});
					line.append('\t').append(memory.length() > 0 ? memory : "-");
					out.write(line.append('\n').toString());
					if (fault != null) {
						// a fault leaves the thread inside the instruction; start over for the next state
						machine = new Machine();
					}
				}
			}
		}
		println("Ran " + id + " tests of " + all.size() + " encodings in " +
			emulatorName(machine.emulator));
	}

	/** Single-precision encodings at the edges of the EFPU2's rules */
	private static final long[] FLOAT_EDGE = { 0x00000000L, 0x80000000L, // zeros
		0x00000001L, 0x007fffffL, 0x80400000L, // denormals
		0x7f800000L, 0xff800000L, 0x7fc00000L, 0xffffffffL, 0x7f800001L, // infinities, NaNs
		0x7f7fffffL, 0xff7fffffL, 0x7f000000L, 0x00800000L, 0x80800000L, 0x00800001L, // extremes
		0x3f800000L, 0xbf800000L, 0x3f000000L, 0xbf000000L, 0x3f7fffffL, 0xbf7fffffL, // +-1, +-0.5
		0x3fc00000L, 0xc0200000L, 0x40600000L, 0x4afffffeL, 0x4affffffL, // halfway between integers
		0x4f000000L, 0xcf000000L, 0x4effffffL, 0xcf000001L, 0x4f800000L, 0x4f7fffffL }; // 2^31, 2^32

	private static final long[] EDGE = { 0, 1, 2, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x10000,
		0x7fffffffL, 0x80000000L, 0x80000001L, 0xfffffffeL, 0xffffffffL, 0x1f, 0x20, 0x21 };

	/** r0-r31, cr0-cr7, xer_so, xer_ov, xer_ca, LR, CTR */
	private static long[] randomState(Random rng, String mnemonic) {
		long[] s = new long[STATE.length];
		boolean floats = mnemonic.startsWith("efs");
		for (int i = 0; i < 32; i++) {
			double k = rng.nextDouble();
			if (floats) {
				if (k < 0.1) {
					s[i] = EDGE[rng.nextInt(EDGE.length)]; // for the conversions from integers
				}
				else if (k < 0.3) {
					s[i] = FLOAT_EDGE[rng.nextInt(FLOAT_EDGE.length)];
				}
				else if (k < 0.45) {
					s[i] = rng.nextInt() & 0xffffffffL; // any exponent: overflow and underflow
				}
				else {
					// normal single-precision values of varied magnitude and sign
					float f = (float) ((rng.nextDouble() * 2 - 1) * Math.pow(10, rng.nextInt(13) - 6));
					s[i] = Float.floatToRawIntBits(f) & 0xffffffffL;
				}
			}
			else if (k < 0.3) {
				s[i] = EDGE[rng.nextInt(EDGE.length)];
			}
			else if (k < 0.5) {
				s[i] = rng.nextInt(64); // shift counts, small indexes
			}
			else if (k < 0.7) {
				s[i] = (rng.nextInt(0x10000) - 0x8000) & 0xffffffffL;
			}
			else {
				s[i] = rng.nextInt() & 0xffffffffL;
			}
		}
		for (int i = 0; i < 8; i++) {
			s[32 + i] = rng.nextInt(16);
		}
		s[40] = rng.nextInt(2);
		s[41] = rng.nextInt(2);
		s[42] = rng.nextInt(2);
		s[43] = (rng.nextInt() & 0xfffffffeL);
		s[44] = rng.nextInt(4) == 0 ? rng.nextInt(3) : rng.nextInt() & 0xffffffffL; // CTR near 1
		return s;
	}
}
