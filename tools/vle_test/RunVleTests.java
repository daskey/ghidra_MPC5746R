// Runs VLE instructions with random register states in Ghidra's p-code emulator (PcodeEmulator,
// with the module's userop library) for tools/vle_test/vle_tests.py, which checks the results
// against an independent model.
//
// Encodings are random 16- and 32-bit words that Ghidra decodes as one of the mnemonics in
// the list (the decoding itself is checked against GNU objdump, see the module README). Each is run
// once per state from a fresh set of registers. Memory holds the test image (zeros, with the
// encodings 8 bytes apart from the start of the program) and, outside it, a pattern that the model
// reproduces; stores are recorded and then undone.
//
// Args: <mnemonics.txt> <results.tsv> <seed> <encodings per mnemonic> <states per encoding>
//       <random words to try>
//@category Test
import java.io.*;
import java.nio.file.*;
import java.util.*;

import ghidra.app.script.GhidraScript;
import ghidra.app.util.PseudoDisassembler;
import ghidra.app.util.PseudoInstruction;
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

	/**
	 * The p-code emulator with one thread. Memory it has not been given reads as {@link #memory},
	 * and the bytes each run stores are recorded.
	 */
	class Machine {
		final SortedSet<Long> stored = new TreeSet<>();
		final PcodeEmulator emulator =
			new PcodeEmulator(currentProgram.getLanguage(), new PcodeEmulationCallbacks<byte[]>() {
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
			});
		final PcodeThread<byte[]> thread = emulator.newThread();
		final PcodeArithmetic<byte[]> arithmetic = emulator.getArithmetic();

		void set(String name, long value) {
			Register r = register(name);
			thread.getState().setVar(r, arithmetic.fromConst(value, r.getMinimumByteSize()));
		}

		long get(String name) {
			byte[] value = thread.getState().getVar(register(name), Reason.INSPECT);
			return arithmetic.toLong(value, Purpose.INSPECT);
		}

		/** Run the instruction at the address in VLE mode; null if it completed, else why not */
		String step(long address) {
			stored.clear();
			thread.overrideCounter(ram.getAddress(address));
			thread.overrideContextWithDefault();
			try {
				thread.stepInstruction();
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
					String fault = machine.step(address.getOffset());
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
		println("Ran " + id + " tests of " + all.size() + " encodings");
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
