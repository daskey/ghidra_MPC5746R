// Runs instructions whose semantics are p-code operations (userops) in Ghidra's PcodeEmulator
// and checks what this extension's userop library (mpc5746r.e200) makes them do: MSR[EE]
// writes, interrupt returns, barriers, the MPU table, decorated storage, traps and system calls,
// dcbz, the performance monitor registers and the half-precision conversions.
//
// Each case decodes its instruction words with the current program's language and checks the
// mnemonic first, so a case cannot pass on a different instruction. Run it on a blank program
// of PowerPC:BE:32:VLE-e200 (see README.md). It prints one line per failed check and a total,
// and fails the script if a check failed.
//@category Test
import java.math.BigInteger;
import java.util.*;

import ghidra.app.plugin.processors.sleigh.SleighLanguage;
import ghidra.app.script.GhidraScript;
import ghidra.app.util.PseudoDisassembler;
import ghidra.app.util.PseudoInstruction;
import ghidra.pcode.emu.PcodeEmulator;
import ghidra.pcode.emu.PcodeThread;
import ghidra.pcode.exec.*;
import ghidra.program.model.address.Address;
import ghidra.program.model.address.AddressSpace;
import ghidra.program.model.lang.Register;

public class RunUseropTests extends GhidraScript {
	static final long CODE = 0x10000000L;
	static final long DATA = 0x40000000L;

	private SleighLanguage language;
	private AddressSpace ram;
	private int checks;
	private final List<String> failures = new ArrayList<>();

	/** One emulator with one thread, the code at CODE */
	class Machine {
		final PcodeEmulator emulator = new PcodeEmulator(language);
		final PcodeThread<byte[]> thread = emulator.newThread();
		final BytesPcodeArithmetic arithmetic = BytesPcodeArithmetic.forLanguage(language);
		boolean interrupted;
		int programs;

		/**
		 * Put the instruction words in memory and the PC on them: at CODE, then 0x100 further on
		 * for each later program, since the emulator keeps what it decoded at an address.
		 */
		Machine code(String name, String mnemonic, int... words) throws Exception {
			byte[] bytes = encode(words);
			PseudoInstruction instruction = new PseudoDisassembler(currentProgram)
					.disassemble(currentProgram.getMinAddress(), bytes);
			String decoded = instruction == null ? "(nothing)" : instruction.getMnemonicString();
			check(name, "decodes as " + mnemonic, decoded.equals(mnemonic), decoded);
			long address = CODE + 0x100L * programs++;
			write(address, bytes);
			thread.overrideCounter(ram.getAddress(address));
			thread.overrideContextWithDefault();
			return this;
		}

		Machine set(String register, long value) {
			Register r = register(register);
			thread.getState().setVar(r, arithmetic.fromConst(value, r.getMinimumByteSize()));
			return this;
		}

		long get(String register) {
			Register r = register(register);
			byte[] value = thread.getState().getVar(r, PcodeExecutorStatePiece.Reason.INSPECT);
			return arithmetic.toLong(value, PcodeArithmetic.Purpose.INSPECT);
		}

		void write(long address, byte[] bytes) {
			emulator.getSharedState().setVar(ram, address, bytes.length, true, bytes);
		}

		long read(long address, int size) {
			byte[] bytes = emulator.getSharedState()
					.getVar(ram, address, size, true, PcodeExecutorStatePiece.Reason.INSPECT);
			return new BigInteger(1, bytes).longValue();
		}

		/** Step one instruction; true if it stopped on a software interrupt (emu_swi) */
		Machine step() {
			try {
				thread.stepInstruction();
				interrupted = false;
			}
			catch (InterruptPcodeExecutionException e) {
				interrupted = true;
			}
			return this;
		}

		long pc() {
			return thread.getCounter().getOffset();
		}
	}

	Register register(String name) {
		Register r = language.getRegister(name);
		if (r == null) {
			throw new IllegalArgumentException("No register " + name);
		}
		return r;
	}

	static byte[] encode(int... words) {
		// A word below 0x10000 is a 16-bit instruction
		int length = 0;
		for (int w : words) {
			length += (w & 0xFFFF0000) == 0 ? 2 : 4;
		}
		byte[] bytes = new byte[length];
		int i = 0;
		for (int w : words) {
			if ((w & 0xFFFF0000) == 0) {
				bytes[i++] = (byte) (w >> 8);
				bytes[i++] = (byte) w;
			}
			else {
				for (int s = 24; s >= 0; s -= 8) {
					bytes[i++] = (byte) (w >> s);
				}
			}
		}
		return bytes;
	}

	void check(String name, String what, boolean ok, Object actual) {
		checks++;
		if (!ok) {
			failures.add(name + ": expected " + what + ", got " + actual);
		}
	}

	void expect(String name, String what, long actual, long expected) {
		check(name, what + " = 0x" + Long.toHexString(expected), actual == expected,
			"0x" + Long.toHexString(actual));
	}

	@Override
	protected void run() throws Exception {
		language = (SleighLanguage) currentProgram.getLanguage();
		ram = language.getDefaultSpace();

		PcodeUseropLibrary<byte[]> library = PcodeUseropLibraryFactory
				.createUseropLibraryForLanguage(language,
					BytesPcodeArithmetic.forLanguage(language));
		check("library", "wrteei's userop in the language's libraries",
			library.getUserops().containsKey("WriteExternalEnableImmediate"),
			library.getUserops().keySet());

		msr();
		interruptReturns();
		barriers();
		softwareInterrupts();
		decoratedStorage();
		cache();
		mpu();
		performanceMonitor();
		halfPrecision();

		for (String failure : failures) {
			println("FAIL " + failure);
		}
		println("%d checks, %d failed".formatted(checks, failures.size()));
		if (!failures.isEmpty()) {
			throw new AssertionError(failures.size() + " userop checks failed");
		}
	}

	void msr() throws Exception {
		Machine m = new Machine().code("wrteei 1", "wrteei", 0x7C008146).set("MSR", 0x1000).step();
		expect("wrteei 1", "MSR", m.get("MSR"), 0x9000);
		expect("wrteei 1", "next PC", m.pc(), CODE + 4);
		m = new Machine().code("wrteei 0", "wrteei", 0x7C000146).set("MSR", 0xFFFFFFFFL).step();
		expect("wrteei 0", "MSR", m.get("MSR"), 0xFFFF7FFFL);
		m = new Machine().code("wrtee r3", "wrtee", 0x7C600106)
				.set("MSR", 0x1000)
				.set("r3", 0xFFFFFFFFL)
				.step();
		expect("wrtee r3", "MSR", m.get("MSR"), 0x9000);
		m = new Machine().code("wrtee r3", "wrtee", 0x7C600106)
				.set("MSR", 0x9000)
				.set("r3", 0x7FFF)
				.step();
		expect("wrtee r3 (EE clear)", "MSR", m.get("MSR"), 0x1000);
	}

	void interruptReturns() throws Exception {
		String[][] returns = { { "se_rfi", "8", "SRR0", "SRR1" },
			{ "se_rfci", "9", "CSRR0", "CSRR1" }, { "se_rfdi", "10", "DSRR0", "DSRR1" },
			{ "se_rfmci", "11", "MCSRR0", "MCSRR1" }, { "se_rfgi", "12", "spr17a", "spr17b" } };
		for (String[] r : returns) {
			Machine m = new Machine().code(r[0], r[0], Integer.parseInt(r[1]))
					.set("MSR", 0x8000)
					.set(r[2], 0x00ABCDE0L)
					.set(r[3], 0x00029200L)
					.step();
			expect(r[0], "MSR", m.get("MSR"), 0x00029200L);
			expect(r[0], "PC", m.pc(), 0x00ABCDE0L);
		}
	}

	void barriers() throws Exception {
		// se_isync, sync (msync), mbar 1, mbar 0 (eieio) and mpusync change nothing but the PC
		int[] barriers = { 0x0001, 0x7C0004AC, 0x7C2006AC, 0x7C0006AC, 0x7E00046C };
		for (int word : barriers) {
			PseudoInstruction decoded = new PseudoDisassembler(currentProgram)
					.disassemble(currentProgram.getMinAddress(), encode(word));
			String mnemonic = decoded == null ? "(nothing)" : decoded.getMnemonicString();
			Machine m = new Machine().code(mnemonic, mnemonic, word).set("r3", 5).step();
			check(mnemonic, "no interrupt", !m.interrupted, "an interrupt");
			expect(mnemonic, "next PC", m.pc(), CODE + ((word & 0xFFFF0000) == 0 ? 2 : 4));
			expect(mnemonic, "r3", m.get("r3"), 5);
		}
	}

	void softwareInterrupts() throws Exception {
		Object[][] interrupts = { { "se_sc", 0x0002 }, { "e_sc", 0x7C000048 },
			{ "se_illegal", 0x0000 }, { "wait", 0x7C00007C } };
		for (Object[] i : interrupts) {
			Machine m = new Machine().code((String) i[0], (String) i[0], (Integer) i[1]).step();
			check((String) i[0], "an interrupt", m.interrupted, "none");
		}
		// tweq r3,r4 (tw 4) traps when r3 == r4, twlt (16) when r3 < r4 signed, twllt (2)
		// when r3 < r4 unsigned
		Machine m = new Machine().code("tweq (equal)", "tweq", 0x7C832008)
				.set("r3", 7)
				.set("r4", 7)
				.step();
		check("tweq (equal)", "an interrupt", m.interrupted, "none");
		m = new Machine().code("tweq (different)", "tweq", 0x7C832008)
				.set("r3", 7)
				.set("r4", 8)
				.step();
		check("tweq (different)", "no interrupt", !m.interrupted, "an interrupt");
		expect("tweq (different)", "next PC", m.pc(), CODE + 4);
		m = new Machine().code("twlt (signed less)", "twlt", 0x7E032008)
				.set("r3", 0xFFFFFFFFL)
				.set("r4", 1)
				.step();
		check("twlt (signed less)", "an interrupt", m.interrupted, "none");
		m = new Machine().code("twllt (unsigned less)", "twllt", 0x7C432008)
				.set("r3", 0xFFFFFFFFL)
				.set("r4", 1)
				.step();
		check("twllt (unsigned less)", "no interrupt", !m.interrupted, "an interrupt");
	}

	void decoratedStorage() throws Exception {
		byte[] data = { 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, (byte) 0x88 };
		Object[][] loads = { { "lbdx", 0x7C642C06, 0x55L }, { "lhdx", 0x7C642C46, 0x5566L },
			{ "lwdx", 0x7C642C86, 0x55667788L }, { "lbdcbx", 0x7C642C04, 0x55L },
			{ "lhdcbx", 0x7C642C44, 0x5566L }, { "lwdcbx", 0x7C642C84, 0x55667788L } };
		for (Object[] l : loads) {
			Machine m = new Machine().code((String) l[0], (String) l[0], (Integer) l[1])
					.set("r3", 0xFFFFFFFFL)
					.set("r4", 0x5000005AL)
					.set("r5", DATA + 4);
			m.write(DATA, data);
			m.step();
			expect((String) l[0], "r3", m.get("r3"), (Long) l[2]);
			expect((String) l[0], "the word at rB", m.read(DATA + 4, 4), 0x55667788L);
		}
		Object[][] stores = { { "stbdx", 0x7C642D06, 1, 0x11223344AA667788L },
			{ "sthdx", 0x7C642D46, 2, 0x11223344A9AA7788L },
			{ "stwdx", 0x7C642D86, 4, 0x11223344A7A8A9AAL },
			{ "stbdcbx", 0x7C642D04, 1, 0x11223344AA667788L },
			{ "sthdcbx", 0x7C642D44, 2, 0x11223344A9AA7788L },
			{ "stwdcbx", 0x7C642D84, 4, 0x11223344A7A8A9AAL } };
		for (Object[] s : stores) {
			Machine m = new Machine().code((String) s[0], (String) s[0], (Integer) s[1])
					.set("r3", 0xA7A8A9AAL)
					.set("r4", 0x50000000L)
					.set("r5", DATA + 4);
			m.write(DATA, data);
			m.step();
			expect((String) s[0], "memory", m.read(DATA, 8), (Long) s[3]);
		}
	}

	void cache() throws Exception {
		// dcbz r0,r4 clears the 32-byte line holding r4
		byte[] ones = new byte[96];
		Arrays.fill(ones, (byte) 0xFF);
		Machine m = new Machine().code("dcbz", "dcbz", 0x7C0027EC).set("r4", DATA + 0x2B);
		m.write(DATA, ones);
		m.step();
		expect("dcbz", "the line before", m.read(DATA + 0x18, 8), 0xFFFFFFFFFFFFFFFFL);
		expect("dcbz", "the line", m.read(DATA + 0x20, 8) | m.read(DATA + 0x28, 8) |
			m.read(DATA + 0x30, 8) | m.read(DATA + 0x38, 8), 0);
		expect("dcbz", "the line after", m.read(DATA + 0x40, 8), 0xFFFFFFFFFFFFFFFFL);
		Object[][] hints = { { "dcbf", 0x7C0020AC }, { "dcbst", 0x7C00206C },
			{ "dcbt", 0x7C00222C }, { "dcbtst", 0x7C0021EC }, { "icbi", 0x7C0027AC },
			{ "dcbi", 0x7C0023AC } };
		for (Object[] h : hints) {
			m = new Machine().code((String) h[0], (String) h[0], (Integer) h[1])
					.set("r4", DATA);
			m.write(DATA, ones);
			m.step();
			check((String) h[0], "no interrupt", !m.interrupted, "an interrupt");
			expect((String) h[0], "memory", m.read(DATA, 8), 0xFFFFFFFFFFFFFFFFL);
		}
	}

	void mpu() throws Exception {
		// mpuwe with MAS0 = VALID, IPROT, SEL=2, ESEL=1; then mpure of the same entry
		Machine m = new Machine().code("mpuwe", "mpuwe", 0x7E0007A4)
				.set("MAS0", 0xE0010F30L)
				.set("MAS1", 0x00000000L)
				.set("MAS2", 0x0FFFFFFFL)
				.set("MAS3", 0x00F00000L)
				.step();
		check("mpuwe", "no interrupt", !m.interrupted, "an interrupt");
		m.code("mpure", "mpure", 0x7E000764)
				.set("MAS0", 0x00010000L | 0x20000000L)
				.set("MAS1", 1)
				.set("MAS2", 2)
				.set("MAS3", 3)
				.step();
		expect("mpure", "MAS0", m.get("MAS0"), 0xE0010F30L);
		expect("mpure", "MAS2", m.get("MAS2"), 0x0FFFFFFFL);
		expect("mpure", "MAS3", m.get("MAS3"), 0x00F00000L);
		m.code("mpure (other entry)", "mpure", 0x7E000764).set("MAS0", 0x20020000L).step();
		expect("mpure (other entry)", "MAS0", m.get("MAS0"), 0x20020000L);
		expect("mpure (other entry)", "MAS2", m.get("MAS2"), 0);
	}

	void performanceMonitor() throws Exception {
		// mtpmr 16,r3 then mfpmr r5,16
		Machine m = new Machine().code("mtpmr", "mtpmr", 0x7C70039C)
				.set("r3", 0xDEADBEEFL)
				.step();
		m.code("mfpmr", "mfpmr", 0x7CB0029C).set("r5", 0).step();
		expect("mfpmr", "r5", m.get("r5"), 0xDEADBEEFL);
		m = new Machine().code("mfpmr (never written)", "mfpmr", 0x7CB1029C)
				.set("r5", 7)
				.step();
		expect("mfpmr (never written)", "r5", m.get("r5"), 0);
	}

	void halfPrecision() throws Exception {
		// efscfh r3,r4 and efscth r3,r4
		long[][] toSingle = { { 0x3C00, 0x3F800000L }, { 0xC000, 0xC0000000L },
			{ 0x7BFF, 0x477FE000L }, { 0x0001, 0x33800000L } };
		for (long[] c : toSingle) {
			Machine m = new Machine().code("efscfh", "efscfh", 0x106422D1)
					.set("r4", 0xABCD0000L | c[0])
					.step();
			expect("efscfh 0x" + Long.toHexString(c[0]), "r3", m.get("r3"), c[1]);
		}
		long[][] toHalf = { { 0x3F800000L, 0x3C00 }, { 0x3F801000L, 0x3C00 },
			{ 0x3F803000L, 0x3C02 }, { 0xC0000000L, 0xC000 } };
		for (long[] c : toHalf) {
			Machine m = new Machine().code("efscth", "efscth", 0x106422D5)
					.set("r3", 0xFFFFFFFFL)
					.set("r4", c[0])
					.step();
			expect("efscth 0x" + Long.toHexString(c[0]), "r3", m.get("r3"), c[1]);
		}
	}
}
