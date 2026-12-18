// Runs instructions whose semantics are p-code operations (userops) in Ghidra's PcodeEmulator,
// or with the argument "jit" in its JIT-accelerated form (JitPcodeEmulator), and checks what
// this extension's userop library (mpc5746r.e200) makes them do: MSR[EE] writes, interrupt
// returns, barriers, the MPU table, decorated storage, traps and system calls, the instructions
// the e200z4 does not implement, dcbz, the performance monitor registers, the half-precision
// conversions and the EFPU2 arithmetic, compares and conversions. It also checks things whose
// semantics are plain p-code: mtmsr, the moves to and from XER, and the reservation that lwarx
// sets for stwcx.
//
// Each case decodes its instruction words with the current program's language and checks the
// mnemonic first, so a case cannot pass on a different instruction. Run it on a blank program
// of PowerPC:BE:32:VLE-e200 (see README.md). It prints one line per failed check and a total,
// and fails the script if a check failed. For the JIT, each instruction of a program gets a
// passage of its own, translated from the last to the first so that each ends at the next, and
// a step runs one passage.
//@category Test
import java.lang.invoke.MethodHandles;
import java.math.BigInteger;
import java.util.*;
import java.util.function.*;

import ghidra.app.plugin.processors.sleigh.SleighLanguage;
import ghidra.app.script.GhidraScript;
import ghidra.app.util.PseudoDisassembler;
import ghidra.app.util.PseudoInstruction;
import ghidra.pcode.emu.PcodeEmulator;
import ghidra.pcode.emu.PcodeThread;
import ghidra.pcode.emu.jit.*;
import ghidra.pcode.emu.jit.JitPassage.AddrCtx;
import ghidra.pcode.exec.*;
import ghidra.program.model.address.Address;
import ghidra.program.model.address.AddressSpace;
import ghidra.program.model.lang.Register;

public class RunUseropTests extends GhidraScript {
	static final long CODE = 0x10000000L;
	static final long DATA = 0x40000000L;

	/** The JIT's defaults, except that a passage holds one stride */
	static final JitConfiguration ONE_INSTRUCTION =
		new JitConfiguration(1, 5000, 1, true, true, true, true, false);

	private SleighLanguage language;
	private AddressSpace ram;
	private boolean jit;
	private int checks;
	private final List<String> failures = new ArrayList<>();

	/** The emulator with one thread, the code at CODE */
	class Machine {
		final PcodeEmulator emulator = jit
				? new JitPcodeEmulator(language, ONE_INSTRUCTION, MethodHandles.lookup())
				: new PcodeEmulator(language);
		final PcodeThread<byte[]> thread = emulator.newThread();
		final BytesPcodeArithmetic arithmetic = BytesPcodeArithmetic.forLanguage(language);
		/** Stopped on a software interrupt (emu_swi) */
		boolean interrupted;
		int programs;
		long codeAddress;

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
			codeAddress = CODE + 0x100L * programs++;
			write(codeAddress, bytes);
			again();
			if (thread instanceof JitPcodeThread t) {
				// a stride ends where an entry exists: translate from the end backwards
				List<Long> starts = new ArrayList<>();
				long address = codeAddress;
				for (int w : words) {
					starts.add(address);
					address += (w & 0xFFFF0000) == 0 ? 2 : 4;
				}
				starts.add(address);
				for (int i = starts.size() - 1; i >= 0; i--) {
					t.getEntry(new AddrCtx(t.getContext(), ram.getAddress(starts.get(i))));
				}
			}
			return this;
		}

		/** The PC back on the last program, in VLE mode */
		Machine again() {
			thread.overrideCounter(ram.getAddress(codeAddress));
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

		/** Step one instruction; interrupted if it stopped on a software interrupt (emu_swi) */
		Machine step() {
			try {
				if (thread instanceof JitPcodeThread t) {
					t.getEntry(new AddrCtx(t.getContext(), t.getCounter())).run();
				}
				else {
					thread.stepInstruction();
				}
				interrupted = false;
			}
			catch (InterruptPcodeExecutionException e) {
				interrupted = true;
			}
			return this;
		}

		/** Finish the instruction a software interrupt stopped in (PcodeEmulator only) */
		Machine resume() {
			try {
				thread.finishInstruction();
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

	Machine machine() {
		return new Machine();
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
		jit = Arrays.asList(getScriptArgs()).contains("jit");

		PcodeUseropLibrary<byte[]> library = PcodeUseropLibraryFactory
				.createUseropLibraryForLanguage(language,
					BytesPcodeArithmetic.forLanguage(language));
		check("library", "wrteei's userop in the language's libraries",
			library.getUserops().containsKey("WriteExternalEnableImmediate"),
			library.getUserops().keySet());

		msr();
		xer();
		interruptReturns();
		barriers();
		softwareInterrupts();
		unimplemented();
		decoratedStorage();
		cache();
		mpu();
		performanceMonitor();
		halfPrecision();
		efpu2();
		efpu2AgainstJava(new Random(5746), 400);
		reservation();

		for (String failure : failures) {
			println("FAIL " + failure);
		}
		println("%d checks, %d failed in %s".formatted(checks, failures.size(),
			jit ? "JitPcodeEmulator" : "PcodeEmulator"));
		if (!failures.isEmpty()) {
			throw new AssertionError(failures.size() + " userop checks failed");
		}
	}

	/** lwarx reserves; stwcx. stores only with a reservation, sets CR0[EQ] to say so and clears it */
	void reservation() throws Exception {
		byte[] word = { 0x11, 0x22, 0x33, 0x44 };
		// lwarx r4,0,r3 and then stwcx. r5,0,r3
		Machine m = machine().code("lwarx", "lwarx", 0x7C801828, 0x7CA0192D)
				.set("r3", DATA)
				.set("r5", 0xCAFEF00DL)
				.set("cr0", 0xC)
				.set("xer_so", 1)
				.set("RESERVE", 0);
		m.write(DATA, word);
		m.step();
		expect("lwarx", "r4", m.get("r4"), 0x11223344L);
		expect("lwarx", "RESERVE", m.get("RESERVE"), 1);
		expect("lwarx", "RESERVE_ADDRESS", m.get("RESERVE_ADDRESS"), DATA);
		m.step();
		expect("stwcx. after lwarx", "the word", m.read(DATA, 4), 0xCAFEF00DL);
		expect("stwcx. after lwarx", "cr0 (EQ, SO)", m.get("cr0"), 0x3);
		expect("stwcx. after lwarx", "RESERVE", m.get("RESERVE"), 0);
		expect("stwcx. after lwarx", "next PC", m.pc(), m.codeAddress + 8);
		// a second stwcx. finds no reservation
		m.code("stwcx. without a reservation", "stwcx.", 0x7CA0192D)
				.set("r5", 0x12345678L)
				.set("cr0", 0xF)
				.set("xer_so", 0)
				.step();
		expect("stwcx. without a reservation", "the word", m.read(DATA, 4), 0xCAFEF00DL);
		expect("stwcx. without a reservation", "cr0", m.get("cr0"), 0);
		expect("stwcx. without a reservation", "next PC", m.pc(), m.codeAddress + 4);
		// lwarx with the exclusive access hint reserves too
		m.code("lwarx EH=1", "lwarx", 0x7C801829).set("r4", 0).step();
		expect("lwarx EH=1", "r4", m.get("r4"), 0xCAFEF00DL);
		expect("lwarx EH=1", "RESERVE", m.get("RESERVE"), 1);
	}

	void msr() throws Exception {
		Machine m = machine().code("wrteei 1", "wrteei", 0x7C008146).set("MSR", 0x1000).step();
		expect("wrteei 1", "MSR", m.get("MSR"), 0x9000);
		expect("wrteei 1", "next PC", m.pc(), CODE + 4);
		m = machine().code("wrteei 0", "wrteei", 0x7C000146).set("MSR", 0xFFFFFFFFL).step();
		expect("wrteei 0", "MSR", m.get("MSR"), 0xFFFF7FFFL);
		m = machine().code("wrtee r3", "wrtee", 0x7C600106)
				.set("MSR", 0x1000)
				.set("r3", 0xFFFFFFFFL)
				.step();
		expect("wrtee r3", "MSR", m.get("MSR"), 0x9000);
		m = machine().code("wrtee r3", "wrtee", 0x7C600106)
				.set("MSR", 0x9000)
				.set("r3", 0x7FFF)
				.step();
		expect("wrtee r3 (EE clear)", "MSR", m.get("MSR"), 0x1000);
		// mtmsr puts rS in the whole MSR, as Book E has it; mtmsr is plain p-code
		m = machine().code("mtmsr r3 (CE set, EE and ME clear)", "mtmsr", 0x7C600124)
				.set("MSR", 0x9000)
				.set("r3", 0x00020000)
				.step();
		expect("mtmsr r3 (CE set, EE and ME clear)", "MSR", m.get("MSR"), 0x00020000);
		m = machine().code("mtmsr r3 (ME set)", "mtmsr", 0x7C600124)
				.set("MSR", 0)
				.set("r3", 0x1000)
				.step();
		expect("mtmsr r3 (ME set)", "MSR", m.get("MSR"), 0x1000);
		m = machine().code("mfmsr r3", "mfmsr", 0x7C6000A6).set("MSR", 0x00029230).step();
		expect("mfmsr r3", "r3", m.get("r3"), 0x00029230);
	}

	/**
	 * mtspr and mfspr of XER move SO, OV and CA too, which Ghidra keeps in registers of their
	 * own (e200_isa.sinc); plain p-code
	 */
	void xer() throws Exception {
		Machine m = machine().code("mtspr XER,r3", "mtspr", 0x7C6103A6)
				.set("r3", 0xA000007FL)
				.set("xer_so", 0)
				.set("xer_ov", 1)
				.set("xer_ca", 0)
				.step();
		expect("mtspr XER,r3", "SO", m.get("xer_so"), 1);
		expect("mtspr XER,r3", "OV", m.get("xer_ov"), 0);
		expect("mtspr XER,r3", "CA", m.get("xer_ca"), 1);
		expect("mtspr XER,r3", "XER", m.get("XER"), 0xA000007FL);
		m = machine().code("mfspr r4,XER", "mfspr", 0x7C8102A6)
				.set("XER", 0x0000001FL)
				.set("xer_so", 1)
				.set("xer_ov", 1)
				.set("xer_ca", 0)
				.step();
		expect("mfspr r4,XER", "r4", m.get("r4"), 0xC000001FL);
		// addo r5,r3,r3 overflows, mfspr r4,XER finds SO and OV set, mtspr XER,r6 clears them
		m = machine().code("addo; mfspr r4,XER; mtspr XER,r6", "addo", 0x7CA31E14, 0x7C8102A6,
			0x7CC103A6)
				.set("r3", 0x40000000L)
				.set("r6", 0)
				.set("XER", 0)
				.set("xer_so", 0)
				.set("xer_ov", 0)
				.set("xer_ca", 0)
				.step()
				.step();
		expect("mfspr r4,XER after an overflow", "r4", m.get("r4"), 0xC0000000L);
		m.step();
		expect("mtspr XER,r6 of 0", "SO", m.get("xer_so"), 0);
		expect("mtspr XER,r6 of 0", "OV", m.get("xer_ov"), 0);
		expect("mtspr XER,r6 of 0", "next PC", m.pc(), m.codeAddress + 12);
	}

	/**
	 * The instructions the e200z4 does not implement stop the emulator: the string instructions,
	 * which EIS leaves out, and the TLB instructions, which a core with an MPU lacks. Registers
	 * and memory are as they were, and in PcodeEmulator finishing the instruction changes
	 * nothing either. lswi and stswi, which Ghidra gives as loads and stores, are operations in
	 * this language (e200_isa.sinc).
	 */
	void unimplemented() throws Exception {
		Object[][] instructions = { { "lswi", 0x7CA334AA }, { "stswi", 0x7CA335AA },
			{ "lswx", 0x7CA3242A }, { "stswx", 0x7CA3252A }, { "tlbre", 0x7C000764 },
			{ "tlbwe", 0x7CA327A4 }, { "tlbsx", 0x7CA32724 }, { "tlbivax", 0x7C032624 },
			{ "tlbsync", 0x7C00046C } };
		byte[] data = { 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, (byte) 0x88 };
		for (Object[] i : instructions) {
			String name = (String) i[0];
			Machine m = machine().code(name, name, (Integer) i[1])
					.set("r3", DATA)
					.set("r4", 4)
					.set("r5", 0xA5A5A5A5L)
					.set("r6", 0x5A5A5A5AL)
					.set("XER", 6);
			m.write(DATA, data);
			m.step();
			check(name, "an interrupt", m.interrupted, "none");
			expect(name, "PC", m.pc(), m.codeAddress);
			unchanged(name, m, data);
			if (!jit) {
				m.resume();
				check(name + " finished", "no interrupt", !m.interrupted, "an interrupt");
				expect(name + " finished", "next PC", m.pc(), m.codeAddress + 4);
				unchanged(name + " finished", m, data);
			}
		}
	}

	private void unchanged(String name, Machine m, byte[] data) {
		expect(name, "r3", m.get("r3"), DATA);
		expect(name, "r4", m.get("r4"), 4);
		expect(name, "r5", m.get("r5"), 0xA5A5A5A5L);
		expect(name, "r6", m.get("r6"), 0x5A5A5A5AL);
		expect(name, "memory at rA", m.read(DATA, data.length), new BigInteger(1, data).longValue());
	}

	void interruptReturns() throws Exception {
		String[][] returns = { { "se_rfi", "8", "SRR0", "SRR1" },
			{ "se_rfci", "9", "CSRR0", "CSRR1" }, { "se_rfdi", "10", "DSRR0", "DSRR1" },
			{ "se_rfmci", "11", "MCSRR0", "MCSRR1" }, { "se_rfgi", "12", "spr17a", "spr17b" } };
		for (String[] r : returns) {
			Machine m = machine().code(r[0], r[0], Integer.parseInt(r[1]))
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
			Machine m = machine().code(mnemonic, mnemonic, word).set("r3", 5).step();
			check(mnemonic, "no interrupt", !m.interrupted, "an interrupt");
			expect(mnemonic, "next PC", m.pc(), CODE + ((word & 0xFFFF0000) == 0 ? 2 : 4));
			expect(mnemonic, "r3", m.get("r3"), 5);
		}
	}

	void softwareInterrupts() throws Exception {
		Object[][] interrupts = { { "se_sc", 0x0002 }, { "e_sc", 0x7C000048 },
			{ "se_illegal", 0x0000 }, { "wait", 0x7C00007C } };
		for (Object[] i : interrupts) {
			Machine m = machine().code((String) i[0], (String) i[0], (Integer) i[1]).step();
			check((String) i[0], "an interrupt", m.interrupted, "none");
		}
		// tweq r3,r4 (tw 4) traps when r3 == r4, twlt (16) when r3 < r4 signed, twllt (2)
		// when r3 < r4 unsigned
		Machine m = machine().code("tweq (equal)", "tweq", 0x7C832008)
				.set("r3", 7)
				.set("r4", 7)
				.step();
		check("tweq (equal)", "an interrupt", m.interrupted, "none");
		m = machine().code("tweq (different)", "tweq", 0x7C832008)
				.set("r3", 7)
				.set("r4", 8)
				.step();
		check("tweq (different)", "no interrupt", !m.interrupted, "an interrupt");
		expect("tweq (different)", "next PC", m.pc(), CODE + 4);
		m = machine().code("twlt (signed less)", "twlt", 0x7E032008)
				.set("r3", 0xFFFFFFFFL)
				.set("r4", 1)
				.step();
		check("twlt (signed less)", "an interrupt", m.interrupted, "none");
		m = machine().code("twllt (unsigned less)", "twllt", 0x7C432008)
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
			Machine m = machine().code((String) l[0], (String) l[0], (Integer) l[1])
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
			Machine m = machine().code((String) s[0], (String) s[0], (Integer) s[1])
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
		Machine m = machine().code("dcbz", "dcbz", 0x7C0027EC).set("r4", DATA + 0x2B);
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
			m = machine().code((String) h[0], (String) h[0], (Integer) h[1])
					.set("r4", DATA);
			m.write(DATA, ones);
			m.step();
			check((String) h[0], "no interrupt", !m.interrupted, "an interrupt");
			expect((String) h[0], "memory", m.read(DATA, 8), 0xFFFFFFFFFFFFFFFFL);
		}
	}

	void mpu() throws Exception {
		// mpuwe with MAS0 = VALID, IPROT, SEL=2, ESEL=1; then mpure of the same entry
		Machine m = machine().code("mpuwe", "mpuwe", 0x7E0007A4)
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
		Machine m = machine().code("mtpmr", "mtpmr", 0x7C70039C)
				.set("r3", 0xDEADBEEFL)
				.step();
		m.code("mfpmr", "mfpmr", 0x7CB0029C).set("r5", 0).step();
		expect("mfpmr", "r5", m.get("r5"), 0xDEADBEEFL);
		m = machine().code("mfpmr (never written)", "mfpmr", 0x7CB1029C)
				.set("r5", 7)
				.step();
		expect("mfpmr (never written)", "r5", m.get("r5"), 0);
	}

	void halfPrecision() throws Exception {
		// efscfh r3,r4 and efscth r3,r4
		long[][] toSingle = { { 0x3C00, 0x3F800000L }, { 0xC000, 0xC0000000L },
			{ 0x7BFF, 0x477FE000L }, { 0x0001, 0x33800000L } };
		for (long[] c : toSingle) {
			Machine m = machine().code("efscfh", "efscfh", 0x106422D1)
					.set("r4", 0xABCD0000L | c[0])
					.step();
			expect("efscfh 0x" + Long.toHexString(c[0]), "r3", m.get("r3"), c[1]);
		}
		long[][] toHalf = { { 0x3F800000L, 0x3C00 }, { 0x3F801000L, 0x3C00 },
			{ 0x3F803000L, 0x3C02 }, { 0xC0000000L, 0xC000 } };
		for (long[] c : toHalf) {
			Machine m = machine().code("efscth", "efscth", 0x106422D5)
					.set("r3", 0xFFFFFFFFL)
					.set("r4", c[0])
					.step();
			expect("efscth 0x" + Long.toHexString(c[0]), "r3", m.get("r3"), c[1]);
		}
	}

	// Single-precision values
	static final long ZERO = 0, NZERO = 0x80000000L, DEN = 1, NDEN = 0x80000001L,
			MINN = 0x00800000L, HALF = 0x3F000000L, ONE = 0x3F800000L, NONE = 0xBF800000L,
			TWO = 0x40000000L, THREE = 0x40400000L, MAX = 0x7F7FFFFFL, NMAX = 0xFF7FFFFFL,
			INF = 0x7F800000L, NINF = 0xFF800000L, NAN = 0x7FC00000L, NNAN = 0xFFC00000L;
	/** What the operands an instruction does not read hold */
	static final long JUNK = 0x5A5A5A5AL;

	/**
	 * One EFPU2 instruction in a machine of its own, run as often as asked: rD is r3, rA r4 and
	 * rB r5, and the compares write cr1
	 */
	class Op {
		final String mnemonic;
		final Machine machine;
		final boolean compare;
		int failed;

		Op(String mnemonic, int word) throws Exception {
			this.mnemonic = mnemonic;
			compare = mnemonic.startsWith("efscmp") || mnemonic.startsWith("efstst");
			machine = machine().code(mnemonic, mnemonic, word);
		}

		/** The instruction on rA = a, rB = b and rD = d: r3, or for a compare cr1's GT bit */
		void expect(long a, long b, long d, long expected) {
			// a compare writes only the GT bit of cr1: start it at the other value
			machine.set("r3", d)
					.set("r4", a)
					.set("r5", b)
					.set("cr1", compare && expected == 0 ? 0xF : 0)
					.again()
					.step();
			long actual = compare ? machine.get("cr1") >> 2 & 1 : machine.get("r3");
			checks++;
			if (actual != expected && failed++ < 10) {
				failures.add("%s rA=%08x rB=%08x rD=%08x: expected %x, got %x"
						.formatted(mnemonic, a, b, d, expected, actual));
			}
		}

		void binary(long a, long b, long expected) {
			expect(a, b, JUNK, expected);
		}

		/** efsabs, efsnabs and efsneg read rA */
		void unary(long a, long expected) {
			expect(a, JUNK, JUNK, expected);
		}

		/** The conversions read rB */
		void convert(long b, long expected) {
			expect(JUNK, b, JUNK, expected);
		}
	}

	/** Cases from the SPE PEM's results tables and EB689 for the fused forms */
	void efpu2() throws Exception {
		// Huge operands (infinities, NaNs) act as the largest number of their sign, tiny ones
		// (zeros, denormals) as zero; results that overflow saturate, results below the normal
		// range are zeros
		Op add = new Op("efsadd", 0x10642AC0);
		add.binary(ONE, TWO, THREE);
		add.binary(MAX, MAX, MAX);
		add.binary(NMAX, NMAX, NMAX);
		add.binary(INF, ONE, MAX);
		add.binary(NINF, ONE, NMAX);
		add.binary(ONE, NAN, MAX);
		add.binary(ONE, NNAN, NMAX);
		add.binary(NAN, NINF, MAX);
		add.binary(DEN, ONE, ONE);
		add.binary(DEN, DEN, ZERO);
		add.binary(NDEN, NZERO, NZERO);
		add.binary(NZERO, ZERO, ZERO);
		add.binary(ONE, NONE, ZERO);
		add.binary(0x00800001L, 0x80800000L, ZERO); // 2^-149: below the normal range
		add.binary(0x80800001L, 0x00800000L, NZERO);
		add.binary(ONE, 0x33800000L, ONE); // a tie: to even
		add.binary(0x3F800001L, 0x33800000L, 0x3F800002L);

		Op sub = new Op("efssub", 0x10642AC1);
		sub.binary(THREE, ONE, TWO);
		sub.binary(INF, ONE, MAX);
		sub.binary(ONE, INF, NMAX);
		sub.binary(ONE, NNAN, MAX);
		sub.binary(NZERO, ZERO, NZERO);
		sub.binary(NMAX, MAX, NMAX);
		sub.binary(ONE, ONE, ZERO);

		Op mul = new Op("efsmul", 0x10642AC8);
		mul.binary(TWO, THREE, 0x40C00000L);
		mul.binary(MAX, TWO, MAX);
		mul.binary(INF, DEN, ZERO);
		mul.binary(NINF, ZERO, NZERO);
		mul.binary(NAN, NINF, NMAX);
		mul.binary(MINN, HALF, ZERO);
		mul.binary(0x80800000L, HALF, NZERO);

		Op div = new Op("efsdiv", 0x10642AC9);
		div.binary(0x40C00000L, THREE, TWO);
		div.binary(ONE, ZERO, MAX);
		div.binary(NONE, ZERO, NMAX);
		div.binary(ONE, DEN, MAX);
		div.binary(ZERO, ZERO, MAX);
		div.binary(INF, INF, ZERO);
		div.binary(NAN, TWO, MAX);
		div.binary(TWO, NAN, ZERO);
		div.binary(ONE, THREE, 0x3EAAAAABL);
		div.binary(MAX, HALF, MAX);
		div.binary(MINN, TWO, ZERO);

		// The fused forms round once
		Op madd = new Op("efsmadd", 0x10642AC2);
		madd.expect(TWO, THREE, ONE, 0x40E00000L);
		madd.expect(0x3F800800L, 0x3F800800L, 0xBF801000L, 0x33800000L); // twice rounded: 0
		madd.expect(MAX, TWO, NMAX, MAX);
		madd.expect(INF, TWO, NMAX, MAX);
		madd.expect(ZERO, INF, NAN, MAX);
		madd.expect(ZERO, 0x40A00000L, THREE, THREE);
		madd.expect(NZERO, TWO, NZERO, NZERO);
		madd.expect(TWO, THREE, NDEN, 0x40C00000L);
		madd.expect(MINN, HALF, ZERO, ZERO);
		madd.expect(0x80800000L, HALF, ZERO, ZERO);

		Op nmadd = new Op("efsnmadd", 0x10642ACA);
		nmadd.expect(TWO, THREE, ONE, 0xC0E00000L);
		nmadd.expect(MINN, HALF, ZERO, NZERO);
		nmadd.expect(INF, TWO, ONE, NMAX);

		Op msub = new Op("efsmsub", 0x10642AC3);
		msub.expect(TWO, THREE, ONE, 0x40A00000L);
		msub.expect(TWO, THREE, INF, NMAX);

		Op nmsub = new Op("efsnmsub", 0x10642ACB);
		nmsub.expect(TWO, THREE, ONE, 0xC0A00000L);
		nmsub.expect(TWO, INF, ONE, NMAX);

		// Sign operations on the bits
		Op abs = new Op("efsabs", 0x106402C4);
		abs.unary(0xFFC00123L, 0x7FC00123L);
		abs.unary(NZERO, ZERO);
		Op nabs = new Op("efsnabs", 0x106402C5);
		nabs.unary(ONE, NONE);
		nabs.unary(NAN, NNAN);
		Op neg = new Op("efsneg", 0x106402C6);
		neg.unary(0x7FC00001L, 0xFFC00001L);
		neg.unary(ZERO, NZERO);

		// Compares order the bits: NaNs and infinities beyond the largest numbers, denormals as
		// numbers, the two zeros equal
		Op cmpgt = new Op("efscmpgt", 0x10842ACC);
		cmpgt.binary(NAN, MAX, 1);
		cmpgt.binary(NAN, INF, 1);
		cmpgt.binary(ONE, TWO, 0);
		cmpgt.binary(DEN, ZERO, 1);
		Op cmplt = new Op("efscmplt", 0x10842ACD);
		cmplt.binary(NNAN, NMAX, 1);
		cmplt.binary(NNAN, NINF, 1);
		cmplt.binary(ONE, ONE, 0);
		cmplt.binary(DEN, MINN, 1);
		Op cmpeq = new Op("efscmpeq", 0x10842ACE);
		cmpeq.binary(ZERO, NZERO, 1);
		cmpeq.binary(NAN, NAN, 1);
		cmpeq.binary(ONE, TWO, 0);
		Op tstgt = new Op("efststgt", 0x10842ADC);
		tstgt.binary(INF, MAX, 1);
		tstgt.binary(NZERO, ZERO, 0);
		Op tstlt = new Op("efststlt", 0x10842ADD);
		tstlt.binary(NMAX, NONE, 1);
		tstlt.binary(TWO, ONE, 0);
		Op tsteq = new Op("efststeq", 0x10842ADE);
		tsteq.binary(NZERO, ZERO, 1);
		tsteq.binary(DEN, ZERO, 0);

		// Conversions saturate, read NaNs and denormals as 0 and round ties to even; the z forms
		// round toward zero
		Op ctsi = new Op("efsctsi", 0x10602AD5);
		ctsi.convert(0x40200000L, 2); // 2.5
		ctsi.convert(0x40600000L, 4); // 3.5
		ctsi.convert(0xC0200000L, 0xFFFFFFFEL); // -2.5
		ctsi.convert(HALF, 0);
		ctsi.convert(0x3FC00000L, 2); // 1.5
		ctsi.convert(0x4EFFFFFFL, 0x7FFFFF80L);
		ctsi.convert(0x4F000000L, 0x7FFFFFFFL); // 2^31
		ctsi.convert(0xCF000000L, 0x80000000L); // -2^31
		ctsi.convert(0xCF800000L, 0x80000000L); // -2^32
		ctsi.convert(NAN, 0);
		ctsi.convert(INF, 0x7FFFFFFFL);
		ctsi.convert(NINF, 0x80000000L);
		ctsi.convert(NDEN, 0);
		Op ctui = new Op("efsctui", 0x10602AD4);
		ctui.convert(NONE, 0);
		ctui.convert(0x4F6E6B28L, 0xEE6B2800L); // 4e9
		ctui.convert(0x4F000000L, 0x80000000L);
		ctui.convert(0x4F800000L, 0xFFFFFFFFL); // 2^32
		ctui.convert(NNAN, 0);
		ctui.convert(INF, 0xFFFFFFFFL);
		ctui.convert(NINF, 0);
		ctui.convert(DEN, 0);
		Op ctuiz = new Op("efsctuiz", 0x10602AD8);
		ctuiz.convert(0x4039999AL, 2); // 2.9
		ctuiz.convert(0xBF000000L, 0); // -0.5
		ctuiz.convert(INF, 0xFFFFFFFFL);
		Op ctsiz = new Op("efsctsiz", 0x10602ADA);
		ctsiz.convert(0xC039999AL, 0xFFFFFFFEL); // -2.9
		ctsiz.convert(NAN, 0);
		ctsiz.convert(NINF, 0x80000000L);
		Op ctuf = new Op("efsctuf", 0x10602AD6);
		ctuf.convert(HALF, 0x80000000L);
		ctuf.convert(ONE, 0xFFFFFFFFL);
		ctuf.convert(INF, 0xFFFFFFFFL);
		ctuf.convert(0x2F000000L, 0); // 2^-33: a tie, to even
		ctuf.convert(0x2FC00000L, 2); // 1.5 * 2^-32
		ctuf.convert(NONE, 0);
		Op ctsf = new Op("efsctsf", 0x10602AD7);
		ctsf.convert(HALF, 0x40000000L);
		ctsf.convert(NONE, 0x80000000L);
		ctsf.convert(ONE, 0x7FFFFFFFL);
		ctsf.convert(0xBF000000L, 0xC0000000L);
		ctsf.convert(NAN, 0);
	}

	interface Binary {
		float apply(float a, float b);
	}

	interface Ternary {
		float apply(float a, float b, float d);
	}

	interface Comparison {
		boolean apply(float a, float b);
	}

	/**
	 * Random operands against Java's IEEE 754 single precision, which EFPU2 matches on numbers
	 * in the normal range: results that overflow are the largest number instead of an infinity,
	 * and results below the normal range are zeros, signed as the exact result for the
	 * arithmetic, +0 for efsmadd and efsmsub and -0 for efsnmadd and efsnmsub. A result of
	 * exactly the smallest normal number is left out, since the exact value may be below it.
	 */
	void efpu2AgainstJava(Random random, int count) throws Exception {
		arithmetic(new Op("efsadd", 0x10642AC0), random, count, (a, b) -> a + b);
		arithmetic(new Op("efssub", 0x10642AC1), random, count, (a, b) -> a - b);
		arithmetic(new Op("efsmul", 0x10642AC8), random, count, (a, b) -> a * b);
		arithmetic(new Op("efsdiv", 0x10642AC9), random, count, (a, b) -> a / b);
		fused(new Op("efsmadd", 0x10642AC2), random, count, 0, (a, b, d) -> Math.fma(a, b, d));
		fused(new Op("efsmsub", 0x10642AC3), random, count, 0, (a, b, d) -> Math.fma(a, b, -d));
		fused(new Op("efsnmadd", 0x10642ACA), random, count, NZERO,
			(a, b, d) -> -Math.fma(a, b, d));
		fused(new Op("efsnmsub", 0x10642ACB), random, count, NZERO,
			(a, b, d) -> -Math.fma(a, b, -d));

		compare(new Op("efscmpgt", 0x10842ACC), random, count, (a, b) -> a > b);
		compare(new Op("efscmplt", 0x10842ACD), random, count, (a, b) -> a < b);
		compare(new Op("efscmpeq", 0x10842ACE), random, count, (a, b) -> a == b);
		compare(new Op("efststgt", 0x10842ADC), random, count, (a, b) -> a > b);
		compare(new Op("efststlt", 0x10842ADD), random, count, (a, b) -> a < b);
		compare(new Op("efststeq", 0x10842ADE), random, count, (a, b) -> a == b);

		Op abs = new Op("efsabs", 0x106402C4);
		Op nabs = new Op("efsnabs", 0x106402C5);
		Op neg = new Op("efsneg", 0x106402C6);
		for (int i = 0; i < count; i++) {
			long a = random.nextInt() & 0xFFFFFFFFL;
			abs.unary(a, a & 0x7FFFFFFFL);
			nabs.unary(a, a | 0x80000000L);
			neg.unary(a, a ^ 0x80000000L);
		}

		double two31 = 0x1p31, two32 = 0x1p32;
		convert(new Op("efsctui", 0x10602AD4), random, count, false,
			f -> saturate(Math.rint(f), 0, two32 - 1));
		convert(new Op("efsctsi", 0x10602AD5), random, count, false,
			f -> saturate(Math.rint(f), -two31, two31 - 1));
		convert(new Op("efsctuf", 0x10602AD6), random, count, true,
			f -> saturate(Math.rint(f * two32), 0, two32 - 1));
		convert(new Op("efsctsf", 0x10602AD7), random, count, true,
			f -> saturate(Math.rint(f * two31), -two31, two31 - 1));
		convert(new Op("efsctuiz", 0x10602AD8), random, count, false,
			f -> saturate(f < 0 ? Math.ceil(f) : Math.floor(f), 0, two32 - 1));
		convert(new Op("efsctsiz", 0x10602ADA), random, count, false,
			f -> saturate(f < 0 ? Math.ceil(f) : Math.floor(f), -two31, two31 - 1));
	}

	/** A normal number: any sign, a biased exponent from low to high, any fraction */
	static long normal(Random random, int low, int high) {
		long exponent = low + random.nextInt(high - low + 1);
		return (random.nextBoolean() ? NZERO : 0) | exponent << 23 | random.nextInt(1 << 23);
	}

	/** A number near b: b with its low bits changed, either sign */
	static long near(Random random, long b) {
		long n = b ^ random.nextInt(1 << (1 + random.nextInt(12)));
		return (random.nextBoolean() ? n ^ NZERO : n) & 0xFFFFFFFFL;
	}

	static float single(long bits) {
		return Float.intBitsToFloat((int) bits);
	}

	/**
	 * What EFPU2 gives for operands in the normal range where IEEE 754 gives r; -1 where it may
	 * differ. underflow is the result below the normal range, -1 for a zero of r's sign.
	 */
	static long expected(float r, long underflow) {
		long bits = Float.floatToRawIntBits(r) & 0xFFFFFFFFL;
		if (Float.isInfinite(r)) {
			return bits & NZERO | MAX;
		}
		if (Math.abs(r) == Float.MIN_NORMAL) {
			return -1;
		}
		if (Math.abs(r) < Float.MIN_NORMAL) {
			return underflow < 0 ? bits & NZERO : underflow;
		}
		return bits;
	}

	void arithmetic(Op op, Random random, int count, Binary java) {
		for (int i = 0; i < count; i++) {
			long a, b;
			switch (i % 3) {
				case 0 -> { // anywhere in the normal range: overflow and underflow
					a = normal(random, 1, 254);
					b = normal(random, 1, 254);
				}
				case 1 -> {
					a = normal(random, 100, 154);
					b = normal(random, 100, 154);
				}
				default -> { // close: cancellation, and results near the smallest normal
					a = normal(random, 1, 254);
					b = near(random, a);
				}
			}
			long expected = expected(java.apply(single(a), single(b)), -1);
			if (expected >= 0) {
				op.binary(a, b, expected);
			}
		}
	}

	void fused(Op op, Random random, int count, long underflow, Ternary java) {
		for (int i = 0; i < count; i++) {
			long a = normal(random, 60, 194);
			long b = normal(random, 60, 194);
			long d;
			switch (i % 3) {
				case 0 -> d = normal(random, 1, 254);
				case 1 -> { // an addend of the product's size
					long product = Float.floatToRawIntBits(single(a) * single(b)) & 0xFFFFFFFFL;
					long exponent = product >> 23 & 0xFF;
					d = exponent == 0 || exponent == 255 ? normal(random, 100, 154)
							: normal(random, (int) Math.max(1, exponent - 30),
								(int) Math.min(254, exponent + 30));
				}
				default -> { // near minus the product: where rounding twice goes wrong
					long product = Float.floatToRawIntBits(single(a) * single(b)) & 0xFFFFFFFFL;
					long exponent = product >> 23 & 0xFF;
					d = exponent == 0 || exponent == 255 ? normal(random, 100, 154)
							: near(random, product);
				}
			}
			long expected = expected(java.apply(single(a), single(b), single(d)), underflow);
			if (expected >= 0) {
				op.expect(a, b, d, expected);
			}
		}
	}

	void compare(Op op, Random random, int count, Comparison java) {
		for (int i = 0; i < count; i++) {
			long a = random.nextInt() & 0xFFFFFFFFL;
			long b = switch (i % 4) {
				case 0 -> random.nextInt() & 0xFFFFFFFFL;
				case 1 -> near(random, a);
				case 2 -> a ^ (random.nextBoolean() ? NZERO : 0);
				default -> a & NZERO | random.nextInt(0x1000); // zeros and denormals
			};
			if (i % 4 == 3) {
				a = a & NZERO | random.nextInt(0x1000);
			}
			if (!Float.isNaN(single(a)) && !Float.isNaN(single(b))) {
				op.binary(a, b, java.apply(single(a), single(b)) ? 1 : 0);
			}
		}
	}

	void convert(Op op, Random random, int count, boolean fraction,
			DoubleUnaryOperator java) {
		for (int i = 0; i < count; i++) {
			long b = switch (i % 3) {
				case 0 -> random.nextInt() & 0xFFFFFFFFL; // anything: NaNs, saturation
				case 1 -> fraction ? normal(random, 90, 128) : normal(random, 120, 160);
				default -> { // ties
					double tie = (random.nextInt(2001) - 1000) + 0.5;
					yield Float.floatToRawIntBits(
						(float) (fraction ? tie * 0x1p-32 : tie)) & 0xFFFFFFFFL;
				}
			};
			op.convert(b, (long) java.applyAsDouble(single(b)) & 0xFFFFFFFFL);
		}
	}

	static double saturate(double x, double low, double high) {
		return Double.isNaN(x) ? 0 : Math.max(low, Math.min(high, x));
	}
}
