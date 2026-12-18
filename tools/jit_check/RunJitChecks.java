// Checks that Ghidra's JIT-accelerated p-code emulator (JitPcodeEmulator) extends narrow values
// as its p-code interpreter (PcodeEmulator) does. Each case is a line of p-code, injected before
// an instruction and run in both emulators from the same registers; the script prints the cases
// whose results differ and fails if any do.
//
// The cases are the three faults that tools/jit_check/ghidra-jit-extension.patch corrects (see
// README.md): a part of a register that the same passage also uses whole, a constant narrower than
// 4 or 8 bytes read by a signed operation, and a signed comparison of 5 to 7 bytes. Run it on a
// blank program of PowerPC:BE:32:VLE-e200 (see README.md).
//@category Test
import java.lang.invoke.MethodHandles;
import java.math.BigInteger;
import java.util.*;

import ghidra.app.script.GhidraScript;
import ghidra.pcode.emu.PcodeEmulator;
import ghidra.pcode.emu.PcodeThread;
import ghidra.pcode.emu.jit.JitConfiguration;
import ghidra.pcode.emu.jit.JitPcodeEmulator;
import ghidra.pcode.exec.InterruptPcodeExecutionException;
import ghidra.pcode.exec.PcodeExecutorStatePiece.Reason;
import ghidra.program.model.address.Address;
import ghidra.program.model.lang.Language;
import ghidra.program.model.lang.Register;

public class RunJitChecks extends GhidraScript {
	/** se_mr r0,r0; se_b . */
	static final byte[] CODE = { 0x01, 0x00, (byte) 0xe8, 0x00 };
	static final long START = 0x10000000L;

	/** The cases, by the fault they show */
	static final String[][] CASES = {
		{ "part", "r4 = zext(r4:1);" },
		{ "part", "r4 = sext(r4:2);" },
		{ "part", "r5 = sext(r4:1); r4 = r4 + r6;" },
		{ "part", "r5 = zext(r4:2); r4 = r4 + r6;" },
		{ "part", "local h:2 = r4(2); r5 = sext(h); r4 = r4 + r6;" },
		{ "constant", "r5 = zext(r4:2 s< 0x8f5a:2);" },
		{ "constant", "r5 = zext(r4:1 s<= 0x80:1);" },
		{ "constant", "r5 = zext(r4:2 s/ 0xfffe:2);" },
		{ "constant", "r5 = zext(r4:2 s% 0xfff9:2);" },
		{ "constant", "r5 = zext(r4:3 s< 0x8f5a00:3);" },
		{ "constant", "local a:5 = sext(r4); r5 = zext(a s/ 0xfffffffffe:5);" },
		{ "long compare", "local a:5 = sext(r4); local b:5 = zext(r4); r5 = zext(a s< b);" },
		{ "long compare", "local a:6 = sext(r4:2); r5 = zext(a s<= 0:6);" },
		{ "long compare", "local a:7 = sext(r4); r5 = zext(a s< 1:7);" },
	};

	/** The values of r4 each case runs from */
	static final long[] VALUES = { 0xa15c7658L, 0xf234f0f0L, 0x00001000L, 0xffff8000L };

	/** Run the p-code, then the instruction at START, from r4 and fixed r5 and r6: "r4=.. r5=.." */
	String run(PcodeEmulator emu, String sleigh, long r4) throws Exception {
		Language lang = currentProgram.getLanguage();
		Address start = lang.getDefaultSpace().getAddress(START);
		emu.getSharedState().setVar(start, CODE.length, true, CODE);
		emu.inject(start, sleigh + " emu_exec_decoded();");
		emu.addBreakpoint(start.add(2), "1:1");
		PcodeThread<byte[]> t = emu.newThread();
		t.overrideCounter(start);
		t.overrideContextWithDefault();
		String[] names = { "r4", "r5", "r6" };
		long[] values = { r4, 0x11111111L, 0x01000000L };
		for (int i = 0; i < names.length; i++) {
			Register r = lang.getRegister(names[i]);
			t.getState().setVar(r, t.getArithmetic().fromConst(values[i], 4));
		}
		try {
			t.run();
		}
		catch (InterruptPcodeExecutionException e) {
			// at the breakpoint after the instruction
		}
		StringBuilder out = new StringBuilder();
		for (String name : new String[] { "r4", "r5" }) {
			byte[] v = t.getState().getVar(lang.getRegister(name), Reason.INSPECT);
			out.append(String.format(" %s=%08x", name, new BigInteger(1, v).longValue()));
		}
		return out.toString().trim();
	}

	@Override
	protected void run() throws Exception {
		Language lang = currentProgram.getLanguage();
		Map<String, int[]> counts = new LinkedHashMap<>();
		int runs = 0;
		int differ = 0;
		for (String[] c : CASES) {
			int[] count = counts.computeIfAbsent(c[0], k -> new int[2]);
			for (long r4 : VALUES) {
				String interpreted = run(new PcodeEmulator(lang), c[1], r4);
				String jit = run(new JitPcodeEmulator(lang, new JitConfiguration(),
					MethodHandles.lookup()), c[1], r4);
				runs++;
				count[1]++;
				if (!interpreted.equals(jit)) {
					differ++;
					count[0]++;
					println("DIFFERS  r4=%08x  %s  PcodeEmulator: %s  JitPcodeEmulator: %s"
							.formatted(r4, c[1], interpreted, jit));
				}
			}
		}
		counts.forEach((fault, count) -> println(
			"%s: %d of %d runs differ".formatted(fault, count[0], count[1])));
		println("%d of %d runs differ".formatted(differ, runs));
		if (differ > 0) {
			throw new AssertionError(differ + " runs differ between the emulators");
		}
	}
}
