// Checks that Ghidra's JIT-accelerated p-code emulator (JitPcodeEmulator) computes what its p-code
// interpreter (PcodeEmulator) does. Each case is a line of p-code, injected before an instruction
// and run in both emulators from the same registers; the script prints the cases whose results
// differ and fails if any do.
//
// The cases are the faults that the patches in tools/jit_check/patches correct, as far as e200
// p-code can reach them (see README.md). Run it on a blank program of PowerPC:BE:32:VLE-e200 (see
// README.md).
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
	/** Three times se_mr r0,r0, then se_b . */
	static final byte[] CODE = { 0x01, 0x00, 0x01, 0x00, 0x01, 0x00, (byte) 0xe8, 0x00 };
	static final long START = 0x10000000L;

	/** The cases: the fault each shows, then the p-code of the first instruction, the second, .. */
	static final String[][] CASES = {
		// A part of a register that the passage also uses whole
		{ "part", "r4 = zext(r4:1);" },
		{ "part", "r4 = sext(r4:2);" },
		{ "part", "r5 = sext(r4:1); r4 = r4 + r6;" },
		{ "part", "r5 = zext(r4:2); r4 = r4 + r6;" },
		{ "part", "local h:2 = r4(2); r5 = sext(h); r4 = r4 + r6;" },
		// A constant narrower than its JVM type, read by a signed operation
		{ "constant", "r5 = zext(r4:2 s< 0x8f5a:2);" },
		{ "constant", "r5 = zext(r4:1 s<= 0x80:1);" },
		{ "constant", "r5 = zext(r4:2 s/ 0xfffe:2);" },
		{ "constant", "r5 = zext(r4:2 s% 0xfff9:2);" },
		{ "constant", "r5 = zext(r4:3 s< 0x8f5a00:3);" },
		{ "constant", "local a:5 = sext(r4); r5 = zext(a s/ 0xfffffffffe:5);" },
		// A signed comparison of 5 to 7 bytes
		{ "long compare", "local a:5 = sext(r4); local b:5 = zext(r4); r5 = zext(a s< b);" },
		{ "long compare", "local a:6 = sext(r4:2); r5 = zext(a s<= 0:6);" },
		{ "long compare", "local a:7 = sext(r4); r5 = zext(a s< 1:7);" },
		// The decoder's folding of constant p-code
		{ "folding", "local t:1 = 1; local f:1 = !t; r5 = zext(f);" },
		{ "folding", "local v:4 = 0x12345678; r5 = v >> 0x80000000:4;" },
		{ "folding", "local w:8 = 0x1234; local s:8 = w << 0x100000000:8; r5 = s:4;" },
		// A block coalesced into the next because it is empty
		{ "empty block", "local t:1 = 7:1 s< 0x98:1; if (t) goto <a>; <a> if (t) goto <b>; " +
			"r5 = *:4 r6; <b>" },
		// Values wider than 8 bytes
		{ "wide", "local a:16 = zext(r4); local b:16 = zext(r6); local d:16 = a - b; " +
			"r5 = d(4);" },
		{ "wide", "local a:16 = zext(r4) << 64; local q:16 = a / zext(r4); r5 = q(8);" },
		{ "wide", "local a:16 = zext(r4); local b:16 = zext(r6); r5 = zext(a s< b);" },
		{ "wide", "local a:16 = zext(r6); r5 = r4 >> a;" },
		{ "wide", "local a:16 = zext(r6); r5 = r4 s>> a;" },
		// Floating point. The values rounded are stored first, so that they are not constants.
		{ "float", "r5 = int2float(r4:2);" },
		{ "float", "r5 = trunc(r4);" },
		{ "float", "*:4 0x10000100:4 = 0x3effffff:4; local x:4 = *:4 0x10000100:4; " +
			"r5 = round(x);" },
		{ "float", "*:4 0x10000100:4 = 0x4b000001:4; local x:4 = *:4 0x10000100:4; " +
			"r5 = round(x);" },
		{ "float", "local x:4 = r4 f* 0x80000000:4; r6 = x f+ x; r5 = 1; if (x) goto <a>; " +
			"r5 = 2; <a>" },
		{ "float", "local d:8 = *:8 r6; local e:8 = d f+ d; r5 = e:4;" },
		// A temporary narrower than an int
		{ "narrow temporary", "local t:1 = r4:1 + 0xa8:1; r5 = 1; if (t) goto <a>; r5 = 2; <a>" },
		// A store inside what is left of a value after a store to its last bytes
		{ "partial write", "local x:8 = zext(r4) * 0x10001:8; x[0,8] = r5:1; x[24,8] = r6(3); " +
			"r5 = x:4; r4 = x(4);" },
		{ "partial write", "local x:8 = zext(r4) * 0x10001:8; x[0,16] = r5:2; x[24,8] = r6(3); " +
			"r5 = x:4; r4 = x(4);" },
		// A load or store in the register space at a fixed offset (r5 is at 0x14)
		{ "fixed register", "r5 = r4 + r6; *[register]:2 0x14:4 = r4:2;" },
		{ "fixed register", "r5 = r4 + r6; r4 = zext(*[register]:2 0x14:4);" },
		// A variable from r2 to the top byte of r5, whose last leg runs over r5's low byte
		{ "wide leg", "local x:13 = *[register]:13 0x8:4; *[register]:1 0x17:4 = 1:1; " +
			"if (r4 s< 0) goto <a>; *[register]:4 0x12:4 = 0:4; <a>" },
		// A load or store in the register space at a computed offset: r5, or r4 for some values
		{ "computed register", "r5 = r4 + r6; local p:4 = ((r4 >> 2) & 4:4) + 0x10:4; " +
			"r4 = *[register]:4 p;" },
		{ "computed register", "r5 = r4 + r6; local p:4 = ((r4 >> 2) & 4:4) + 0x10:4; " +
			"*[register]:4 p = r6;" },
		{ "computed register", "r5 = 7; local p:4 = ((r4 >> 2) & 4:4) + 0x10:4; " +
			"*[register]:4 p = r6; r4 = r5 + 1;" },
		{ "computed register", "r5 = r4 + r6; local p:4 = ((r4 >> 2) & 4:4) + 0x10:4; " +
			"r4 = *[register]:4 p; r5 = 0;" },
		// A constant folded where a branch also leads that was still queued when the passage met
		// its limit of ten strides: this instruction's and the nine branches'
		{ "queued branch", "if (r4 == 1) goto 0x10000004; ".repeat(9) +
			"if (r4 s< 0) goto 0x10000002; r5 = 0;", "r5 = r5 + 3;" },
		// A subroutine called twice in a row. Its return is folded to the first call, and the
		// second leaves the passage, in which nothing reads r5
		{ "missed return", "LR = 0x10000002; goto 0x10000004;",
			"LR = 0x10000006; goto 0x10000004;", "r5 = r4 + r6; return [LR];" },
		// The same where the second returns to 0, as the p-code injected at the first's target
		// has no address of its own
		{ "return to zero", "r5 = 0; LR = 0x10000002; goto 0x10000004;",
			"LR = 0; r5 = r5 + 1; if (r5 != 2) goto 0x10000004; goto 0x10000006;",
			"return [LR];" },
		// A branch over more than a short jump reaches (some 48 KB of the 64 KB a method holds):
		// the classfile writer has the passage's method generated a second time, with long jumps
		{ "second generation", "if (r4 == 0x1000) goto <a>; " + "r5 = r5 * 3 + r6; ".repeat(750) +
			"<a>" },
		// A branch to a constant address, with other code decoded between it and its target. The
		// passage folds r6 = 3 at the target, which is then entered again with another r6. The
		// rounds are counted in memory, which is not folded
		{ "constant target", "r5 = 0; r6 = 3; *:4 0x10000100:4 = 0:4; *:4 0x10000104:4 = 0:4; " +
			"if (r4 == 1) goto 0x10000004; local t:4 = 0x10000002; goto [t];",
			"local m:4 = *:4 0x10000100:4; *:4 0x10000100:4 = m + 1; r5 = r5 + r6; " +
				"if (m == 1) goto 0x10000006; r6 = 5; " +
				"local n:4 = 0x10000002 + *:4 0x10000104:4; goto [n];",
			"r5 = 1;" },
	};

	/** The values of r4 each case runs from */
	static final long[] VALUES = { 0xa15c7658L, 0xf234f0f0L, 0x00001000L, 0xffff8000L };

	/**
	 * Run a case's p-code, each string before its own instruction from START on, from r4 and fixed
	 * r5 and r6: "r4=.. r5=.."
	 */
	String run(PcodeEmulator emu, String[] c, long r4) throws Exception {
		Language lang = currentProgram.getLanguage();
		Address start = lang.getDefaultSpace().getAddress(START);
		emu.getSharedState().setVar(start, CODE.length, true, CODE);
		Address next = start;
		for (int i = 1; i < c.length; i++) {
			emu.inject(next, c[i] + " emu_exec_decoded();");
			next = next.add(2);
		}
		emu.addBreakpoint(next, "1:1");
		emu.addBreakpoint(lang.getDefaultSpace().getAddress(0), "1:1");
		PcodeThread<byte[]> t = emu.newThread();
		t.overrideCounter(start);
		t.overrideContextWithDefault();
		String[] names = { "r4", "r5", "r6" };
		long[] values = { r4, 0x11111111L, 0x01000000L };
		for (int i = 0; i < names.length; i++) {
			Register r = lang.getRegister(names[i]);
			t.getState().setVar(r, t.getArithmetic().fromConst(values[i], 4));
		}
		String error = "";
		try {
			t.run();
		}
		catch (InterruptPcodeExecutionException e) {
			// at the breakpoint after the last instruction, or the one at 0
		}
		catch (Throwable e) {
			Throwable root = e;
			while (root.getCause() != null && root.getCause() != root) {
				root = root.getCause();
			}
			error = " throws " + root.getClass().getSimpleName();
		}
		StringBuilder out = new StringBuilder();
		for (String name : new String[] { "r4", "r5" }) {
			byte[] v = t.getState().getVar(lang.getRegister(name), Reason.INSPECT);
			out.append(String.format(" %s=%08x", name, new BigInteger(1, v).longValue()));
		}
		return out.toString().trim() + error;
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
				String interpreted = run(new PcodeEmulator(lang), c, r4);
				String jit = run(new JitPcodeEmulator(lang, new JitConfiguration(),
					MethodHandles.lookup()), c, r4);
				runs++;
				count[1]++;
				if (!interpreted.equals(jit)) {
					differ++;
					count[0]++;
					println("DIFFERS  r4=%08x  %s  PcodeEmulator: %s  JitPcodeEmulator: %s"
							.formatted(r4, String.join(" | ", Arrays.asList(c).subList(1, c.length)),
								interpreted, jit));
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
