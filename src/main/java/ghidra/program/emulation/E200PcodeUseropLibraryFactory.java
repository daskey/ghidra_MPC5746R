/* ###
 * IP: GHIDRA
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */
package ghidra.program.emulation;

import java.util.*;

import ghidra.app.plugin.processors.sleigh.SleighLanguage;
import ghidra.pcode.exec.*;
import ghidra.pcode.exec.PcodeArithmetic.Purpose;
import ghidra.pcode.exec.PcodeUseropLibraryFactory.UseropLibrary;
import ghidra.pcode.exec.SleighPcodeUseropDefinition.BuilderStage1;
import ghidra.program.model.lang.Register;
import ghidra.program.model.pcode.Varnode;

/**
 * What the e200z4's p-code operations do, for Ghidra's p-code emulators
 *
 * <p>
 * The SLEIGH specification leaves system instructions as named p-code operations (userops),
 * which the decompiler shows as calls. The emulators that compose userop libraries (the
 * {@code PcodeEmulator}, the Debugger's trace emulators and the JIT emulator) find this library
 * through the {@code useropLibs} property of the processor specification. Without it they stop
 * at the first {@code wrteei}, {@code se_isync} or {@code eieio}, which most firmware runs
 * often.
 *
 * <p>
 * What each operation does here:
 * <ul>
 * <li>MSR[EE] is written by {@code wrtee} and {@code wrteei}; an interrupt return sets the MSR
 * from its save register (SRR1, CSRR1, DSRR1, MCSRR1 or GSRR1).</li>
 * <li>Barriers, synchronisation and cache operations change no state the emulator holds:
 * memory is always coherent. {@code dcbz} clears its 32-byte cache line. Instruction cache
 * locks set by {@code icbtls} and cleared by {@code icblc} answer {@code icblq.}</li>
 * <li>The core MPU table is written by {@code mpuwe} and read back by {@code mpure}. Entries
 * are not invalidated by MPU0CSR0[MPUFI] and accesses are not checked against them.</li>
 * <li>Decorated loads and stores access memory at rB with the instruction's size. The
 * decoration in rA asks the device for a further operation (load-and-set, for example),
 * which is not modelled: a load returns the value in memory, which is what the device returns
 * too, but leaves memory as it is.</li>
 * <li>Performance monitor registers hold what {@code mtpmr} writes; counters do not count.</li>
 * <li>The EFPU2 arithmetic, fused multiply-add, compare, sign and float-to-integer
 * instructions give the results the EFPU2 gives (see {@link Efpu2}): no infinities, NaNs or
 * denormals, saturation, one rounding in the fused forms. {@code efscfh} and {@code efscth}
 * convert between single and IEEE binary16.</li>
 * <li>A system call, an illegal instruction, a trap whose condition holds, {@code wait} and
 * the instructions the e200z4 does not implement (the TLB instructions, which an MPU core lacks,
 * and the string instructions {@code lswi}, {@code lswx}, {@code stswi} and {@code stswx})
 * stop the emulator through {@code emu_swi()}, as a software interrupt. In
 * {@code PcodeEmulator}, resuming continues
 * with the next instruction and the destination register unchanged. The JIT emulator stops
 * with the counter on the instruction, so resuming runs it again: set the counter past it to
 * go on.</li>
 * </ul>
 */
@UseropLibrary(id = "mpc5746r.e200")
public class E200PcodeUseropLibraryFactory implements PcodeUseropLibraryFactory {
	@Override
	public <T> PcodeUseropLibrary<T> create(SleighLanguage language,
			PcodeArithmetic<T> arithmetic) {
		return new E200PcodeUseropLibrary<>(language, arithmetic);
	}

	public static class E200PcodeUseropLibrary<T> extends AnnotatedPcodeUseropLibrary<T> {
		/** MAS0 bits that select an MPU entry: SEL, INST, the two candidates for SHD and ESEL */
		static final long MAS0_SELECTOR = 0x338F0000L;
		static final long MAS0_VALID = 0x80000000L;
		/** e200z4 cache lines are 32 bytes */
		static final long LINE_MASK = ~31L;

		record MpuEntry(long mas0, long mas1, long mas2, long mas3) {}

		private final PcodeArithmetic<T> arithmetic;
		private final Register[] mas;
		private final Register summaryOverflow;
		private final Map<Long, MpuEntry> mpu = new HashMap<>();
		private final Set<Long> lockedLines = new HashSet<>();
		private final Map<Long, Long> pmr = new HashMap<>();

		public E200PcodeUseropLibrary(SleighLanguage language, PcodeArithmetic<T> arithmetic) {
			this.arithmetic = arithmetic;
			this.mas = new Register[] { register(language, "MAS0", "spr270"),
				register(language, "MAS1", "spr271"), register(language, "MAS2", "spr272"),
				register(language, "MAS3", "spr273") };
			this.summaryOverflow = language.getRegister("xer_so");
		}

		private static Register register(SleighLanguage language, String name, String spr) {
			Register register = language.getRegister(name);
			return register != null ? register : language.getRegister(spr);
		}

		private static String noOperation() {
			return "";
		}

		/**
		 * The body for an instruction the e200z4 does not execute: interrupt, then give the
		 * output what it held, for an emulator that ignores software interrupts. (After an
		 * interrupt, PcodeEmulator goes on after the operation and leaves its output as it was.)
		 */
		private static String unimplemented(List<Varnode> args, String keep) {
			return args.get(0) == null ? "emu_swi();" : """
					emu_swi();
					__op_output = %s;
					""".formatted(keep);
		}

		private long concrete(T value) {
			return arithmetic.toLong(value, Purpose.OTHER);
		}

		// ---- Machine state register --------------------------------------------------

		@PcodeUserop
		public SleighPcodeUseropDefinition WriteExternalEnable(BuilderStage1 builder) {
			return builder.params("s").body(_ -> """
					MSR = (MSR & ~0x8000) | (s & 0x8000);
					""").build();
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition WriteExternalEnableImmediate(BuilderStage1 builder) {
			return builder.params("e").body(_ -> """
					MSR = (MSR & ~0x8000) | (zext(e & 1) << 15);
					""").build();
		}

		// Interrupt returns: MSR = the save register; the SLEIGH branches to the saved address
		private static SleighPcodeUseropDefinition restoreMsr(BuilderStage1 builder) {
			return builder.params("msr", "saved").body(_ -> "__op_output = saved;").build();
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition returnFromInterrupt(BuilderStage1 builder) {
			return restoreMsr(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition returnFromCriticalInterrupt(BuilderStage1 builder) {
			return restoreMsr(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition returnFromDebugInterrupt(BuilderStage1 builder) {
			return restoreMsr(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition returnFromMachineCheckInterrupt(
				BuilderStage1 builder) {
			return restoreMsr(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition returnFromGuestInterrupt(BuilderStage1 builder) {
			return restoreMsr(builder);
		}

		// ---- Barriers and synchronisation ---------------------------------------------

		@PcodeUserop
		public SleighPcodeUseropDefinition sync(BuilderStage1 builder) {
			return builder.params("l").body(_ -> noOperation()).build();
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition memoryBarrier(BuilderStage1 builder) {
			return builder.params("mo").body(_ -> noOperation()).build();
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition enforceInOrderExecutionIO(BuilderStage1 builder) {
			return builder.body(_ -> noOperation()).build();
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition instructionSynchronize(BuilderStage1 builder) {
			return builder.body(_ -> noOperation()).build();
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition mpuSynchronize(BuilderStage1 builder) {
			return builder.body(_ -> noOperation()).build();
		}

		// ---- Interrupts the program asks for --------------------------------------------

		@PcodeUserop
		public SleighPcodeUseropDefinition syscall(BuilderStage1 builder) {
			return builder.params("level").body(_ -> "emu_swi();").build();
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition illegal(BuilderStage1 builder) {
			return builder.body(_ -> "emu_swi();").build();
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition waitForInterrupt(BuilderStage1 builder) {
			return builder.body(_ -> "emu_swi();").build();
		}

		/**
		 * tw: trap when any condition selected by TO holds (16 signed less, 8 signed greater,
		 * 4 equal, 2 unsigned less, 1 unsigned greater)
		 */
		@PcodeUserop
		public SleighPcodeUseropDefinition trapWord(BuilderStage1 builder) {
			return builder.params("to", "a", "b").body(args -> {
				int size = args.get(2).getSize();
				String b = args.get(3).getSize() < size ? "sext(b)" : "b";
				return """
						local other:%d = %s;
						local holds:1 = (((to & 16) != 0) && (a s< other))
							|| (((to & 8) != 0) && (a s> other))
							|| (((to & 4) != 0) && (a == other))
							|| (((to & 2) != 0) && (a < other))
							|| (((to & 1) != 0) && (a > other));
						if (!holds) goto <done>;
						emu_swi();
						<done>
						""".formatted(size, b);
			}).build();
		}

		// ---- Instructions the e200z4 does not implement ------------------------------

		@PcodeUserop
		public SleighPcodeUseropDefinition lswxOp(BuilderStage1 builder) {
			return builder.params("d", "a", "b").body(args -> unimplemented(args, "d")).build();
		}

		/** stswx stores the byte this returns at a + b: the byte already there */
		@PcodeUserop
		public SleighPcodeUseropDefinition stswxOp(BuilderStage1 builder) {
			return builder.params("s", "a", "b")
					.body(args -> unimplemented(args, "*[ram]:1 (a + b)"))
					.build();
		}

		/** lswi, which this language gives as an operation (e200_isa.sinc): it loads nothing */
		@PcodeUserop
		public SleighPcodeUseropDefinition lswiOp(BuilderStage1 builder) {
			return builder.params("d", "a", "nb").body(args -> unimplemented(args, null)).build();
		}

		/** stswi, which this language gives as an operation (e200_isa.sinc): it stores nothing */
		@PcodeUserop
		public SleighPcodeUseropDefinition stswiOp(BuilderStage1 builder) {
			return builder.params("s", "a", "nb").body(args -> unimplemented(args, null)).build();
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition TLBRead(BuilderStage1 builder) {
			return builder.body(args -> unimplemented(args, null)).build();
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition TLBWrite(BuilderStage1 builder) {
			return builder.params("d", "a", "ws").body(args -> unimplemented(args, "d")).build();
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition TLBSearchIndexed(BuilderStage1 builder) {
			return builder.params("d", "ea").body(args -> unimplemented(args, "d")).build();
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition TLBSynchronize(BuilderStage1 builder) {
			return builder.body(args -> unimplemented(args, null)).build();
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition invalidateTLB(BuilderStage1 builder) {
			return builder.params("ea").body(args -> unimplemented(args, null)).build();
		}

		// ---- Decorated storage -----------------------------------------------------------

		private static SleighPcodeUseropDefinition loadOfOutputSize(BuilderStage1 builder) {
			return builder.params("decoration", "ea").body(args -> """
					__op_output = *[ram]:%d ea;
					""".formatted(args.get(0).getSize())).build();
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition decoratedLoad(BuilderStage1 builder) {
			return loadOfOutputSize(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition decoratedLoadCacheBypass(BuilderStage1 builder) {
			return loadOfOutputSize(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition decoratedStore(BuilderStage1 builder) {
			return storeOfValueSize(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition decoratedStoreCacheBypass(BuilderStage1 builder) {
			return storeOfValueSize(builder);
		}

		private static SleighPcodeUseropDefinition storeOfValueSize(BuilderStage1 builder) {
			return builder.params("decoration", "ea", "value").body(args -> """
					*[ram]:%d ea = value;
					""".formatted(args.get(3).getSize())).build();
		}

		// ---- Caches --------------------------------------------------------------------------

		/** dcbz and dcbzl: clear the 32-byte line holding ea */
		@PcodeUserop
		public SleighPcodeUseropDefinition dataCacheBlockClearToZero(BuilderStage1 builder) {
			return builder.params("ea").body(_ -> """
					local line = ea & ~31;
					*[ram]:8 line = 0:8;
					*[ram]:8 (line + 8) = 0:8;
					*[ram]:8 (line + 16) = 0:8;
					*[ram]:8 (line + 24) = 0:8;
					""").build();
		}

		private static SleighPcodeUseropDefinition cacheHint(BuilderStage1 builder) {
			return builder.params("ea").body(_ -> noOperation()).build();
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition dataCacheBlockAllocate(BuilderStage1 builder) {
			return cacheHint(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition dataCacheBlockFlush(BuilderStage1 builder) {
			return cacheHint(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition dataCacheBlockInvalidate(BuilderStage1 builder) {
			return cacheHint(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition dataCacheBlockStore(BuilderStage1 builder) {
			return cacheHint(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition dataCacheBlockTouch(BuilderStage1 builder) {
			return cacheHint(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition dataCacheBlockTouchForStore(BuilderStage1 builder) {
			return cacheHint(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition dataCacheCongruenceClassInvalidate(
				BuilderStage1 builder) {
			return cacheHint(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition dataCacheBlockClearLock(BuilderStage1 builder) {
			return cacheHint(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition prefetchDataCacheBlockLockSet(BuilderStage1 builder) {
			return cacheHint(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition prefetchDataCacheBlockLockSetX(
				BuilderStage1 builder) {
			return cacheHint(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition instructionCacheBlockInvalidate(
				BuilderStage1 builder) {
			return cacheHint(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition instructionCacheBlockTouch(BuilderStage1 builder) {
			return cacheHint(builder);
		}

		@PcodeUserop
		public SleighPcodeUseropDefinition instructionCacheCongruenceClassInvalidate(
				BuilderStage1 builder) {
			return cacheHint(builder);
		}

		/** icbtls: lock the instruction cache line holding ea */
		@PcodeUserop
		public void prefetchInstructionCacheBlockLockSetX(long ea) {
			lockedLines.add(ea & LINE_MASK);
		}

		/** icblc: clear the lock of the instruction cache line holding ea */
		@PcodeUserop
		public void instructionCacheBlockClearLock(long target, long ea) {
			lockedLines.remove(ea & LINE_MASK);
		}

		/** icblq.: CR0 = 0b00 || locked || XER[SO] (cr0 holds LT GT EQ SO from bit 3 down) */
		@PcodeUserop
		public T queryInstructionCacheBlockLock(@OpExecutor PcodeExecutor<T> executor,
				long target, long ea) {
			long summary =
				concrete(executor.getState().getVar(summaryOverflow, executor.getReason())) & 1;
			long locked = lockedLines.contains(ea & LINE_MASK) ? 2 : 0;
			return arithmetic.fromConst(locked | summary, 1);
		}

		// ---- Performance monitor ---------------------------------------------------------

		@PcodeUserop
		public long moveFromPerformanceMonitorRegister(long number) {
			return pmr.getOrDefault(number, 0L);
		}

		@PcodeUserop
		public void moveToPerformanceMonitorRegister(long number, long value) {
			pmr.put(number, value & 0xFFFFFFFFL);
		}

		// ---- Core memory protection unit ----------------------------------------------

		/** mpuwe: write MAS0-MAS3 to the entry MAS0 selects */
		@PcodeUserop
		public void mpuWriteEntry(long mas0, long mas1, long mas2, long mas3) {
			mpu.put(mas0 & MAS0_SELECTOR,
				new MpuEntry(mas0 & 0xFFFFFFFFL, mas1 & 0xFFFFFFFFL, mas2 & 0xFFFFFFFFL,
					mas3 & 0xFFFFFFFFL));
		}

		/**
		 * mpure: read the entry MAS0 selects into MAS0-MAS3. An entry never written reads as
		 * not valid, with only its selector in MAS0.
		 */
		@PcodeUserop
		public void mpuReadEntry(@OpExecutor PcodeExecutor<T> executor, long mas0) {
			long selector = mas0 & MAS0_SELECTOR;
			MpuEntry entry = mpu.getOrDefault(selector, new MpuEntry(selector, 0, 0, 0));
			long[] values = { entry.mas0(), entry.mas1(), entry.mas2(), entry.mas3() };
			PcodeExecutorState<T> state = executor.getState();
			for (int i = 0; i < mas.length; i++) {
				state.setVar(mas[i], arithmetic.fromConst(values[i], mas[i].getMinimumByteSize()));
			}
		}

		// ---- Half precision (EFPU2 efscfh, efscth) ------------------------------------------

		@PcodeUserop(functional = true, hasSideEffects = false)
		public int convertHalfToFloat(int half) {
			return Float.floatToRawIntBits(Float.float16ToFloat((short) half));
		}

		@PcodeUserop(functional = true, hasSideEffects = false, signed = false)
		public int convertFloatToHalf(int single) {
			return Float.floatToFloat16(Float.intBitsToFloat(single)) & 0xFFFF;
		}

		// ---- EFPU2 arithmetic, compares and conversions (Efpu2) -------------------------
		// Each takes the result of the p-code float operation before it, which the
		// callotherfixups of the compiler specification hand the decompiler, and computes the
		// EFPU2's result from the operands that follow

		/** {@code efsadd} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int floatAdd(int plain, int a, int b) {
			return Efpu2.add(a, b);
		}

		/** {@code efssub} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int floatSubtract(int plain, int a, int b) {
			return Efpu2.subtract(a, b);
		}

		/** {@code efsmul} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int floatMultiply(int plain, int a, int b) {
			return Efpu2.multiply(a, b);
		}

		/** {@code efsdiv} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int floatDivide(int plain, int a, int b) {
			return Efpu2.divide(a, b);
		}

		/** {@code efsmadd} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int floatMultiplyAdd(int plain, int a, int b, int d) {
			return Efpu2.multiplyAdd(a, b, d);
		}

		/** {@code efsmsub} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int floatMultiplySubtract(int plain, int a, int b, int d) {
			return Efpu2.multiplySubtract(a, b, d);
		}

		/** {@code efsnmadd} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int floatNegativeMultiplyAdd(int plain, int a, int b, int d) {
			return Efpu2.negativeMultiplyAdd(a, b, d);
		}

		/** {@code efsnmsub} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int floatNegativeMultiplySubtract(int plain, int a, int b, int d) {
			return Efpu2.negativeMultiplySubtract(a, b, d);
		}

		/** {@code efsabs} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int floatAbsolute(int plain, int a) {
			return Efpu2.absolute(a);
		}

		/** {@code efsnabs} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int floatNegativeAbsolute(int plain, int a) {
			return Efpu2.negativeAbsolute(a);
		}

		/** {@code efsneg} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int floatNegate(int plain, int a) {
			return Efpu2.negate(a);
		}

		/** {@code efscmpgt, efststgt} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public boolean floatCompareGreater(int plain, int a, int b) {
			return Efpu2.greater(a, b);
		}

		/** {@code efscmplt, efststlt} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public boolean floatCompareLess(int plain, int a, int b) {
			return Efpu2.less(a, b);
		}

		/** {@code efscmpeq, efststeq} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public boolean floatCompareEqual(int plain, int a, int b) {
			return Efpu2.equal(a, b);
		}

		/** {@code efsctui} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int convertFloatToUnsignedInteger(int plain, int b) {
			return Efpu2.toInteger(b, false, false, false);
		}

		/** {@code efsctsi} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int convertFloatToSignedInteger(int plain, int b) {
			return Efpu2.toInteger(b, true, false, false);
		}

		/** {@code efsctuf} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int convertFloatToUnsignedFraction(int plain, int b) {
			return Efpu2.toInteger(b, false, true, false);
		}

		/** {@code efsctsf} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int convertFloatToSignedFraction(int plain, int b) {
			return Efpu2.toInteger(b, true, true, false);
		}

		/** {@code efsctuiz} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int convertFloatToUnsignedIntegerTowardZero(int plain, int b) {
			return Efpu2.toInteger(b, false, false, true);
		}

		/** {@code efsctsiz} */
		@PcodeUserop(functional = true, hasSideEffects = false)
		public int convertFloatToSignedIntegerTowardZero(int plain, int b) {
			return Efpu2.toInteger(b, true, false, true);
		}
	}
}
