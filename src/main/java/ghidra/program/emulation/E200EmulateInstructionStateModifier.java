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

import java.util.function.IntBinaryOperator;
import java.util.function.IntUnaryOperator;

import ghidra.pcode.emulate.Emulate;
import ghidra.pcode.emulate.EmulateInstructionStateModifier;
import ghidra.pcode.memstate.MemoryState;
import ghidra.program.model.address.AddressSpace;
import ghidra.program.model.pcode.Varnode;

/**
 * What the e200z4's p-code operations do in Ghidra's deprecated emulator ({@code Emulate},
 * behind {@code EmulatorHelper}), which does not use userop libraries
 *
 * <p>
 * It defines the operations that need nothing beyond registers and memory, as
 * {@link E200PcodeUseropLibraryFactory} does: the EFPU2 arithmetic, compares and conversions
 * ({@link Efpu2}) and the half-precision conversions, MSR[EE] writes, interrupt returns,
 * barriers and cache operations, {@code dcbz} and decorated storage. It keeps no MPU table,
 * performance monitor registers or instruction cache locks: {@code mpuwe}, {@code mpure},
 * {@code mtpmr}, {@code mfpmr}, {@code icbtls}, {@code icblc} and {@code icblq.} stop the
 * deprecated emulator with an unimplemented-operation error, as system calls, traps,
 * {@code wait} and the instructions the e200z4 lacks do.
 *
 * <p>
 * The processor specification names this class in its
 * {@code emulateInstructionStateModifierClass} property. Ghidra's newer emulators create it too,
 * but the userop library's definitions take precedence there. It is compiled only against a
 * Ghidra that still has the deprecated emulator (see build.gradle).
 */
@SuppressWarnings("removal")
public class E200EmulateInstructionStateModifier extends EmulateInstructionStateModifier {
	private static final long MSR_EE = 0x8000L;
	private static final long LINE_MASK = ~31L;

	private static final String[] NO_OPERATIONS = { "sync", "memoryBarrier",
		"enforceInOrderExecutionIO", "instructionSynchronize", "mpuSynchronize",
		"dataCacheBlockAllocate", "dataCacheBlockFlush", "dataCacheBlockInvalidate",
		"dataCacheBlockStore", "dataCacheBlockTouch", "dataCacheBlockTouchForStore",
		"dataCacheCongruenceClassInvalidate", "dataCacheBlockClearLock",
		"prefetchDataCacheBlockLockSet", "prefetchDataCacheBlockLockSetX",
		"instructionCacheBlockInvalidate", "instructionCacheBlockTouch",
		"instructionCacheCongruenceClassInvalidate" };

	private static final String[] INTERRUPT_RETURNS = { "returnFromInterrupt",
		"returnFromCriticalInterrupt", "returnFromDebugInterrupt",
		"returnFromMachineCheckInterrupt", "returnFromGuestInterrupt" };

	public E200EmulateInstructionStateModifier(Emulate emu) {
		super(emu);
		AddressSpace ram = language.getDefaultSpace();

		// MSR[EE] from bit 16 of rS (wrtee) or from the instruction (wrteei)
		registerPcodeOpBehavior("WriteExternalEnable", (emulate, out, in) -> {
			MemoryState state = emulate.getMemoryState();
			long msr = state.getValue("MSR");
			state.setValue("MSR", msr & ~MSR_EE | state.getValue(in[0]) & MSR_EE);
		});
		registerPcodeOpBehavior("WriteExternalEnableImmediate", (emulate, out, in) -> {
			MemoryState state = emulate.getMemoryState();
			long msr = state.getValue("MSR");
			state.setValue("MSR", msr & ~MSR_EE | (state.getValue(in[0]) & 1) << 15);
		});
		// MSR = the save register; the SLEIGH branches to the saved address
		for (String name : INTERRUPT_RETURNS) {
			registerPcodeOpBehavior(name, (emulate, out, in) -> {
				MemoryState state = emulate.getMemoryState();
				state.setValue(out, state.getValue(in[1]));
			});
		}
		for (String name : NO_OPERATIONS) {
			registerPcodeOpBehavior(name, (emulate, out, in) -> {
			});
		}
		// dcbz clears the 32-byte cache line
		registerPcodeOpBehavior("dataCacheBlockClearToZero", (emulate, out, in) -> {
			MemoryState state = emulate.getMemoryState();
			long line = state.getValue(in[0]) & LINE_MASK;
			for (int i = 0; i < 32; i += 8) {
				state.setValue(ram, line + i, 8, 0);
			}
		});
		// Decorated storage: a plain access at rB; the decoration in rA is not modelled
		for (String name : new String[] { "decoratedLoad", "decoratedLoadCacheBypass" }) {
			registerPcodeOpBehavior(name, (emulate, out, in) -> {
				MemoryState state = emulate.getMemoryState();
				long ea = state.getValue(in[1]);
				state.setValue(out, state.getValue(ram, ea, out.getSize()));
			});
		}
		for (String name : new String[] { "decoratedStore", "decoratedStoreCacheBypass" }) {
			registerPcodeOpBehavior(name, (emulate, out, in) -> {
				MemoryState state = emulate.getMemoryState();
				long ea = state.getValue(in[1]);
				state.setValue(ram, ea, in[2].getSize(), state.getValue(in[2]));
			});
		}

		registerPcodeOpBehavior("convertHalfToFloat", (emulate, out, in) -> output(emulate, out,
			Float.floatToRawIntBits(Float.float16ToFloat((short) input(emulate, in[0])))));
		registerPcodeOpBehavior("convertFloatToHalf", (emulate, out, in) -> output(emulate, out,
			Float.floatToFloat16(Float.intBitsToFloat(input(emulate, in[0]))) & 0xFFFF));

		// The EFPU2 operations: the first input is the result of the p-code float operation
		// before it, which the decompiler reads; the EFPU2's result comes from the operands
		binary("floatAdd", Efpu2::add);
		binary("floatSubtract", Efpu2::subtract);
		binary("floatMultiply", Efpu2::multiply);
		binary("floatDivide", Efpu2::divide);
		ternary("floatMultiplyAdd", Efpu2::multiplyAdd);
		ternary("floatMultiplySubtract", Efpu2::multiplySubtract);
		ternary("floatNegativeMultiplyAdd", Efpu2::negativeMultiplyAdd);
		ternary("floatNegativeMultiplySubtract", Efpu2::negativeMultiplySubtract);
		unary("floatAbsolute", Efpu2::absolute);
		unary("floatNegativeAbsolute", Efpu2::negativeAbsolute);
		unary("floatNegate", Efpu2::negate);
		binary("floatCompareGreater", (a, b) -> Efpu2.greater(a, b) ? 1 : 0);
		binary("floatCompareLess", (a, b) -> Efpu2.less(a, b) ? 1 : 0);
		binary("floatCompareEqual", (a, b) -> Efpu2.equal(a, b) ? 1 : 0);
		unary("convertFloatToUnsignedInteger", b -> Efpu2.toInteger(b, false, false, false));
		unary("convertFloatToSignedInteger", b -> Efpu2.toInteger(b, true, false, false));
		unary("convertFloatToUnsignedFraction", b -> Efpu2.toInteger(b, false, true, false));
		unary("convertFloatToSignedFraction", b -> Efpu2.toInteger(b, true, true, false));
		unary("convertFloatToUnsignedIntegerTowardZero",
			b -> Efpu2.toInteger(b, false, false, true));
		unary("convertFloatToSignedIntegerTowardZero", b -> Efpu2.toInteger(b, true, false, true));
	}

	private interface IntTernaryOperator {
		int apply(int a, int b, int c);
	}

	private static int input(Emulate emulate, Varnode in) {
		return (int) emulate.getMemoryState().getValue(in);
	}

	private static void output(Emulate emulate, Varnode out, int value) {
		long mask = out.getSize() >= 8 ? -1L : (1L << 8 * out.getSize()) - 1;
		emulate.getMemoryState().setValue(out, value & 0xFFFFFFFFL & mask);
	}

	private void unary(String name, IntUnaryOperator op) {
		registerPcodeOpBehavior(name,
			(emulate, out, in) -> output(emulate, out, op.applyAsInt(input(emulate, in[1]))));
	}

	private void binary(String name, IntBinaryOperator op) {
		registerPcodeOpBehavior(name, (emulate, out, in) -> output(emulate, out,
			op.applyAsInt(input(emulate, in[1]), input(emulate, in[2]))));
	}

	private void ternary(String name, IntTernaryOperator op) {
		registerPcodeOpBehavior(name, (emulate, out, in) -> output(emulate, out,
			op.apply(input(emulate, in[1]), input(emulate, in[2]), input(emulate, in[3]))));
	}
}
