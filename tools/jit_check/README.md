# JIT emulator checks

Ghidra's `JitPcodeEmulator` translates p-code into JVM bytecode and is meant as a near drop-in
replacement for `PcodeEmulator`. The module's tests run in both: give `jit` as the last argument
of `RunVleTests.java`, `RunLspTests.java` or `RunUseropTests.java`. On Ghidra built from source at
795a611, the JIT gets e200 instructions wrong where the interpreter gets them right. They are
Ghidra's faults, not the module's: the same p-code gives the right results in `PcodeEmulator`, and
the module's SLEIGH does not work around them.

`patches/` corrects them in Ghidra's source, together with the other faults that running random
p-code, and then a whole firmware's functions, in both emulators found in the JIT. There are
fifteen patches, one commit each on 795a611, and all but the fourteenth add tests to Ghidra's JIT
test suite. `RunJitChecks.java` shows each fault in a line or a few of e200 p-code, run in both
emulators.

## The faults

Only the first patch changes results of the module's tests (see below), which run one instruction
at a time. The eleventh and twelfth change what whole functions compute, the fourteenth lets the
JIT translate the longest of them at all, and the fifteenth keeps what one function's run leaves in
the emulator from changing a later run. The others correct p-code that neither reaches, and
`RunJitChecks.java` reaches it with p-code of its own.

### 1. Narrow parts, constants and wide signed comparisons

`0001-JIT-extend-narrow-parts-constants-and-wide-signed-co.patch`

The JIT holds a value that is narrower than its JVM primitive with the bits above it extended as
the reader asks (zero or sign extension). Three paths didn't:

1. **A part of a register that the passage also uses whole.** The register is held in one JVM
   local, and a part of it (`r4:1`, `r4:2`, `r4(2)`) is read by shifting the local right. The
   result was then converted to the reader's type. That conversion masks or sign-extends only
   when it narrows, so a reader as wide as the local kept the bytes above the part, and a sign
   extension was not made. With r4 = 0xa15c7658, `r4 = zext(r4:1);` left r4 as it was, where the
   interpreter gives 0x58. `r5 = sext(r4:1); r4 = r4 + r6;` copied all of r4 into r5.
   (`IntInIntHandler`, `IntInLongHandler` and `LongInLongHandler`.)
2. **A constant narrower than 4 or 8 bytes, read by a signed operation.** A constant was loaded
   zero-extended, whatever extension the reader asked for. So a signed comparison, division or
   remainder saw a negative 1-, 2-, 3-, 5-, 6- or 7-byte constant as positive:
   `r4:2 s< 0x8f5a:2` was true for r4:2 = 0x1000, and `r4:2 s/ 0xfffe:2` was 0 for any r4.
   (`ConstValGen`.)
3. **A signed comparison of 5 to 7 bytes.** Both operands were read zero-extended, so a negative
   value compared as a large positive one: `sext(r4) s< 1:7` was false for a negative r4.
   (`IntPredBinOpGen`. Its 1- to 4-byte path reads the operands as the operation asks.)

The patch extends the part from its own size after the shift, loads a constant extended from its
own size as the reader asks, and reads the operands of a 5- to 8-byte comparison as the
operation asks.

Tests: `testPartsOfVariablesUsedWhole`, `testNarrowConstantsInSignedOps` and
`testSignedCompareOf5To7Bytes` in the Toy code generator tests.

### 2. Folding

`0002-JIT-fold-BOOL_NEGATE-and-large-shift-amounts-as-the-.patch`

The passage decoder folds constant p-code before code is generated. Two of its operations
disagreed with the interpreter:

- `BOOL_NEGATE` complemented every bit, so `!1` folded to 0xfe rather than 0.
- The shifts read their amount as a signed 32-bit `int`. An amount of 2^31 or more failed or
  shifted the wrong way, and one of 2^32 or more kept only its low 32 bits, so a shift by
  0x100000000 left the value as it was. The interpreter gives 0, or the sign for `INT_SRIGHT`,
  for any amount of at least the value's width.

Tests: `testBoolNegate` and `testShiftsByWidthOrMore` in the folded arithmetic tests;
`testBoolNegateFolded` and `testShiftsFoldedByWidthOrMore` in `FoldingJitCodeGeneratorTest`.

### 3. Empty blocks

`0003-JIT-generate-a-coalesced-empty-block-s-transition-an.patch`

A block whose ops are all unused, and which can only fall through, is merged into the next block.
When the block before it ended in a branch, the next block's code was not generated, though a
branch into the empty block still reaches it. And no block transition was generated for the
merged block, so a variable that the next block brings into scope was not set on that path, and
the generated class failed the JVM's verification.

Tests: `testCoalescedEmptyBlockAfterBranch` and
`testCoalescedEmptyBlocksBirthNextBlockVariables` in the Toy code generator tests.

### 4. Values wider than 8 bytes

`0004-JIT-multi-precision-subtract-divide-signed-compare-a.patch`

The JIT holds these in 32-bit legs.

- `INT_SUB` sign-extended each leg before subtracting, so a leg with its top bit set put a false
  borrow into the next.
- `INT_DIV` and `INT_REM` (Knuth's algorithm D) divided signed where the algorithm needs unsigned
  arithmetic, left part of the product out of a step, and added the divisor back sign-extended,
  so quotients and remainders could be wrong.
- `INT_SLESS` and `INT_SLESSEQUAL` compared the lower legs signed. Only the top legs are signed.
- A right shift of an `int` or `long` value by a multi-leg amount, or of a multi-leg value by an
  `int` or `long` amount, called runtime methods that did not exist (`NoSuchMethodError`).

Tests: two new cases of `testIntSubMpIntOpGen`; `testIntDivRemMpIntOpGenMultiLegDivisor`,
`testIntSLessMpIntOpGenLowerLegs` and `testIntShiftRightMixedMpIntOpGen` in the Toy code generator
tests.

### 5. Floats

`0005-JIT-float-conversions-rounding-and-predicates-as-the.patch`

- `INT2FLOAT` read its input unsigned, so a negative input narrower than its JVM type became a
  large positive value: `int2float(r4:2)` with r4:2 = 0x8000 gave 32768 rather than -32768.
- `TRUNC` to 4 bytes saturated, as the JVM's conversion does: 3e9 gave 0x7fffffff, where the
  interpreter keeps the low 32 bits of the 8-byte result.
- `ROUND` of a 4-byte float added 0.5 in float precision, where the sum can round up: 0.49999997
  rounded to 1, and 8388609 to 8388610.
- A float used as a condition was compared with 0.0, so -0.0 was false. The interpreter tests
  its bits.
- A float could not be converted to or from an integer of another size: the conversion asserted
  that the sizes matched.

Tests: `testCBranchOpGenFloatPredicate` and `testFloatInt2FloatOpGenNarrow`, and new cases of
`testFloatTruncOpGen` and `testFloatRoundOpGen`, in the Toy code generator tests.

### 6. Loads, parts of wide registers and narrow temporaries

`0006-JIT-multi-precision-loads-and-partial-variables-narr.patch`

- A `LOAD` used as an 8-byte float read 4 of its 8 bytes, and failed ("Size mismatch").
- A `LOAD` of a value wider than 8 bytes took its legs in the wrong order for the byte order.
- A variable that is part of a register wider than 8 bytes (the lower 10 bytes of an x86 XMM
  register, say) was handled as though it filled its legs: writing it lost the register's other
  bytes, and reading it took them in. Nor could it hold a float.
- A temporary narrower than an `int` kept the carry out of its own size, which showed when it was
  tested or extended. With r4:1 = 0x58, `r4:1 + 0xa8:1` is 0, but the JIT branched as though it
  were not.

Tests: `testLoadDoubleOpGen`, `testMpIntLoadStoreParts`, `testIntAddNarrowTempOpGen` and
`testFloatVarSubPieces` in the Toy code generator tests; four tests of x86's parts of XMM
registers in `X86JitCodeGeneratorTest`.

### 7. A store inside what is left of a value

`0007-JIT-a-store-inside-part-of-an-earlier-value-keeps-th.patch`

The JIT notes which value last defined each byte of a register. A store inside one of these
values splits it into what is left before the store and what is left after it. The part after the
store got the wrong size, so it could run over a value stored later, or leave a gap. A read of the
whole register then stopped at the overrunning part and didn't see the later value, so the JIT
dropped the store of that value as unused. For example,
`local x:8 = zext(r4) * 0x10001:8; x[0,8] = r5:1; x[24,8] = r6(3); r5 = x:4;` lost the byte from
r5: from r4 = 0xa15c7658, r5 = 0x11111111 and r6 = 0x01000000, it gave r5 = 0x01b47658, where the
interpreter gives 0x01b47611. In a 4-byte register the overrun hides nothing, so on the e200 this
takes a wider value.

Tests: `testStoreInsideRemainingPart` in the Toy code generator tests, and
`testX86StoreInsideRemainingPart` in `X86JitCodeGeneratorTest`.

### 8. Registers at a fixed offset

`0008-JIT-a-register-load-or-store-at-a-fixed-offset-goes-.patch`

P-code can load or store in the register space at an offset that is fixed once the instruction is
decoded (`*[register]:4 regaddr`). PowerPC's `lswi` and `stswi`, AArch64's SIMD instructions by
element and Dalvik do. The JIT's analysis took such an access as a read or write of the register
there, but the generated code read or wrote the emulator's state directly, past the JVM locals that
hold the registers. So a load missed a value that was still in a local, and a store was undone when
the local was written back: after `r5 = r4 + r6; *[register]:2 0x14:4 = r4:2;` (r5 is at 0x14), r5
kept the whole sum. The patch makes the access a copy from or to the register, as the interpreter
does.

Test: `testFixedRegisterLoadStore` in the Toy code generator tests.

### 9. The last leg of a variable

`0009-JIT-births-and-retirements-copy-only-a-variable-s-ow.patch`

The JIT holds a variable wider than 8 bytes in 32-bit legs, and the last leg can run up to 3 bytes
past the variable. Reading the variable into its legs, and writing it back, copied those bytes too,
so writing it back could put an old value over a newer one that another variable had written there.
For example, on x86, with 13 bytes of XMM1 read into one variable, a byte then stored at the top
of XMM1, and 4 bytes stored inside the 13 on one path, the JIT lost the top byte on that path. The
patch copies only the variable's own bytes, shifted into place on a big-endian target.

Tests: `testRetireLegPastVariable` in the Toy code generator tests, and
`testX86RetireLegPastVariable` in `X86JitCodeGeneratorTest`.

### 10. Registers at a computed offset

`0010-JIT-a-register-load-or-store-at-a-computed-offset.patch`

A load or store in the register space at an offset computed at run time can reach any register.
SPARC's register windows, SuperH's register bank, PA-RISC's choice of space register and PIC24's
nested loop registers work this way. Such a load stopped the JIT ("Indirect non-memory access?").
Such a store went to the emulator's state, past the JVM locals: a later read of the register
missed it, and writing back the register's local undid it. Folding also kept using a constant it
had for a register that the store changed. The patch writes every live variable back to the state
before such an access and, after a store, reads them all in again, as the JIT does around a userop
that can touch any register. A load counts as a use of every definition that it could read, and
folding forgets the registers after a store.

Test: `testComputedRegisterLoadStore` in the Toy code generator tests.

### 11. Constants past a branch left in the queue

`0011-JIT-re-validate-constants-at-the-targets-of-branches.patch`

The decoder folds constants along the way it decodes first, and then checks them against every
other branch inside the passage. It stops decoding at a limit, ten strides by default, and a branch
that was still queued then became a branch inside the passage only after that check, if its target
had been decoded meanwhile. So a constant stayed folded at a place that such a branch also reaches,
with another value. In `if (r4 != 0) goto next; r5 = 0;` with `next: r5 = r5 + 3;`, r5 became 3
even where the branch was taken. The place is an entry of the passage, too, so later passages that
jump there got the constant as well. The patch settles the queued branches before the check.

Test: `testNotFoldedAtTargetOfBranchLeftByQuota` in `FoldingJitCodeGeneratorTest`.

### 12. What only a missed return reads

`0012-JIT-keep-what-only-the-exit-of-a-missed-indirect-bra.patch`

A subroutine's return is an indirect branch. When the decoder knows the link register, it folds the
return to that address, and the subroutine's caller continues in the same passage. If the check
above then finds other values of the link register, the generated code compares the target with the
folded one and leaves the passage if they differ. The analysis of which results are used did not
know of that exit. So where a passage calls a subroutine twice in a row, every flow it knew of
stayed inside, and a register that the subroutine sets and nothing in the passage reads was taken
for unused: after the second return it still had its old value. The patch counts every live
register as used where an indirect branch can leave the passage this way.

Test: `testMissedBranchIndKeepsWhatOnlyTheExitReads` in `FoldingJitCodeGeneratorTest`.

### 13. A folded target with p-code of its own

`0013-JIT-compare-a-presumed-branch-target-that-is-an-inje.patch`

The comparison above took the folded address from the first p-code operation there. For p-code
that the user injected (`inject`, or a breakpoint), that operation carries no address, and it
read as 0. So a return to such a place always left the passage, which is right but slow, and a
return to address 0 went to the injected p-code instead. The patch takes the address at which the
operation was decoded.

Test: `testMissedBranchIndToZeroNotTakenForInject` in `FoldingJitCodeGeneratorTest`.

### 14. A method generated a second time

`0014-JIT-a-run-method-generated-a-second-time-gets-labels.patch`

The JIT writes a passage as one JVM method, through the JDK's classfile API. A JVM branch holds a
16-bit offset. Where a branch of the method reaches further (the method is then longer than
32 KB), the API calls the generator a second time, with a new code builder, to write the jumps
long. The generator kept the label of each block and its exception handlers from the first call,
and a label belongs to the builder that made it, so the API refused them: the JIT threw
`IllegalStateException: Unexpected label context` and translated no such passage. The patch has
each call make its labels and handlers anew.

A method holds 64 KB at most, so the fault shows only in passages of 32 to 64 KB of bytecode: a
long function, or one with p-code injected at many of its instructions. The patch adds no test to
Ghidra's suite. `RunJitChecks.java` has a case (`second generation`).

### 15. The target of a branch that stays constant

`0015-JIT-re-validate-the-target-of-an-indirect-branch-tha.patch`

The check of the eleventh patch follows the passage's branches from its start, and at every entry
of the passage it lets go of all constants. It did not follow an indirect branch whose target is
still constant when the check gets there. It went on with whatever code had been decoded next
instead. So the target, and all that only it leads to, kept the constants with which the decoder
first came there. That is right for that way in, but the target is an entry of the passage, too,
and a later jump there from other code ran with the first way's constants:

```
10000000: r6 = 3; if (r4 == 1) goto 0x10000004; local t:4 = 0x10000002; goto [t];
10000002: r5 = r5 + r6; ...
```

Entered at 0x10000002 with r6 = 5, r5 rose by 3. Any `mtctr` and `bctr` to a fixed address can do
this, and so can injected p-code that ends with such a branch. The JIT keeps its passages for as
long as the emulator lives, so what a function computed depended on what had run before it. In a
firmware's functions this showed as an endless loop: one function's passage, with a wait skipped by
injected p-code, kept a register of its own for the code after it, and other functions that came
there later never ended. The patch follows the branch whether or not its target is still constant.

Test: `testNotFoldedAtTargetOfConstantBranchInd` in `FoldingJitCodeGeneratorTest`.

## What the faults change for the e200

On Ghidra at 795a611, with the tests' arguments in their READMEs:

| Test | `PcodeEmulator` | JIT | JIT with the patches |
|---|---|---|---|
| `tools/vle_test` (145,140 runs) | 142,954 agree, none differ | 711 differ | none differ |
| `tools/lsp_test` (156,000 tests) | all match | 1,996 mismatches in 76 instructions | all match |
| `tools/userop_test` (9,671 checks, 9,608 in the JIT) | all pass | all pass | all pass |

All of these differences come from the first two faults of the first patch.

Parts of registers:

- `se_extsb`, `se_extsh`, `se_extzb` and `se_extzh`: 425 of 1,193 results.
- `extsb`, `extsh` and their record forms: 36 of 1,956 results.
- `sthbrx` when rS is rB: 2 of 480 results.
- The LSP halfword multiply-accumulates: 1,654 mismatches. These are `zvmhsfaahs`,
  `zvmhsfanhs`, `zvmhsfraahs`, `zvmhsfranhs`, `zvmhsiaahs`, `zvmhsianhs`, `zvmhsuiaahs`,
  `zvmhsuianhs`, `zvmhuiaahs` and `zvmhuianhs`, at up to 223 of 250 tests each.

Signed operations on narrow constants:

- `e_cmph16i`: 248 of 728 results.
- The saturation tests of 70 LSP instructions: 342 mismatches. These are `zvneghs` (41),
  `zvabshs` (40), `zvneghos` (27), and the fractional multiplies and dot products (2 to 8
  each).

The totals were measured on runtimes with only the first fault corrected, then with the first
two. The third fault changes no result, since no e200 instruction compares 5- to 7-byte values.
Nor do the other patches change a result of these tests. The only e200 values wider than 8 bytes
are the 16-byte products of `e_mulli` and `e_mull2i.`, which the JIT multiplies correctly. VLE code
reaches registers only by name: only Book E instructions of the e200 language load or store in the
register space, `lswi` and `stswi` at a fixed offset, and `mfsrin`, `mtsrin` and `mtsrdin` at a
computed one. And the tests run one instruction at a time, so they call no subroutine.

Whole functions do. On 2,131 functions of an engine ECU's firmware, each from 12 sets of random
inputs, the JIT with only the first ten patches left other results in memory than `PcodeEmulator`
in 56 of them. With the first thirteen, it does in none. The fourteenth changes no result: without
it the JIT throws when it translates a passage too long for a short jump, as it did for 6 of the
13,381 functions of that firmware, and for many more once p-code is injected at each instruction
that reads a float. The fifteenth matters where one emulator runs many functions in turn: with the
first fourteen, whether some of that firmware's functions came to an end depended on which had run
before them.

## Not covered

- **NaN payloads:** when an input of a float operation is a NaN, the interpreter's result is the
  canonical quiet NaN, while the JIT keeps the input's payload, as the JVM's arithmetic does.
  P-code leaves a NaN's encoding undefined, so this is not a fault, and the patches keep it. No
  result of the module's tests shows it.
- **Wide integers to floats:** the interpreter converts an integer to a float through a double.
  `INT2FLOAT` of an integer with more than 53 significant bits to a 4-byte float can then round
  twice and be one unit off, where the JIT rounds once, correctly. This is a fault in the
  interpreter, which the patches leave. No result of the module's tests shows it.
- **Interrupts:** a userop can stop the emulator with a software interrupt (`emu_swi`): a
  system call, `se_illegal`, `wait`, or a trap whose condition holds. `PcodeEmulator` stops
  inside the instruction, and resuming finishes it and goes on with the next. The JIT cannot
  resume inside an instruction, so it stops with the counter on the instruction. Resuming
  runs the instruction again, and it stops again. To go on, set the counter past the
  instruction. This is how the JIT works, not a fault in it.

## Running the checks

Run these in a scratch directory, on Ghidra with the extension installed from this checkout:

```
python -c "open('blank.bin', 'wb').write(bytes(0x1000))"

<ghidra>/support/analyzeHeadless <project dir> JitCheck -import blank.bin \
    -loader BinaryLoader -loader-baseAddr 10000000 -processor PowerPC:BE:32:VLE-e200 -noanalysis \
    -scriptPath <repo>/tools/jit_check -postScript RunJitChecks.java -deleteProject
```

Each case runs from four values of r4. The script prints each run whose results differ between
the emulators, with the exception if the JIT throws one, a count for each group of cases and a
total, and it fails if any run differs. On Ghidra at 795a611, 139 of the 168 runs of the groups of
the first thirteen patches differ:

| Group | Patch | Runs that differ |
|---|---|---|
| part | 1 | 13 of 20 |
| constant | 1 | 23 of 24 |
| long compare | 1 | 8 of 12 |
| folding | 2 | 12 of 12 |
| empty block | 3 | 4 of 4 |
| wide | 4 | 17 of 20 |
| float | 5, and 6 for the load | 16 of 24 |
| narrow temporary | 6 | 1 of 4 |
| partial write | 7 | 8 of 8 |
| fixed register | 8 | 8 of 8 |
| wide leg | 9, and 8 for the access | 4 of 4 |
| computed register | 10 | 14 of 16 |
| queued branch | 11 | 3 of 4 |
| missed return | 12 | 4 of 4 |
| return to zero | 13 | 4 of 4 |

With those patches, none of them differ. Each group agrees from the last of its patches on: with
only the first six, 45 runs differ, then 37, 26, 25, 11, 8, 4 and 0 as each of the next seven is
added.

The groups of the last two patches have 4 runs each and were not run at 795a611. All 4 of
`second generation` differ with the first thirteen patches (the JIT throws), and all 4 of `constant
target` with the first fourteen. With all fifteen, none of the 176 runs differ.

## Applying the patches

The patches apply to Ghidra's source at 795a611:

```
cd <ghidra source>
git checkout 795a611
git am <repo>/tools/jit_check/patches/*.patch
gradle buildGhidra
```

`git apply` takes them too, in the same order. Then install the extension into the new build.
The patches change only the JIT's classes in `Ghidra/Framework/Emulation`, and add tests to
`Ghidra/Framework/Emulation/src/test` and `Ghidra/Test/IntegrationTest/src/test.slow`. The JIT's
tests in those two pass after each of the first thirteen patches: with those, 790 run (16 ignored,
as at 795a611) and none fail. With all fifteen, the JIT's 20 test classes were run by themselves,
with Java's assertions off: 796 tests, none fail. With assertions on,
`testRetireLegPastVariable` and `testX86RetireLegPastVariable` of the ninth patch stop at one in
`JitAllocationModel` that expects a value over several variables to be longer than 4 bytes. The
code after it handles the shorter ones, and those tests' results are right.
