# JIT emulator checks

Ghidra's `JitPcodeEmulator` translates p-code into JVM bytecode and is meant as a near drop-in
replacement for `PcodeEmulator`. The module's tests run in both: give `jit` as the last argument
of `RunVleTests.java`, `RunLspTests.java` or `RunUseropTests.java`. On Ghidra built from source at
795a611, the JIT gets e200 instructions wrong where the interpreter gets them right. The cause is
three faults in how the JIT extends values narrower than a JVM `int` or `long`. They are Ghidra's
faults, not the module's: the same p-code gives the right results in `PcodeEmulator`, and the
module's SLEIGH does not work around them.

`RunJitChecks.java` shows each fault in a line of p-code, run in both emulators.
`ghidra-jit-extension.patch` corrects all three in Ghidra's source.

## The faults

The JIT holds a value that is narrower than its JVM primitive with the bits above it extended
as the reader asks (zero or sign extension). Three paths don't:

1. **A part of a register that the passage also uses whole.** The register is held in one JVM
   local, and a part of it (`r4:1`, `r4:2`, `r4(2)`) is read by shifting the local right. The
   result is then converted to the reader's type. That conversion masks or sign-extends only
   when it narrows, so a reader as wide as the local keeps the bytes above the part, and a sign
   extension is not made. With r4 = 0xa15c7658, `r4 = zext(r4:1);` leaves r4 as it was, where
   the interpreter gives 0x58. `r5 = sext(r4:1); r4 = r4 + r6;` copies all of r4 into r5.
   (`IntInIntHandler`, `IntInLongHandler` and `LongInLongHandler`.)
2. **A constant narrower than 4 or 8 bytes, read by a signed operation.** A constant is loaded
   with its value zero-extended, whatever extension the reader asks for. So a signed comparison,
   division or remainder sees a negative 1-, 2-, 3-, 5-, 6- or 7-byte constant as positive:
   `r4:2 s< 0x8f5a:2` is true for r4:2 = 0x1000, and `r4:2 s/ 0xfffe:2` is 0 for any r4.
   (`ConstValGen`.)
3. **A signed comparison of 5 to 7 bytes.** Both operands are read zero-extended, so a negative
   value compares as a large positive one: `sext(r4) s< 1:7` is false for a negative r4.
   (`IntPredBinOpGen`. Its 1- to 4-byte path reads the operands as the operation asks.)

The patch adds the missing extension in each place:

1. After the shift, the part is converted from the local's width to its own, which drops or
   sign-extends the bytes above it, before it is converted to the reader's type.
2. A constant is loaded extended from its own size, as the reader asks.
3. The operands of a 5- to 8-byte comparison are read as the operation asks, as the int path
   reads them.

## What the faults change for the e200

On Ghidra at 795a611, with the tests' arguments in their READMEs:

| Test | `PcodeEmulator` | JIT | JIT with the patch |
|---|---|---|---|
| `tools/vle_test` (145,140 runs) | 142,954 agree, none differ | 711 differ | none differ |
| `tools/lsp_test` (156,000 tests) | all match | 1,996 mismatches in 76 instructions | all match |
| `tools/userop_test` (9,671 checks, 9,608 in the JIT) | all pass | all pass | all pass |

Fault 1, parts of registers:

- `se_extsb`, `se_extsh`, `se_extzb` and `se_extzh`: 425 of 1,193 results.
- `extsb`, `extsh` and their record forms: 36 of 1,956 results.
- `sthbrx` when rS is rB: 2 of 480 results.
- The LSP halfword multiply-accumulates: 1,654 mismatches. These are `zvmhsfaahs`,
  `zvmhsfanhs`, `zvmhsfraahs`, `zvmhsfranhs`, `zvmhsiaahs`, `zvmhsianhs`, `zvmhsuiaahs`,
  `zvmhsuianhs`, `zvmhuiaahs` and `zvmhuianhs`, at up to 223 of 250 tests each.

Fault 2, signed operations on narrow constants:

- `e_cmph16i`: 248 of 728 results.
- The saturation tests of 70 LSP instructions: 342 mismatches. These are `zvneghs` (41),
  `zvabshs` (40), `zvneghos` (27), and the fractional multiplies and dot products (2 to 8
  each).

The totals were measured on runtimes with only fault 1 corrected, then with faults 1 and 2.
Fault 3 changes no result of the module's tests, since no e200 instruction compares 5- to
7-byte values; only `RunJitChecks.java` shows it.

## Not covered

- `ShiftedMpIntHandler` reads parts of values wider than 8 bytes, and converts its top leg the
  same way as fault 1. The multi-precision constant paths of `ConstValGen` also ignore the
  extension asked for. No e200 register is that wide, so neither is tested or patched.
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
the emulators, a count for each fault and a total, and it fails if any run differs. On Ghidra
at 795a611, 44 of the 56 runs differ: 13 of 20 for fault 1, 23 of 24 for fault 2 and 8 of 12
for fault 3. With the patch, none differ.

## Applying the patch

The patch applies to Ghidra's source at 795a611:

```
cd <ghidra source>
git apply <repo>/tools/jit_check/ghidra-jit-extension.patch
gradle buildGhidra
```

Then install the extension into the new build. The patch changes only the five classes named
above, in `Ghidra/Framework/Emulation`.
