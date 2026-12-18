# LSP semantics tests

Runs every LSP instruction in Ghidra's p-code emulator (`PcodeEmulator`), or in its
JIT-accelerated form (`JitPcodeEmulator`), and compares the results with
`lsp_model.py`, an independent Python model written directly from the pseudo-RTL of the
NXP *Lightweight Signal Processing APU Reference Manual* (Rev. 3, section 1.6).

`lsp_tests.py gen` builds a raw test image with random register values, biased toward
saturation edge cases. It uses rD=r4 (pair r4:r5), rA=r6, rB=r7 and a data region at
0x100000 for the loads and stores. `RunLspTests.java` steps each test instruction once and
records the registers, the CR fields, SPEFSCR and any memory writes.

Run the steps in a scratch directory; the test files are written to the current directory:

```
python <repo>/tools/lsp_test/lsp_tests.py gen 250

<ghidra>/support/analyzeHeadless <project dir> LspTest -import lsp_tests.bin \
    -loader BinaryLoader -loader-baseAddr 0 -processor PowerPC:BE:32:VLE-e200 -noanalysis \
    -scriptPath <repo>/tools/lsp_test \
    -postScript RunLspTests.java lsp_tests.tsv lsp_results.tsv 100000 102000 pcode \
    -deleteProject

python <repo>/tools/lsp_test/lsp_tests.py check
```

The language must be the one built from this checkout, so install the extension first.
The last argument of `gen` is the number of tests per instruction (half as many, at least
20, for loads and stores).

The last argument of `RunLspTests.java` picks the emulator: `pcode` (the default) or `jit`.
The tests lie 4 bytes apart, so for the JIT each distinct instruction word is copied to a slot
of its own, with an empty inject after it that ends its passage there. Each test then runs
the passage of its word once. The JIT reads memory at a constant address (rA=0) directly,
without the emulator's callbacks, so the start of the image is copied into the emulator
first.

## Results

With 250 tests per instruction, on Ghidra built from source at 795a611: 156,000 tests of 624
instructions, all of which match the model in `PcodeEmulator`.

Ghidra's JIT at 795a611 gives 1,996 mismatches in 76 instructions, from two faults in how it
extends narrow values (see `tools/jit_check`):

- 1,654 are in ten halfword multiply-accumulates, from parts of registers read with the
  register's other bytes. These are `zvmhsfaahs`, `zvmhsfanhs`, `zvmhsfraahs`,
  `zvmhsfranhs`, `zvmhsiaahs`, `zvmhsianhs`, `zvmhsuiaahs`, `zvmhsuianhs`, `zvmhuiaahs` and
  `zvmhuianhs`, at up to 223 of 250 tests each.
- 342 are in the saturation tests of 70 instructions, where a signed compare reads a 2-byte
  constant as positive. These are `zvneghs` (41), `zvabshs` (40), `zvneghos` (27), and the
  fractional multiplies and dot products (2 to 8 each).

With `tools/jit_check/ghidra-jit-extension.patch` applied to Ghidra, all 156,000 match.
