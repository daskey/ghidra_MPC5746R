# VLE semantics tests

Runs VLE instructions in Ghidra's p-code emulator (`PcodeEmulator`, with the module's userop
library), or in its JIT-accelerated form (`JitPcodeEmulator`), from random register states and compares every result with `vle_model.py`, an independent Python model written from the Power ISA 2.06 Book
VLE and EREF 2.0 descriptions, and for EFPU2 from the SPE Programming Environments Manual
and EB689, not from the SLEIGH or the module's Java.

The instructions tested are listed in `mnemonics.txt`: those that four firmware images for
the MPC5746R use, except the ones with opaque semantics (DCR, MPU, decorated storage, MSR
and interrupt control, barriers), plus the record, carry and overflow forms of the integer
instructions they use and every form of the conditional branch. That is integer arithmetic
with CA, OV and SO, logic, shifts and rotates, compares, CR logic, the CR moves, `mcrxr`, and
`mfspr` and `mtspr` of XER, LR and CTR (of any other SPR, rD is not defined), loads and stores
in all addressing forms including byte-reversed
and cache-bypass, load/store multiple, branches, the saturating e200z425 instructions and
EFPU2, with the EFPU2 instructions the images do not use whose results the emulator computes
as the hardware does (`efsnabs`, `efsnmadd`, the `efscmp` compares, `efsctuf` and `efsctsf`).
The string instructions are left out: EIS does not have them, and the emulators stop on them,
which `tools/userop_test` checks.

`RunVleTests.java` decodes random instruction words (biased toward the X-form and EFPU2
opcodes, some with the operand fields cleared, and toward `mfspr` and `mtspr` of XER, LR and
CTR) and keeps up to N distinct encodings of each
mnemonic. Each encoding is stepped once from each of M random states: r0-r31, cr0-cr7, SO,
OV, CA, LR and CTR, with edge values (0, 1, 0x7fffffff, 0x80000000, 0xffffffff, shift
counts around 32, CTR near 1). For EFPU2 the GPRs hold normal single-precision values of
varied magnitude, any encoding (for results beyond the normal range), and the encodings at
the edges of the EFPU2's rules: zeros, denormals, infinities, NaNs, the largest and
smallest normal numbers, values halfway between two integers, and values around 1, 2^31 and
2^32 for the conversions. Memory holds the test image and, outside it, a pattern of the
address that the model reproduces; stores are recorded and undone. `vle_tests.py check` then compares all registers, CR fields, XER bits, LR, CTR,
the next PC and the stored bytes.

Run the steps in a scratch directory with the extension installed from this checkout:

```
python -c "open('blank.bin', 'wb').write(bytes(0x40000))"

<ghidra>/support/analyzeHeadless <project dir> VleTest -import blank.bin \
    -loader BinaryLoader -loader-baseAddr 10000000 -processor PowerPC:BE:32:VLE-e200 -noanalysis \
    -scriptPath <repo>/tools/vle_test \
    -postScript RunVleTests.java <repo>/tools/vle_test/mnemonics.txt results.tsv 2 40 12 40000000 \
    -deleteProject

python <repo>/tools/vle_test/vle_tests.py check results.tsv
```

The arguments of `RunVleTests.java` are the mnemonic list, the output, the random seed,
the encodings per mnemonic, the states per encoding and the number of random words to try.
The image must start at 0x10000000 and be 256 KB, the layout `vle_tests.py` assumes.

A seventh argument picks the emulator: `pcode` (the default) or `jit`. The JIT translates
each instruction into a passage of its own and runs that passage once for each state. An
empty inject after the instruction ends the passage there, and the passages that its exits
lead to are not translated. The JIT reads and writes memory at a constant address, d(0),
directly, without the emulator's callbacks. So the 64 KB at each end of memory are filled
with the pattern before the runs, and compared after each run to find its stores.

## Results

With the arguments above, on Ghidra built from source at 795a611: 12,095 encodings of 314
mnemonics, 145,140 runs. 142,954 results agree with the model and none differ; 2,186 are
skipped (below).

In `JitPcodeEmulator`, Ghidra's JIT at 795a611 gives 711 results that differ, from two
faults in how it extends narrow values (see `tools/jit_check`):

| Instructions | Results that differ | Fault |
|---|---|---|
| `e_cmph16i` | 248 of 728 | a signed compare reads a 2-byte constant as positive |
| `se_extsb`, `se_extsh`, `se_extzb`, `se_extzh` | 425 of 1,193 | a part of a register is read with the register's other bytes |
| `extsb`, `extsb.`, `extsh`, `extsh.` | 36 of 1,956 | the same |
| `sthbrx` with rS = rB | 2 of 480 | the same |

With `tools/jit_check/ghidra-jit-extension.patch` applied to Ghidra, the JIT's results are
the interpreter's: 142,954 agree with the model and none differ.

In an earlier run of 130,188 (283 mnemonics), Ghidra's own semantics for the instructions
that `e200_isa.sinc` corrects gave 5,688 results that differ, all in these instructions of
Ghidra's `ppc_vle.sinc` and `ppc_instructions.sinc`:

| Instructions | Results that differ | Ghidra's semantics | Correct |
|---|---|---|---|
| `e_b<cc>l`, `e_bdnzl`, `e_bdzl` (conditional branch and link) | 4,800 of 9,600 | sets LR only when taken, and calls the address stored in the word at the target | sets LR either way and calls the target |
| `e_rlwinm`, `e_rlwimi` | 239 of 1,199 | with MB > ME, a mask without bits MB and ME | bits MB to 31 and 0 to ME |
| `se_srw`, `se_sraw` | 251 of 1,211 | shift by the low 5 bits of rY | the low 6 bits: 32 to 63 shift all bits out |
| `se_sraw`, `se_srawi` | 13 of 493 for `se_srawi` | CA set for a negative value and any nonzero shift | CA set when 1 bits are shifted out of a negative value |
| `e_crorc` | 162 of 642 | crBB \| ~crBA | crBA \| ~crBB |
| `divw.` | 223 of 689 | sets OV and SO as `divwo.` does | leaves XER as it is |

## Skipped cases

The model raises `Skip` where the architecture leaves the result undefined or where the
module's p-code deliberately differs (see the modelling notes in the module README):

- divide by zero and 0x80000000 / -1 (`divw`, `divwu` and their record and overflow forms)
- update forms with rA=0 or rA=rD, `e_lmw` and `e_ldmvgprw` with rA in the loaded range
- accesses that wrap past 0xFFFFFFFF, where the emulator stops with a fault
- `efsmax`/`efsmin` of operands that are not zero or normal numbers, which the module models
  with IEEE p-code, and of equal values, which differ only in the sign of zero
- `efssqrt` of operands other than +0 and positive normal numbers, also IEEE p-code
- `lwarx` at an address that is not a multiple of 4, where the core takes an alignment
  interrupt
- `mtocrf` with a mask that selects no field or more than one, which leaves the CR undefined
- `se_bctr`/`se_bctrl` with an odd CTR, which the p-code does not round down
