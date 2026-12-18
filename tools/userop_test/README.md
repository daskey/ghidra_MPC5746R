# Userop library tests

`RunUseropTests.java` runs instructions whose semantics are named p-code operations (userops)
in Ghidra's `PcodeEmulator`, or with the argument `jit` in its JIT-accelerated form
(`JitPcodeEmulator`), and checks what this extension's userop library,
`E200PcodeUseropLibraryFactory` (`mpc5746r.e200`), makes them do:

- `wrteei` and `wrtee` write MSR[EE] and nothing else;
- `se_rfi`, `se_rfci`, `se_rfdi`, `se_rfmci` and `se_rfgi` set the MSR from SRR1, CSRR1,
  DSRR1, MCSRR1 or GSRR1 and continue at SRR0, CSRR0, DSRR0, MCSRR0 or GSRR0;
- `se_isync`, `sync`, `mbar`, `eieio` and `mpusync` only move on;
- `se_sc`, `e_sc`, `se_illegal`, `wait` and a trap whose condition holds stop the
  emulator with a software interrupt, and a trap whose condition fails does not;
- the string instructions (`lswi`, `lswx`, `stswi`, `stswx`) and the TLB instructions stop
  it too, with no register or memory changed, and in `PcodeEmulator` none changed after
  resuming;
- decorated loads and stores, with and without cache bypass, read and write memory at rB
  with the instruction's size;
- `dcbz` clears its 32-byte line and the other cache instructions leave memory as it is;
- `mpure` reads back what `mpuwe` wrote, and an entry never written as not valid;
- `mfpmr` reads back what `mtpmr` wrote, and 0 for a register never written;
- `efscfh` and `efscth` convert between single and binary16, rounding to nearest even;
- the EFPU2 arithmetic, fused multiply-adds, sign operations, compares and conversions to
  integers and fractions give the results of the SPE manual's tables and EB689: cases at
  the edges (infinities, NaNs, denormals, overflow, underflow, ties, saturation), and random
  operands against Java's IEEE 754 single precision and `Math.fma` where the two agree.

It also checks three things whose semantics are plain p-code: `mtmsr` puts rS in the whole MSR;
`mtspr` and `mfspr` of XER move SO, OV and CA, which Ghidra keeps apart from XER; and the
reservation: `lwarx`, with either EH hint, sets it, and `stwcx.` then stores, sets CR0[EQ] and
clears it; without it, `stwcx.` stores nothing and clears CR0[EQ].

Each case first decodes its instruction words and checks the mnemonic, so a case cannot pass
on a different instruction. Run it on a blank program with the extension installed from
this checkout:

```
python -c "open('blank.bin', 'wb').write(bytes(0x1000))"

<ghidra>/support/analyzeHeadless <project dir> UseropTest -import blank.bin \
    -loader BinaryLoader -loader-baseAddr 10000000 -processor PowerPC:BE:32:VLE-e200 -noanalysis \
    -scriptPath <repo>/tools/userop_test -postScript RunUseropTests.java -deleteProject
```

For the JIT, add `jit` after `RunUseropTests.java`. Each instruction of a case then gets a
passage of its own, and a step runs one passage.

It prints each failed check and the number of checks, and the script fails if any check
failed. On Ghidra built from source at 795a611 all 9,671 checks pass in `PcodeEmulator` and all
9,608 in the JIT, which skips the checks after resuming. Without the library, the emulator stops
at the first instruction, `wrteei`, because its userop is not defined.
