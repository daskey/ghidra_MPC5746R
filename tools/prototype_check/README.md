# Prototype check

A saved program keeps one prototype (decoded form) for each combination of constructors its
instructions take, and when it opens rebuilds each prototype from the bytes of the first
instruction that had it. A change to the SLEIGH files that makes some instructions of such a
group take another constructor does not reach a saved program by itself: the whole group
follows the constructor that the first instruction now takes. Ghidra decodes every
instruction again only when the language's `version` in `ppc_32_e200.ldefs` differs from
the one the program was saved with.

`StalePrototypes.java` counts, by mnemonic, the instructions of a saved program whose stored
prototype is not what the current language decodes from their own bytes and context, and
how many of those have different p-code. Run it with the changed SLEIGH files and the old
version, on a program saved before the change:

```
analyzeHeadless <project dir> <project name> -process <program> -noanalysis -readOnly \
    -scriptPath tools/prototype_check -postScript StalePrototypes.java
```

A count above zero shows that the change needs a new minor version. Zero on one program does
not show that it doesn't: another program may hold the instructions the change splits off.

## Results

A program of the test firmware saved with version 1.8 (419,304 instructions), opened with
the SLEIGH files of 1.9:

| Version in `ppc_32_e200.ldefs` | Stale | With different p-code |
|---|---|---|
| 1.8 | 6: 2 `mfspr`, 4 `mtspr` | 6 |
| 1.9 (upgraded on opening) | 0 | 0 |

The six are the moves from and to XER. They had shared a prototype with the moves of other
SPRs, whose first instruction still takes the general constructor, so they kept the stock
p-code that copies XER whole and ignores SO, OV and CA.
