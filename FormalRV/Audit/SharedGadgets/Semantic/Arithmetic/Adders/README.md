# Shared gadgets: Arithmetic/Adders

[Back to the shared gadgets' semantic index](../../README.md)

The relocated Cuccaro adder's two half chains, without a parse: what every program's row of `relocMajChain` and
`relocUmaChainRev` needs. GidneyEkera2021's and CainXu2026's `Arithmetic/Adders` state the parsed rows over them.

- [RelocWords](RelocWords.lean): the words of the middle state, from the source defines to the majority recursion
  (`carryB`, `middleN`, `adder_carry_eq_carryB`), and the MAJ half read at the three bands.
- [RelocMajRow](RelocMajRow.lean): the bands, writers and register `Layout` of the MAJ half; its fold is local and
  well typed (`majGate_gIn`, `majGate_wellTyped`).
- [RelocUmaRow](RelocUmaRow.lean): the sum and the output writer of the UMA half; its fold is local and well typed
  (`umaGate_gIn`, `umaGate_wellTyped`).
