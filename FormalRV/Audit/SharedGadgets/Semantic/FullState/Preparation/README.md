# Shared gadgets: FullState/Preparation

[Back to the shared gadgets' semantic index](../../README.md)

The program-independent parts of the full-state rows of the preparation gadgets. GidneyEkera2021's
`FullState/Preparation` modules of the same names state the rows on the parse of `GE2021.prog`.

- [CopyWindow](CopyWindow.lean): the geometry `CWGeom` and bindings `cwBinds` of `copyWindowTo`.
- [Coset](Coset.lean): the coset preparation from zero as an action (`coset_action`, `prepZeroN`, `CosetGeom`,
  `cosetBinds`).
- [Hadamards](Hadamards.lean): the two-band ket of `hadamards` and its pair action (`fullKet2Body`,
  `had_pairAction`, `hadBinds`).
