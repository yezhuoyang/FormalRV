# Shared gadgets: Compilation/Admission

[Back to the shared gadgets' semantic index](../../README.md)

- [Contracts](Contracts.lean): one admission precondition per gadget of `GE2021.shared.prog` (`preCell`,
  `preAdder`, `preMulAdd`, `preModExp`, `preReadout`, ...) over the quantum width `Q` and the data width `D`,
  with the register helpers `val`, `Disj`, `pos`, `span`, `zone`. GidneyEkera2021's
  `Compilation/Admission/Contracts` pairs them with its parsed gadgets as `Contract`s; Zhou2025's admission
  reuses them.
