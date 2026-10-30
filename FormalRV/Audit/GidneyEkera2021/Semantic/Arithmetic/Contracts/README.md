# GidneyEkera2021: Arithmetic/Contracts

[Back to semantic index](../../README.md)

Arithmetic admission checks register bounds, disjoint operands and the meaning of each parsed arithmetic row. These are the conditions needed before a caller can use an adder or multiplier theorem.

**Example:** if an output register overlaps its supposedly unchanged input, the usual addition contract cannot be applied.

The arithmetic reference state (`HoareArithmeticReference`) and the block-index bound are in
[SharedGadgets/Semantic/Arithmetic/Contracts](../../../../SharedGadgets/Semantic/Arithmetic/Contracts/README.md).

- [HoareArithmeticRequires](HoareArithmeticRequires.lean)
- [HoareSharedArithLeaves](HoareSharedArithLeaves.lean)
- [SmallRows](SmallRows.lean)
