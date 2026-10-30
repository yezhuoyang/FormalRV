# Shared gadgets: Arithmetic/Contracts

[Back to the shared gadgets' semantic index](../../README.md)

The geometry of the coherent leaf rows that `GE2021.shared.prog` states for its arithmetic gadgets, and the
arithmetic reference state.

- [HoareSharedLeafRows](HoareSharedLeafRows.lean): `CCGeom`, the layout of the coherent leaf rows.
- [HoareSharedArithLeaves](HoareSharedArithLeaves.lean): the parameter context `MCtx` of the majority leaves
  (`MCtx.bind`).
- [HoareArithmeticRequires](HoareArithmeticRequires.lean): the block-index bound of the preparation/arithmetic
  boundary (`block_index_lt`).
- [HoareArithmeticReference](HoareArithmeticReference.lean): the arithmetic reference is the ideal inverse-QFT
  input (`arithmetic_reference_eq_cosetKet`, with the packed-input equivalences `packedInputEquiv`).
