# Shared gadgets: Preparation

[Back to the shared gadgets' semantic index](../README.md)

[CopyWindow](CopyWindow.lean) holds the `Nat` model `xorBitAtN` of the header define `xorBitAt` (`x` with bit `p` replaced by `x_p ⊕ v`) and its bit
lemmas: the regrouping `xorBitAtN_group`, and that it touches bit `p` and nothing else (`testBit_xorBitAtN_at`,
`testBit_xorBitAtN_off`).

[HoarePreparationRequires](HoarePreparationRequires.lean) states `Conditions`, the numeric input conditions of the
exact preparation theorem (padding, modulus and inverse bounds, disjoint registers).

- [CopyWindow](CopyWindow.lean)
- [HoarePreparationRequires](HoarePreparationRequires.lean)
