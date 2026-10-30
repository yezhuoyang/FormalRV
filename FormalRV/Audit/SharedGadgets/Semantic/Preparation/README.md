# Shared gadgets: Preparation

[Back to the shared gadgets' semantic index](../README.md)

- [CopyWindow](CopyWindow.lean): the `Nat` model `xorBitAtN` of the header define `xorBitAt` (`x` with bit `p`
  replaced by `x_p ⊕ v`) and its bit lemmas (`xorBitAtN_group`, `testBit_xorBitAtN_at`,
  `testBit_xorBitAtN_off`), and the copied window `copyWindowN` (`testBit_copyWindowN_at`,
  `testBit_copyWindowN_off`).
- [HoarePreparationRequires](HoarePreparationRequires.lean): `Conditions`, the numeric input conditions of the
  exact preparation theorem (padding, modulus and inverse bounds, disjoint registers).
- [HoareCoherentPrepRows](HoareCoherentPrepRows.lean): the amplitude family of a prepared register
  (`amplitudeOver`).
- [HoareInitialState](HoareInitialState.lean): the support of the normalized all-zero state
  (`normalized_zero_support`).
- [HoareLoadedPreparation](HoareLoadedPreparation.lean): the prepared two-coset vector of the loaded arithmetic
  (`preparedVector`).
- [HoareModExpPreparationHandoff](HoareModExpPreparationHandoff.lean): the two-coset preparation as an input of the
  modular-exponentiation row (`PreparationIndex`, `preparationKey`, `preparation_key_admitted`).
