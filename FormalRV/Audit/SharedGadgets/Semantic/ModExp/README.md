# Shared gadgets: ModExp

[Back to the shared gadgets' semantic index](../README.md)

The loaded lookup/add cell of the modular exponentiation in `GE2021.shared.prog`, as data actions on words, with no
parse in them.

- [HoareLoadedArithmetic](HoareLoadedArithmetic.lean): the cell's data action `loadedAddAction`.
- [HoareLoadedLoop](HoareLoadedLoop.lean): the multiplication-pass invariant (`loaded_decode_off`,
  `decoded_window_of_word`).
- [HoareLoadedComposition](HoareLoadedComposition.lean): a pass's fold leaves every wire outside its target
  (`pass_fold_off`).
- [HoareLoadedModExp](HoareLoadedModExp.lean): the modular-exponentiation loop as a data fold over alternating
  registers (`activeBase`).
- [HoareLoadedSupport](HoareLoadedSupport.lean): the physical-basis permutation of the cell (`loadedPermutation`).
- [HoareLoadedNormalization](HoareLoadedNormalization.lean): the two-coset family's coefficients and distinct
  labels (`two_coset_amplitude_weight`, `two_coset_index_injective`).
- [HoareLoadedPassError](HoareLoadedPassError.lean): the support error of one pass (`passResidue`, `passBasis`).
- [HoareLoadedStateValue](HoareLoadedStateValue.lean): the finite-register arithmetic of the loaded contracts (`passSumN`,
  `updateN`, `mulPN`, `mulWN`, `stepN`, `stateN`) and its bounds and word forms.
- [HoareLoadedStateAction](HoareLoadedStateAction.lean): the state recurrence is the arithmetic of the pass actions
  (`pass_word_bits`, `multiplicationAction_words`, `modexp_fold_words`).
- [HoareLoadedStateSource](HoareLoadedStateSource.lean): the data columns `postLow`, `postHigh` of the
  `gModExpIdealLoaded` postcondition.
