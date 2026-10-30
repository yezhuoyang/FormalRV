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
- [HoareModExpSupport](HoareModExpSupport.lean): the support comparison across complete arithmetic passes
  (`passPermutation`, `two_pass_support_discrepancy`).
- [HoareModExpError](HoareModExpError.lean): the support and vector error of the modular-exponentiation loop
  (`modexp_support_discrepancy`, `logicalResidue`, `idealFamily`).
- [HoarePassResidue](HoarePassResidue.lean): the ideal residue of a complete loaded pass (`passResidue_end`,
  `two_pass_residue_end`).
- [HoareLoadedModExpWriters](HoareLoadedModExpWriters.lean): the outer modular-exponentiation assertions as a
  finite family of kets and writers (`familyKet`, `writerFamily`, `familyValues`, `Layout.family`).
- [HoareLoadedModExpContractUse](HoareLoadedModExpContractUse.lean): a finite input family encoded into the
  amplitude binder (`amplitudeContext`, `sourceIndex`).
- [HoareLoadedPass](HoareLoadedPass.lean): the workspace and record strides of a multiplication pass (`zoneSpan`,
  `recordSpan`).
- [HoareSourceLayoutValue](HoareSourceLayoutValue.lean): the register width of the workspace (`registerWidth`).
