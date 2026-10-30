# Shared gadgets: Lookup

[Back to the shared gadgets' semantic index](../README.md)

Facts about the lookups of `GE2021.shared.prog` and of the ANF lookup `lookupPP` that read no program.

- [HoarePhaseTablePacking](HoarePhaseTablePacking.lean): the natural-number phase coefficients and packed words of
  the phase tables, connected to the power-product predicate and finite-set ANF inversion (`ppUpto_iff`,
  `ppUpto_iff_subset`).
- [HoareWindowValue](HoareWindowValue.lean): the physical-window value `sourceWindowN` and its link to the windowed
  multiplication theorem.
- [HoareTableRequires](HoareTableRequires.lean): the table clause of the top-level `requires` (`tableArgs`,
  `entryExpr`, `modularTableClause` and its forms at the widths `gS` and `LS`).
- [LookupTableCircuit](LookupTableCircuit.lean): a fold of constant writes as a list fold (`actFold_eq_foldl`),
  the form in which `lookupPP`'s table loop is lowered.
- [LookupPPRow](LookupPPRow.lean): the record footprint of the power-product compute and release folds
  (`Frames_ppFold`, `Frames_ppPrefixAct` and their parts).
- [LookupPPValue](LookupPPValue.lean): reading back the release folds (`relFold_hit`, `relFold_miss`,
  `relInnerAct_eq`) and the clearing of a fold of constant writes (`actFold_clear_hit`, `actFold_clear_miss`).
- [ChainUnlookup](ChainUnlookup.lean): window-local callee actions and the two-window cell rule of the unlookup
  (`ppOut`, `Frames_relAct`, `meets_ofRW`).
- [UnlookPhaseup](UnlookPhaseup.lean): the masked-phase position helpers (`posOf`, `tripOff`).
- [HoareUnlookPhaseupCoh](HoareUnlookPhaseupCoh.lean): the masked `CZ` grid's pair action in the measured
  lookup-word loop (`masked_phase_pair`, `phaseExponent`).
- [HoareLookupAddWriters](HoareLookupAddWriters.lean): the zero range of the lookup-add family (`rangeZero_at`).
- [HoareExponentTableValue](HoareExponentTableValue.lean): reversed exponent windows give the public modular
  labels (`packed_register_product`, `natural_inverse_eq_unit_inverse`).
- [HoareModularTableValue](HoareModularTableValue.lean): the aligned exponent-window factor, evaluated
  (`factor_value`, `tableValueN`, `table_window_sum_correct`).
- [HoareStraddledExponent](HoareStraddledExponent.lean): straddled exponent windows and their public modular
  label (`straddled_register_product`, `factorS_inverse`).

Gidney2025's `Lookup/LookupTableCircuit`, `LookupPPRow` and `LookupPPValue` bind the last three to the parse of
`Gidney2025.prog`; their namespaces are `FormalRV.Audit.Gidney2025.*`.
