# GE2021's loaded arithmetic rows and the CainXu QROM twin (2026-09-13)

**What is new.** Four rows gain implementation theorems, all as `Block`s of their parsed
`.prog` blocks:

- `gMultiplyAddRwLoaded` (`GidneyEkera2021/HoareLoadedPassRow`, `parsed_block`): the
  full-register coherent family (`Σ z e x y`, 13 tensor factors, measured record band) of one
  windowed pass. The channel is the maintained `HoareLoadedPass.parsed_pass_channel`; the per-term
  action is `HoareLoadedLoop.loaded_fold_values` (`fold_action`), the target word gaining
  `gePassSum`; the `ensures` family is reached after forgetting the fresh record band
  (`forgetRest_normalized_mix`); every wire is named, so `PreparedAt.block_of_full_input` lifts
  the prepared row to the `Block`. The row's own `requires` is decoded (`layout_of_requires`,
  `tables_of_requires`).
- `gMultiplicationRwLoaded` (`HoareLoadedMulRow`): both passes of one multiplication step
  (`HoareLoadedComposition.parsed_multiplication_channel`); the two-pass fold is two uses of
  `fold_action` with the overwritten word carried (`normalValue_set_w/p`); the `ensures`
  values are the source's `geMulP`/`geMulW` (`multiplication_value`).
- `gModExpIdealLoaded` (`HoareLoadedModExpBlock`): the existing `PreparedAt` was guarded by the
  TOP program's `requires`; the row now has a `Block` guarded by its OWN parsed `requires`
  (own-requires decoder incl. the window-count law, `input_names_all`, `block_of_full_input`).
- CainXu2026 `unaryQROMSegCoh` (`CainXu2026/HoareSegCohRow`): the twin of the GE2021 QROM row on
  `cxDefs`/`cxGadgets` (`HoareLookupLowering.parsed_lookup`); every environment-independent
  lemma is reused from the GE2021 module.

`Audit.Hoare` passes **4658 jobs**, exit 0, with **1232 frozen inputs** and exact import
closure matching. The four modules pass 18 clean-proof checks and 4 dependency gates.
No source changed (GE2021 canonical `7dbc436a4f92bbc7ed02f36da0d3ea078a9cd1309fe52511f4cc8733f06d9a8b`, shared file `ff15e0f3c7088ea6c05504c57c29fbc597a882d71f8070544789f4dc6964171b`).

## Boundary, stated exactly

- These rows are proved from the maintained CHANNEL theorems of their callees, not from the
  callees' rows: a measuring callee's `Block` (a forget-marginal statement) cannot be
  instantiated on a caller state that is entangled across the callee's named and unnamed wires,
  and the record mixture a measuring pass leaves is not a `PreparedState` of the next pass.
  `gMultiplyAddRwLoaded` is therefore implemented but not consumed by `gMultiplicationRwLoaded`.
- Unproved rows: Gidney2025's measuring spine (11 rows); CainXu2026 `cxIQFTRead`, `cxUnlookup`,
  `cxPhaseFixup`, `cxLaAt`, `cxMultiplyAdd`, `cxMultiplication`.
- Missing source rows: CainXu 0 / Gidney2025 0 / GE2021 0.
