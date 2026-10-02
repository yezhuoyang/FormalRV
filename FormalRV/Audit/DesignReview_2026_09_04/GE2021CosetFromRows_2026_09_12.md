# GE2021's `cosetPrepFromZero` row with its arithmetic callees read from their rows (2026-09-12)

**What is new.** GE2021's coherent row `cosetPrepFromZero` (`∀α`, a Σ over the whole register)
was implemented by `HoareCoherentPrepRows.cosetPrepFromZero_block`, which conjugates by the
matrix `cosetMatrix` and evaluates that matrix on a clean basis background through the
arithmetic layer's `coset_gate_on_clean_background` (in turn the lowering-level actions
`mipAct_eq_applyNat`, `acGateAll_spec`). None of the three callee rows was read.
`GidneyEkera2021/HoareCosetFromRows` re-derives the row (`cosetPrepFromZero_call_rows`) with the
two arithmetic callees read FROM THEIR ROWS:

- `mfl_row_action`: GE2021's `mulFromLowConst` row is a BASIS row; it is instantiated at the
  binder value, turned into a cell step by `cellStep_of_blockAt`, and read on an arbitrary
  basis state where the other bands ride (`applyNat_eq_of_cellStep'`), giving the classical
  action of `mipGate` at width `cm`.
- `ac_row_action`: GE2021's `addConstInto` row is a coherent single-Σ row; it is read at a
  Dirac amplitude (`sumX_dirac`, `cellStep_of_coherent_blockAt`) on the riding state, giving
  the classical action of `acGateAll`.
- `coset_gate_rows` composes the two actions exactly as the parsed body composes the two calls
  (`cosetGate = mipGate ; acGateAll`), and `coset_matrix_rows`/`coset_post_eq_mat_pre_rows`
  replay the existing matrix argument on top of it; the row, its `Block` and the parsed call
  follow as before (`specTriple_of_conjugation`, `PreparedAt.block_of_full_input`).

`Audit.Hoare` passes **4652 jobs**, exit 0, with **1227 frozen inputs** and exact import
closure matching. The module added here passes 1 clean-proof check and 1 dependency
gate. Evidence: `tmp/gecoset-rows-validation.json`, `tmp/gecoset-rows-inputs.json`,
`tmp/gecoset-rows-aggregate.log`. **No source changed**: every frozen `.prog` hash equals the
previous checkpoint's (GE2021 canonical `7dbc436a4f92bbc7ed02f36da0d3ea078a9cd1309fe52511f4cc8733f06d9a8b`, shared file `db4d2d6db3ec1a22e791db2447a930c8c038364c06df728125d0f0a71e21485b`).

## Consumption (`tmp/gecoset-consumption.json`)

The parsed-call theorem cites the `Block` of both arithmetic callee rows (`mfl_block`,
`ac_block`) and the two bridges (`cellStep_of_blockAt`, `cellStep_of_coherent_blockAt`), and
cites neither the lowering-based `coset_gate_on_clean_background` /
`coset_matrix_on_clean_background` / `mulFromLowConst_correct`, nor the previous row proofs
`cosetPrepFromZero_coherent_correct` / `cosetPrepFromZero_block`, nor the arithmetic layer's
`mipAct_eq_applyNat` / `acGateAll_spec`.

## Boundary, stated exactly

- The `hadamards` callee row is NOT consumed: the Hadamard layer is still the semantics of the
  lowered command (`c_eval_hBandCom`, `bandMat_on_band_zero`). `H` is not a permutation, so the
  cell-step rail does not apply; applying the `hadamards` row's Σ-family to the coset's Σ-family
  needs an amplitude re-indexing (`CoherentReindex.superOf_collectAmplitude` is the tool) that is
  left open.
- GE2021 rows still without an implementation theorem: `gLaRwAtLoaded`, `gMultiplyAddRwLoaded`,
  `gMultiplicationRwLoaded`, `unaryQROMSegCoh`.
- Gidney2025 rows still without an implementation theorem: `gApproxModexp`, `gQftMeasure`,
  `tailAfterPrimes`, `gLoop4`, `gUnloop3`, `gLoop4Step`, `gUnloop3Step`.
- CainXu2026 missing source rows remain 7; Gidney2025 4; GE2021 0. Complete recursive
  coverage/use for all three papers and the Gidney outcome remain open.
