# GE2021's `cosetPrepFromZero` row from all three callee rows (2026-09-12)

**What is new.** `HoareCosetFromRows` (previous coset checkpoint) read the two arithmetic callees
from their rows but took the Hadamard layer from the lowered command's semantics.
`GidneyEkera2021/HoareCosetHadFromRows` (`cosetPrepFromZero_call_had`) now consumes the
`hadamards` ROW as well:

- `clr z` is the number whose bits are the coset background of `z` (the three owned bands
  cleared); `giqftBg_clr` shows the `hadamards` row's own background at `clr z` IS the coset
  background below `dim`.
- `hadAmp` sums the coset amplitude over each cleared word (`CoherentReindex.collectAmplitude`);
  `reindex` (= `sum_collectAmplitude`) turns any sum over the coset indices into a sum over the
  cleared words and back. With it, `coset_pre_vec_eq` identifies the coset `assumes` vector with
  the `hadamards` `assumes` vector at the table `hadAmp`, and `had_post_vec_eq` brings the row's
  `ensures` vector back to the coset indices.
- `had_layer` applies the `hadamards` `Block` (all wires named, so the density equalities are
  exact) and `tail_layer` applies the arithmetic gate, read from the `mulFromLowConst` and
  `addConstInto` rows (`coset_gate_rows`), to the resulting family; the row, its `Block` and the
  parsed call follow.

`Audit.Hoare` passes **4653 jobs**, exit 0, with **1227 frozen inputs** and exact import
closure matching. The module added here passes 1 clean-proof check and 1 dependency
gate. Evidence: `tmp/gehad-rows-validation.json`, `tmp/gehad-rows-inputs.json`,
`tmp/gehad-rows-aggregate.log`. **No source changed** since the spec-coverage checkpoint (GE2021
canonical `7dbc436a4f92bbc7ed02f36da0d3ea078a9cd1309fe52511f4cc8733f06d9a8b`, shared file `db4d2d6db3ec1a22e791db2447a930c8c038364c06df728125d0f0a71e21485b`).

## Consumption (`tmp/gehad-consumption.json`)

The parsed-call theorem cites the `hadamards` row and its `Block`, the `mulFromLowConst` and
`addConstInto` rows and Blocks, and the re-indexing lemma; it cites none of
`coset_gate_on_clean_background`, `coset_matrix_on_clean_background`,
`cosetPrepFromZero_coherent_correct`, `cosetPrepFromZero_block`, `cosetPrepFromZero_block_rows`,
`mulFromLowConst_correct`. (The `hadamards` row's own proof uses the Hadamard band matrix, as
any implementation of that leaf must.)

## Boundary, stated exactly

- Unproved rows: GE2021 `gLaRwAtLoaded`, `gMultiplyAddRwLoaded`, `gMultiplicationRwLoaded`,
  `unaryQROMSegCoh`; Gidney2025's measuring spine and the four new `gUnloop3*` rows; CainXu2026's
  seven newly specced QROM-lane rows.
- Missing source rows: CainXu 0 / Gidney2025 0 / GE2021 0.
