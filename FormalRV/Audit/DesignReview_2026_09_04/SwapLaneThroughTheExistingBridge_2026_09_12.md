# `mulInPlaceConst` / `mulFromLowConst` from `mulAccConst` and the coherent `accYSwapG` row, read through the rail's existing bridge (2026-09-12)

**The rail already reads a coherent (`∀α`) callee row at a basis input**:
`QParamSpec/Hoare/CoherentCells.lean` (`cellStep_of_coherent_blockAt`, via the Kraus support rule
`triple_of_basis_support`) and `Audit/HoareSwapCells.lean` (`source_cells`, either paper's
coherent swap row at a basis input). And the parsed COHERENT CainXu `accYSwapG` row was already
proved from the parsed coherent `cxCascade` row (`Audit/HoareSwapContracts.cainxu_block`,
through `HoareSwapChain`). What was missing was the consumer: `mulInPlaceConst` /
`mulFromLowConst` are now PROVED from `mulAccConst` (`mulAccConstLow`) + the CainXu instance of
`source_cells` (`Semantic/SwapRow.cainxu_cells`, restated on the maintained `swapCom` at strides
one as `swap_cellStep`, the addend band riding through the swap) + `mulAccConst` at the negated
inverse (`Semantic/MulInPlaceRow`). Every parsed-call theorem cites the `Block` theorem of every
row its gadget body calls, and none cites the legacy inlined driver (`mulInPlaceConst_correct`,
`mulFromLowConst_correct`, `swapCom_basis`) — `tmp/swap-consumption.json`.

`Audit.Hoare` passes **4633 jobs**, exit 0, with **1208 frozen inputs** and exact import
closure matching. The modules added here pass 3 clean-proof checks and 3
dependency gates. Evidence: `tmp/swap-rows-validation.json`, `tmp/swap-rows-inputs.json`,
`tmp/swap-rows-aggregate.log`. **No source changed at this checkpoint**: the canonical CainXu
`.prog` is byte-identical to the previous checkpoint (SHA-256 `cefc9cc8d5b2460da8c1dfe23318ca8fb52a63b20934c405b718d07d1220d61f`); every CainXu reader
was nevertheless refreshed (`tmp/swap-refresh-build2.log`, see "What was tried and reverted").
No `.qppm`, `.sysprog`, compiler, grammar or circuit-body change was made.

## The bridge, exactly (pre-existing; a duplicate written this session was deleted)

- A coherent `BlockAt` is a `Triple` on `satisfiesKetStab`: the marginal of the state on the
  named wires EQUALS the marginal of the pure Σ-state. A basis `CellStep` quantifies over every
  matrix supported on the cells. `CoherentCells.cellStep_of_coherent_blockAt` meets the two at
  the basis inputs the Σ-ket names under an indicator amplitude and extends to every matrix
  through the Kraus support rule; `HoareSwapCells.source_cells` does the amplitude
  instantiation and the packed-index bookkeeping for the shared swap shape.
- This session first wrote its own `cellStep_of_coherent_blockAt` (pair-channel + locality
  route) without finding the existing one; the duplicate clashed on the name at build time and
  was deleted. Lesson: read `QParamSpec/Hoare/README.md` and grep the WHOLE `Audit/` tree
  before adding a rail rule or restating a row.
- It does NOT make a basis row usable under a coherent consumer (the reverse direction, needed
  for `cosetPrepFromZero`, remains open); a gate-only reverse bridge
  (`QParamSpec/Hoare/BasisToCoherent.coherent_blockAt_of_gate`) compiles but is not registered
  or consumed.

## What was tried and reverted

- `accYSwapG` was first restated at basis inputs (`∀ x < 2^bits . ∀ y < 2^bits .`) and proved from
  three cascade readings (`tmp/CainXu2026.draft3.prog`, the earlier `SwapRow`). The refresh
  then failed in `Audit/HoareSwapContracts.lean`: that module ALREADY proves the coherent CainXu
  row (`cainxu_block`) and the coherent Gidney row (`gidney_block`) from the coherent cascade rows
  through `HoareSwapChain`, and pins the row's coherent text by `rfl`. The restatement was
  therefore unnecessary (the coherent row is provable) and would have weakened the statement;
  it was reverted byte-exactly (the SHA-256 above equals the shared-lane checkpoint's), and the
  basis reading now goes through the bridge from `cainxu_block`. Lesson recorded: grep the WHOLE
  `Audit/` tree for a row's consumers, not the paper's directory.

## Proof path

- `Semantic/SwapRow.lean`: `cainxu_cells` (= `HoareSwapCells.source_cells` at `cainxuSwapRow`,
  `cxDefs`, `cainxu_block`), the parameter map at strides one (`swapV`), `command_swapV` (the
  parsed swap command IS `swapCom`), the two-band geometry from the layout, and `swap_cellStep`
  on the maintained command and cells.
- `Semantic/MulInPlaceRow.lean`: `mulInPlaceConst` = `mac_block` at `(x, 0)` ; `swap_cellStep` at
  `(x, cst·x mod 2^bits)` framed by the addend band (`cellStep_frame`, the swap as one gate) ;
  `mac_block` at the negated inverse `(2^bits − cstInv) mod 2^bits`; the accumulator returns to
  zero by `mip_arith` (in `ZMod (2^bits)`). `mulFromLowConst` is the same with `macLow_block`
  first and `x < 2^low ≤ 2^bits`.
- Consumption (`tmp/swap-consumption.json`): `swap_cellStep` cites `cainxu_block`,
  `HoareCascadeContract.block`, `source_cells` and `cellStep_of_coherent_blockAt`; `mip_parsedCall` / `mfl_parsedCall` cite the
  `mulAccConst` (`mulAccConstLow`) `Block`s, `cainxu_block` and the cascade `Block`; none cites
  `mulInPlaceConst_correct`, `mulFromLowConst_correct` or `swapCom_basis`.

## Boundary, stated exactly

- The swap row is READ at strides one (the only instantiation the source calls); the coherent
  row itself is proved at every stride by `cainxu_block`.
- `cosetPrepFromZero` still inlines the in-place multiplication as a gate
  (`mipCom_eq_gateCom`): a BASIS callee under a COHERENT consumer needs the reverse bridge
  (linearity of a pair channel over a Σ-ket), which the rail does not have.
- CainXu2026 missing rows: `cxMultiplication`, `cxIQFTRead`, `cxMultiplyAdd`, `cxLaAt`,
  `unaryQROMSegCoh`, `cxUnlookup`, `cxPhaseFixup`. Gidney2025 missing rows remain 4; GE2021 0.
  Complete recursive coverage/use for all three papers and the Gidney outcome remain open.
