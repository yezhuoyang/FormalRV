# GE2021's in-place multiplication rows `mulInPlaceConst`, `mulFromLowConst` re-derived from the `mulAccConst`, `accYSwapG` and `mulAccConst` ROWS (2026-09-12)

**What is new.** GE2021's two in-place multiplication rows are BASIS rows (`∀ x < 2^bits`,
`∀ x < 2^low`); their bodies are `mulAccConst ; accYSwapG ; mulAccConst` at the negated inverse
(`mulAccConstLow` first for the low-width variant). They were implemented by the lowering-based
`mulInPlaceConst_correct` / `mulFromLowConst_correct`, which rewrite with the arithmetic layer's
`Gate.applyNat` equations and never read the callee rows. They are now proved
(`SharedMulInPlace.mip_parsedCall`, `mfl_parsedCall`) FROM THE CALLEE ROWS:

- each coherent callee row (`mulAccConst`, `mulAccConstLow`, `accYSwapG`) is read at a Dirac
  amplitude on the basis state where the other bands ride (`mac_cells`, `macLow_cells`,
  `sw_cells` → `mac_row_action_gen`, `sw_row_action`: the cell step's off-window clause carries
  the riding wires), the three actions compose (`mip_action`), the accumulator returns to zero by
  the rail arithmetic `MulInPlaceRow.mip_arith`, and the basis row is landed by
  `blockAt_of_basis_meets` on the composed action.
- The `|x⟩_reg ⊗ |0⟩_acc ⊗ |0⟩_add` writer is met through `basisOf_ketConst_of_agrees` (twice).

`Audit.Hoare` passes **4643 jobs**, exit 0, with **1218 frozen inputs** and exact import
closure matching. The module added here passes 2 clean-proof checks and 2 dependency
gates. Evidence: `tmp/gemip-rows-validation.json`, `tmp/gemip-rows-inputs.json`,
`tmp/gemip-rows-aggregate.log`. **No source changed**: every frozen `.prog` hash equals the
previous checkpoint's (GE2021 canonical `7dbc436a4f92bbc7ed02f36da0d3ea078a9cd1309fe52511f4cc8733f06d9a8b`, shared file `db4d2d6db3ec1a22e791db2447a930c8c038364c06df728125d0f0a71e21485b`). No `.qppm`,
`.sysprog`, compiler, grammar or circuit-body change was made.

## Consumption (`tmp/gemip-consumption.json`)

Both parsed-call theorems cite the `Block` of every row their gadget body calls (`mac_block` /
`macLow_block`, `sw_block`) and `cellStep_of_coherent_blockAt`, and cite neither the lowering-based
`mulInPlaceConst_correct` / `mulFromLowConst_correct`, nor the sibling paper's
`MulInPlaceRow.mip_block` / `mfl_block`, nor the legacy basis driver `swapCom_basis`.

## Boundary, stated exactly

- The lowering-based `mulInPlaceConst_correct` / `mulFromLowConst_correct` still exist;
  `cosetPrepFromZero` (the only caller of `mulFromLowConst`; nothing in GE2021 calls
  `mulInPlaceConst`) still consumes `mulFromLowConst_correct`. Re-deriving `cosetPrepFromZero`
  from the rows is a later step (a BASIS callee under a COHERENT consumer: read the basis row by
  `cellStep_of_blockAt`, extract its action, land the consumer by the reverse bridge; its
  `hadamards` call is not a permutation). `gRunwayAdd`'s own implementation is still the
  lowering-based `gRunwayAdd_correct` (next step: from the `relocAdder` row).
- GE2021 rows still without an implementation theorem: `gLaRwAtLoaded`, `gMultiplyAddRwLoaded`,
  `gMultiplicationRwLoaded`, `unaryQROMSegCoh`.
- CainXu2026 missing source rows remain 7; Gidney2025 4; GE2021 0. Complete recursive
  coverage/use for all three papers and the Gidney outcome remain open.
