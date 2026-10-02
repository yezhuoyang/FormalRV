# GE2021's constant-add lane: `cPrepMasked`, `ctrlAddConst`, `addConstInto`, `mulAccConst`, `mulAccConstLow` proved as GE2021's OWN rows, each caller from its callee ROWS (2026-09-12)

**What is new.** The last five of GE2021's ten shared-file arithmetic rows are proved as GE2021's
own parsed coherent rows at `geDefs`, bound to the parsed `geGadgets` calls, every caller from
its callees' ROWS:

- `cPrepMasked` (`SharedCtrlAdd.pm_parsedCall`): the coherent `Σ f < 2 . Σ y < 2^n` row from the
  controlled-X fold's action (`applyNat_prep_at/off`), reverse bridge over `pairsBelow 2 (2^n)`.
- `ctrlAddConst` (`cac_parsedCall`) = `cPrepMasked ; relocAdder ; cPrepMasked`: each callee row is
  read at a Dirac amplitude on a state where the OTHER bands ride (`pm_row_action`,
  `adder_row_action`: the cell step's off-window clause carries the riding wires), the three
  actions compose (`cac_action`), and the reverse bridge lands the row. The `|0⟩` addend band of
  the row is met through `basisOf_ketConst_of_agrees`.
- `addConstInto` (`ac_parsedCall`) = `cPrepConst ; relocAdder ; cPrepConst`, the same with the
  single-Σ `cPrepConst` row read at a Dirac amplitude (`pc_row_action`).
- `mulAccConst`, `mulAccConstLow` (`SharedMulAcc.mac_parsedCall`, `macLow_parsedCall`): the loop's
  trip `i` is the `ctrlAddConst` ROW read on the state where the multiplicand band rides
  (`cac_row_action`), the loop is the fold of those readings (`mac_loop_row`, by
  `applyNat_ascGate_succ`), and the accumulator invariant `(y + cst·(x mod 2^T)) mod 2^bits` is
  the rail arithmetic `MulAccConstRow.trip_value`.

With this checkpoint **all 17 GE2021 shared-file units have an implementation theorem of their
own** (`cPrepConst`, `cxCascade`, `accYSwapG`, `cuccaroMAJ`, `cuccaroUMA`, `relocMajChain`,
`relocUmaChainRev`, `relocAdder`, `cPrepMasked`, `ctrlAddConst`, `addConstInto`, `mulAccConst`,
`mulAccConstLow` here and in the two previous checkpoints; `mulInPlaceConst`, `mulFromLowConst`,
`cosetPrepFromZero`, `gRunwayAdd` by the earlier lowering-based proofs), and every one of the 13
proved here consumes its callee rows.

`Audit.Hoare` passes **4642 jobs**, exit 0, with **1217 frozen inputs** and exact import
closure matching. The modules added here pass 5 clean-proof checks and 5 dependency
gates. Evidence: `tmp/gecac-rows-validation.json`, `tmp/gecac-rows-inputs.json`,
`tmp/gecac-rows-aggregate.log`. **No source changed**: every frozen `.prog` hash equals the
previous checkpoint's (GE2021 canonical `7dbc436a4f92bbc7ed02f36da0d3ea078a9cd1309fe52511f4cc8733f06d9a8b`, shared file `db4d2d6db3ec1a22e791db2447a930c8c038364c06df728125d0f0a71e21485b`). No `.qppm`,
`.sysprog`, compiler, grammar or circuit-body change was made.

## Consumption (`tmp/gecac-consumption.json`)

Each parsed-call theorem's proof term cites the `Block` of every row its gadget body calls and
`cellStep_of_coherent_blockAt`, and cites none of the sibling paper's proofs of its basis copies
(`CainXu2026.PrepMaskedRow.prep_block`, `CtrlAddConstRow.cac_block`, `MulAccConstRow.mac_block`,
`macLow_block`, `RelocAdderFromHalves.adder_block`). The CainXu modules are imported only for
their paper-neutral term definitions (`preW`, `cacRequires`, `preM`, …), gate lemmas
(`prepGt`, `prepGate_gIn`, `cacCells`) and word arithmetic (`trip_value`).

## Boundary, stated exactly

- The GE2021 rows `mulInPlaceConst` and `mulFromLowConst` are still implemented by the earlier
  lowering-based `mulInPlaceConst_correct` / `mulFromLowConst_correct`, which do not consume the
  `mulAccConst` / `accYSwapG` rows; re-deriving them from the rows (as CainXu's copies are) is the
  next step in this lane. `cosetPrepFromZero` and `gRunwayAdd` (their callers) likewise.
- GE2021 rows still without an implementation theorem: `gLaRwAtLoaded`, `gMultiplyAddRwLoaded`,
  `gMultiplicationRwLoaded`, `unaryQROMSegCoh`.
- CainXu2026 missing source rows remain 7; Gidney2025 4; GE2021 0. Complete recursive
  coverage/use for all three papers and the Gidney outcome remain open.
