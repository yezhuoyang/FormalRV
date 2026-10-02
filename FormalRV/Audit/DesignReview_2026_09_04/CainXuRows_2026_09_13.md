# CainXu2026's last six rows, proved as their own parsed rows (2026-09-13)

**What is new.** The six CainXu2026 rows that had no implementation theorem now have one, each a
`specTriple`/`Block` of its OWN parsed `.prog` block on `cxDefs`/`cxGadgets`, guarded by its OWN
parsed `requires`, and bound to the parsed call at its actual arguments:

- `cxIQFTRead` (`CainXu2026/HoareIQFTReadRow`, `parsed_row`): the CainXu ideal-IQFT-read row. The
  parsed call on `cxGadgets` IS the GE2021 `gIdealIQFTRead` call (`elab_is_ge`, by `rfl`); the
  vector action is transported from the GE2021 action with the CainXu `ladderLen` (different
  parameter names, so the definition-table transport `DefAgreeOn` does not apply) read through the
  CainXu evaluator (`cx_eval_LAD`); `specTriple_of_conjugation` gives the row.
- `cxUnlookup` and `cxPhaseFixup` (`HoareUnlookupRows`, `parsed_unlookup_row`,
  `parsed_phase_row`): the deferred-unlookup row from the deferred lowering and the GE2021
  chain-unlookup channel on the CainXu tables (`geom_of_core` decodes the fourteen shared
  `requires` conjuncts), and the power-product phase fixup as a three-stage `MxStep`
  (`ph_mxStep`: `MxLC_phLoop`, `Frames_ppAct`, `Frames_actFold`; `ppUpto_mod` reads the
  low/high address words), closed by `specTriple_of_mxStep`.
- `cxMultiplyAdd` (`HoareLoadedPassRow`, `parsed_block`): the full-register coherent pass family
  with the extra clean QCLA workspace band `|0⟩_q[anzBase, anzBase + regWidth)` (14 factors), the
  control `ctrlIdx`, and the `lg` window bounds; the channel is the CainXu
  `HoareLoadedPass.parsed_pass_channel`; the define values (`regWidth`, `zoneStride`,
  `measLookupAdd`, `pieceCount`) are read through the CainXu resource evaluators.
- `cxMultiplication` (`HoareLoadedMulRow`, `parsed_block`): both passes
  (`HoareLoadedComposition.parsed_multiplication_channel`); the `ensures` values `geMulP`/`geMulW`
  are transported from the GE2021 `multiplication_value` over the shared `mulDefinitions`.
- `cxLaAt` (`HoareLoadedCellSource`, `parsed_source_correct`): one loaded lookup-add cell with
  correlated spectators and complex amplitudes; the channel is the CainXu
  `HoareLoadedPass.parsed_cell_channel`; `zoneBase(az, we, wm, k)` is pinned in the CainXu
  parameter names (`cx_zoneBase_lookup`) and evaluated through `HoareIQFTAdmission.stride_value`.

The last three are generated twins of the GE2021 modules (`HoareLoadedPassRow`,
`HoareLoadedMulRow`, `HoareLoadedCellSource`) by asserted textual transformation (the generators
are session tooling, not repository files); every environment-independent lemma is reused from
the GE2021 module, and every environment-dependent value is re-proved on `cxDefs`.

`Audit.Hoare` passes **4663 jobs**, exit 0, with **1237 frozen inputs** and exact import closure
matching. The five modules pass 77 clean-proof checks and 6 dependency gates. No source changed
(CainXu canonical `7bcb03b613f42c68a3ca335c4212b113916023ec56158c28b4b09256e417e850`, GE2021
canonical `7dbc436a4f92bbc7ed02f36da0d3ea078a9cd1309fe52511f4cc8733f06d9a8b`).

## Boundary, stated exactly

- With this, every reachable CainXu2026 unit with a `spec` block carries an implementation theorem
  (51 of 51 by the fresh census; see `tmp/impl-census-report-cxrows.json`). As for the GE2021
  loaded rows, the three loaded rows are proved from the maintained CHANNEL theorems of their
  callees, not from the callees' rows (a measuring callee's `Block` is a forget-marginal statement
  that cannot be instantiated on a caller state entangled across its named and unnamed wires).
- Unproved rows: Gidney2025's measuring spine (11 rows: `gApproxModexp`, `gQftMeasure`,
  `tailAfterPrimes`, `gLoop4`, `gLoop4Step`, `gUnloop3`, `gUnloop3Step`, `gUnloop3Rounds`,
  `gUnloop3Round`, `gUnloop3HalfA`, `gUnloop3HalfB`). Seven of them (`gUnloop3Step`, the four
  `gUnloop3*` wrappers, `gUnloop3`, `tailAfterPrimes`) do not pin their record band `|0⟩` in
  `assumes`; since `measure q ↦ c[r]` XORs the record wire, their `Block`s are FALSE as specced
  and need the same source repair as `unaryQROMSegCoh` before any proof.
- Missing source rows: CainXu 0 / Gidney2025 0 / GE2021 0. The `.qppm` artifacts are another
  owner's and remain stale.
