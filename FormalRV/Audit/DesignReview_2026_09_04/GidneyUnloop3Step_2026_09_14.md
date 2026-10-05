# The Gidney2025 `gUnloop3Step` row is proved, and the helper register is pinned (2026-09-14)

`gUnloop3Step` is the leaf of Gidney2025's measuring spine: one reverse trip of the third loop,
23 statements (two window copies, a lookup, a shifted subtract, an X readout, the inlined add-back
block, four flag statements, a conditional comparison block of three calls, two power products, two
vent loops of masked phase flips, two releases, two uncopies). It now has a proved `Block` bound to
its parsed call: `Gidney2025/HoareUnloop3StepCells.parsed_contract`, on the lowering
`Gidney2025/HoareUnloop3StepLowering.call_lower` (fuel `G + 36`).

## 1. The source repair: the helper's carry rail and flag (2026-09-14)

**What was wrong.** The six `gUnloop3*` rows named only the address word, the power-product band
and (since 2026-09-13) the record band. The step's `gidneyModAddSub` and `conditionalAddPNC`
callees are no-carry adders that need the helper's carry rail (`helpBase+2 : 3`) clean, and the
`gidneyCompare` callee's row (`gCmpReq`, a coherent family) names the carry rail and the flag
`helpBase + 3*(ell+1) + 2` clean in its assumes. With those wires unnamed, no callee row applies to
the step, and the loop rows above could not hand the next trip a clean helper either. The paper's
helper register carries only the accumulator (rail 1) between trips.

**The edit** (`scratchpad/pin_gidney_helper.py`, before-copy
`tmp/Gidney2025.prog.before_helper_pins`). In `gUnloop3Step`, `gUnloop3HalfA`, `gUnloop3HalfB`,
`gUnloop3Round`, `gUnloop3Rounds` and `gUnloop3`, `assumes` gained
`⊗ |0⟩_q[helpBase+2, helpBase+3*(ell+1)+2 : 3) ⊗ |0⟩_q[helpBase + 3*(ell+1) + 2]` and `ensures`
gained the carry-rail factor (the flag was already there; `gUnloop3` gained both). Rail 1 stays
unnamed: the row is a support row over an arbitrary accumulator. This strengthens every `ensures`
and never weakens a claim.

**Refresh.** `scripts/build/build_hoare.py --source-directory FormalRV/Audit/Gidney2025`
(`tmp/helperpins-build.log`); its `lake` run died at job 4413 with a thread-exhaustion crash
(`libc++abi: failed to create thread`) and was resumed by `lake --no-cache build FormalRV.Audit.Hoare`
(`tmp/helperpins-build2.log`, 4664 jobs, exit 0).

## 2. The lowering (`HoareUnloop3StepLowering`)

`body_shape` pins the parsed body (`ResourceProof.u3StepBody`) to 23 named statements by `rfl`;
`instantiated_lower` lowers the literal instantiation of the 13 formals at any caller environment
through the maintained callee lowerings (`HoareCascadeContract.call_lower`,
`LookupPP.lookupPP_call_lower`, `HoareModAddSubPlacement.call_lower`,
`HoareLoop1ReadoutContract.call_lower`, `ConstAdders.g_conditionalAddPNC_lowerAt`,
`HoareCompareSource.call_lower`, the tail row's `pp_call_lower`/`release_call_lower`/
`mpf_call_lower`) and the statement lowerings of `CX`/`H`/`measure`/`when`; `call_lower` adds
QParam's call-by-value rule.

## 3. The row (`HoareUnloop3StepCells`)

The row's `assumes` cells are `addrC addr ++ ppZ ++ carryZ ++ flagC ++ band` and its `ensures`
cells `addrC addr ++ ppZ ++ flagC ++ carryZ` (`input_cells`, `output_cells`, writers pinned by
`rfl`). `step_cells` is the cells triple between them on every admitted matrix: by
`triple_of_basis_support`, each basis branch carries words on the two windows (`x`, `y`) and the
helper's rails 0 and 1 (`r0`, `r1`) — read off the basis function by `exists_word` — and
`step_branch` runs the 23 statements on that branch:

| statements | row consumed | how |
|---|---|---|
| 1–2, 22–23 | the cascade ROW (`HoareCascadeContract.block`) | `copy_cells` at a Dirac amplitude; the address halves are XORed with the windows, then back (`xorNN_cancel`) |
| 3 | the lookup ROW (`HoareLookupContract.block`) | `lookup_cells`; `lookup_mem` reads its cell list as address, rail 0, product band, records |
| 4–5 | the subtract row and the readout row | `HoareAdderReadoutChain.mod_sub_sequence` |
| 6–10 | the add-back block | `HoareModAddBackPlacement.sequence` (core) + `frame` (riders), conjoined by `triple_conj`; the five parsed statements regroup to the block's command by `addback_eq` |
| 11–14 | the four flag statements | `flag_dance`: on basis states (`c_eval_meas_pure`, `c_eval_x_basis`) the flag ends at `0` whatever the two records hold |
| 15 | `when c[fixup+1]: lookup ; compare ; readout` | `cond_cells`: on the `1` branch the lookup ROW, the comparator ROW (`HoareCompareContract.block_at`, read at a Dirac amplitude through `cellStep_of_coherent_blockAt_phase`, a phase-tolerant twin of the coherent-cells bridge: its `ensures` carries the `±1` comparison phase) and the readout ROW (`mx_support`); on the `0` branch nothing |
| 16–17 | GE2021's power-product cells | `HoareTailRow.pp_core` at the two address halves |
| 18–19 | the vent loops | `phase_core`: the record-conditioned flips are diagonal |
| 20–21 | the release cells | `HoarePowerProductRelease.release_cells` |

Every step is `triple_lists` (core triple plus `ComAvoids` for the untouched cells); the eleven
record sub-bands (`band_split`) are consumed one by one. `blockAt_of_cellStep` makes the `BlockAt`;
`block` discharges the `addr < 2^(2 w3)` binder under the parsed `requires` (`layout_of_requires`
reads the 17 conjuncts); `parsed_contract` packages lowering and block.

**What is NOT claimed.** Rail 1's value after the step is not named (the row leaves it unnamed);
the records are measured and unnamed in `ensures`; no phase is tracked; the loaded tables `Tanf`,
`Tbar` are read through `aenv`.

**Gates.** 3 `#verify_clean` + 1 `#chain_gate` in the lowering module, 18 `#verify_clean` + 12
`#chain_gate` in the cells module, all accepting.

**Validation.** `lake --no-cache build FormalRV.Audit.Hoare` **4666 jobs, verified**, 1240 frozen inputs, 21 clean checks and 13 dependency gates all found accepting in the build log (`tmp/u3step-validation.json`, log `tmp/u3step-aggregate.log`); the source edit reverses byte-exactly to the before-copy (19 pinned factors). Fresh implementation census afterwards (`tmp/impl-census-report-u3step.json`): Gidney2025 49 spec rows, 40 with an implementation theorem, 9 without.

## 4. What this leaves

Gidney2025 rows still without an implementation theorem: `gUnloop3HalfA`, `gUnloop3HalfB`,
`gUnloop3Round`, `gUnloop3Rounds`, `gUnloop3` (loops and sequences over this step: `Triple.range`
over `parsed_contract`, the way the tail's windows were folded), `gLoop4Step`, `gLoop4` (the forward
fourth loop, the same recipe), `gQftMeasure` (a superposition readout, outcomes lane) and
`gApproxModexp` (the top unit).
