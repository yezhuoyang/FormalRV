# The Gidney2025 reverse third loop is proved above its step: `gUnloop3HalfA/B`, `gUnloop3Round`, `gUnloop3Rounds`, `gUnloop3` (2026-09-14)

Five rows, eight modules, all on the cells rail, every callee row consumed as its parsed `Block`:

| row | lowering (fuel) | cells module | what it consumes |
|---|---|---|---|
| `gUnloop3HalfA`, `gUnloop3HalfB` | `HoareUnloop3HalfLowering.call_lower` (`G + 38`) | `HoareUnloop3HalfCells` (`parsed_contract_A/_B`) | the step's parsed ROW (`HoareUnloop3StepCells.block`) once per trip, at a trip context whose five call-dependent formals are bound; the step's 17-conjunct `requires` rebuilt from the half's own `∀ k2 < W3b` block (`block_req`, the two slot conjuncts read at ℤ); the not-yet-consumed record bands ride through a trip by `ComAvoids` of the whole step command (`command_avoids`), which needs the trip's fixup slot above the half's band (`half_geometry`) |
| `gUnloop3Round` | `HoareUnloop3RoundLowering.call_lower` (`G + 42`) | `HoareUnloop3RoundCells` | both halves' rows (`half_cells_of_req`, their trip facts read by `geometry_of_pieces`); the vent `ventCorrectAt` as a **basis-measurement frame** (`satCells_meas_frame`: a computational-basis projector on ANY wire commutes with the projector onto any cell list, so the vent's record address — the paper's provenance expression, ℕ monus — need not be located); the swap `accYSwapG` by `ComAvoids` of its three cascades (the residue rail lies below the helper) |
| `gUnloop3Rounds` | `HoareUnloop3RoundsLowering.call_lower` (`G + 44`) | `HoareUnloop3RoundsCells` | the round's row per trip (`round_cells`), later rounds' bands riding by `round_avoids` |
| `gUnloop3` | `HoareUnloop3TopLowering.call_lower` (`G + 46`) | `HoareUnloop3TopCells` | the unit's own `requires` discharges every round's geometry (`step_req_of_top`: the chain's arithmetic); the rounds' row with the dlog word riding by a **control-preserving frame of the cascade row** (`cascade_control_frame`: the copy row read at the control word never changes a control) and by avoidance elsewhere (`dlog_frame_step/half/round/rounds`); then the Z-readout ROW (`mz_support`, at every accumulator value by basis support), the X-readout ROW (`mx_support`), the copy ROW at the dlog word, GE2021's power-product cells, the diagonal closing vent, the release cells, the uncopy ROW |

The vent and the swap of a round touch only wires the round's row leaves unnamed (the helper's
accumulator rail, the residue rail), so their rows carry nothing the round's claim needs; their
LOWERINGS are consumed (`HoareVent.call_lower`, `HoareSwapContracts.gidney_lower`) and their action
is framed. This is stated, not hidden.

## The source repairs (all in `Gidney2025.prog`, all reversible byte-for-byte)

1. **The fixup slot was off by one trip width** (`scratchpad/fix_gidney_slot.py`, before-copy
   `tmp/Gidney2025.prog.before_slot_fix`). `gUnloop3Step` reads `c[cb + rOff]` with ITS OWN `cb`,
   and the halves pass `cb + k2*S` as that `cb` — but passed `rOff := slot - cb` with the CALLER's
   `cb`, so every trip but the first read `k2*S` slots too high, and the substituted `requires`
   demanded `recBase + (W3a-2)*W3b + (W3b-1)*S < recTop`, which `gUnloop3`'s
   `recBase + (W3a-2)*W3b + 2 ≤ recTop` can never give. Now `rOff := slot - (cb + k2*S)`: HalfA reads
   the spare slot `recBase + (W3a-2)*W3b`, HalfB the forward trip's `recBase + (j-2)*W3b + k`
   (exactly `gLoop3`'s `rslot`). Bodies of HalfA/HalfB and the substituted blocks of HalfA, HalfB,
   Round (2), Rounds (2) follow.
2. **The step's window conjuncts were spelt in the wrong register order**
   (`scratchpad/fix_gidney_layout.py`, before-copy `tmp/Gidney2025.prog.before_layout_fix`).
   `resBase + 3*(k+1)*w3 ≤ dlogBase ∧ dlogBase + 3*(j+1)*w3 ≤ helpBase` puts the residue register
   below the dlog register; the layout is dlog < res < help (`gUnloop3`: `dlogBase + 3*(D+2) ≤
   resBase`, the forward `gLoop3Step` has it right), so no caller could ever discharge them. Now
   `dlogBase + 3*(j+1)*w3 ≤ resBase ∧ resBase + 3*(k+1)*w3 ≤ helpBase` (and the six substituted
   blocks); the step's proof was re-plumbed (`Layout.dlog_res/res_help`, the copy bullets).
3. **What the loop rows' own bodies need, and what their caller has.** `gUnloop3Round`/`Rounds`
   gained `resBase + 3*(ell+2) ≤ helpBase` (the swap moves the residue rail: it must lie below the
   helper) and `cb + 2*W3b*S ≤ recBase` per round (every trip's slot above the round's band); `Rounds`
   also `2 ≤ W3a` (its band width is `(W3a-2)*…`). `gUnloop3` gained `W3a*w3 ≤ D`,
   `resBase + 3*(W3b*w3) ≤ helpBase`, `ppBase + 2^(2*w3) ≤ top ∧ top ≤ cb` and
   `top + (W3a-3)*OW + 2*ell + 2 + W4*D4 ≤ cb` (the forward record bands the vents read lie above
   `top`) — all of them `gPrimes`/`gOnePrime` conjuncts already, so the chain above can discharge them.

Refresh: `scripts/build/build_hoare.py --source-directory FormalRV/Audit/Gidney2025` twice
(`tmp/slotfix-build.log`, `tmp/layoutfix-build.log`).

**What is NOT claimed.** The rounds' effect on the residue rail (it is swapped with the accumulator
each round and X-read at the end, so `gUnloop3` names `|0⟩` there afterwards); the vent's phase
(diagonal, absorbed); the loaded tables (`Tanf`/`Tbar` through `aenv`); no outcomes column.

**Validation.** `lake --no-cache build FormalRV.Audit.Hoare` **4674 jobs, verified**, 1248 frozen inputs, 65 clean checks and 38 dependency gates all found accepting in the build log (`tmp/u3loops-validation.json`, log `tmp/u3loops-aggregate.log`); the slot repair reverses in 14 edits and the layout repair in 11 edits, byte-exactly. Fresh implementation census afterwards (`tmp/impl-census-report-u3loops.json`): Gidney2025 49 spec rows, 45 with an implementation theorem, 4 without.

## What this leaves

Gidney2025 rows still without an implementation theorem: `gLoop4Step`, `gLoop4` (the forward fourth
loop: a value-tracking step of the same shape as this one), `gQftMeasure` (a superposition readout,
outcomes lane) and `gApproxModexp` (the top unit: `scatterBand ⨾ gPrimes ⨾ tailAfterPrimes` on the
coherent lane).
