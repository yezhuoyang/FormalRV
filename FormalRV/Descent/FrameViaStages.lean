/-
  FormalRV.Descent.FrameViaStages
  ───────────────────────────────
  **THE CERTIFIED SHOR PROGRAM IS A `StageParametric` INSTANCE — AND ITS ANNOTATED TWIN IS THE
  ANNOTATED LOWERING OF THE SAME `StageSpec`.**

  ## §A THE GAP THIS FILE TARGETS — the audit's words, verbatim

  > "the program that has the bound (`exactShorPPMFrameN`, built by `lowerFlatNM`) is NOT built
  > through `StageParametric`, and the program that is an instantiation (`bandedStages`) has NO
  > success bound of either sign … **No object in the repo is simultaneously a variant, annotated,
  > and certified.**"

  This file closes the *first* half — parametric ∧ annotated ∧ certified, on ONE term:

      stagesProgN (frameStages k bits N a ainv anc) (famWidth k bits N a ainv)

  * **PARAMETRIC** — `frameStages` is a `StageParametric.StageSpec`, its `StagesOK` is discharged
    (§1.2), and its `StageSpec.prog` at the family width is `FixedBridgeProof.exactShorPPMFrame`
    ON THE NOSE (`frameStages_prog`, `rfl` — building on `StageParametric.qpeStages_prog_frame`,
    which already shipped that anchor).
  * **ANNOTATED** — `stagesProgN` is the annotated (`PPMProgN.lowerFlatNM`) lowering of a
    `StageSpec`, and at `frameStages` it is `FrameProgN.exactShorPPMFrameN` on the nose
    (`frameStages_progN`, `rfl`).
  * **CERTIFIED** — that same term carries `FrameProgN.exactShorPPMFrameN_succeeds_and_prices`'s
    content: the `κ/(log₂ N)⁴` Born-ratio bound computed from its OWN `progDenoteN` branch operators
    over its OWN `cwidthN` branches, plus the per-depth magic ledger and the strict-undercount
    theorem (§3).

  ## §B ★★ WHAT IS **NOT** CLOSED — read this before citing the capstone

  1. **THE VARIANT AXIS IS NOT TOUCHED HERE.**  `frameStages` is the VANILLA instance
     (`StageParametric.qpeStages` at the framed oracle and the exact inverse-QFT).  This file shows
     the certified object *goes through* the generic layer; it does NOT exhibit a certified
     NON-vanilla variant.  The brief's trap stands unaltered: `VariantDemo.bandedStages` is a real
     variant with a PROVED-NEGATIVE certificate at band `c ≤ 2`
     (`BandVacuity.band_le_two_bound_negative`), and the old `RAngle` IR caps the band at `3`
     (`Prims.RAngle_representable_iff`), so no `RAngle`-banded variant can be certified.  Nothing
     below claims otherwise.
  2. **THE BOUND IS TRANSPORTED, NOT DERIVED FROM THE PARAMETRIC LAYER.**  Conjunct 6 of §3's
     capstone is `FixedBridgeProof.frameSuccessProb_ge_kappa_minimal`, moved onto the parametric
     subject by two `rfl` anchors.  `StageParametric` proves NO probability of any kind — its §C.3
     records that stage 4 is semantically opaque there — so what the parametric layer contributes to
     the capstone is conjuncts 1–5 and 7–10 (structure, well-formedness, per-branch operator,
     resource ledger), and the probability comes from where it always came from.  A reader who takes
     "built through the parametric layer" to mean "the parametric layer proves the bound" is reading
     it wrong.
  3. **STAGE 4 STILL HAS NO BORN LAYER.**  Unchanged from `StageParametric` §C.3 and §9.5.
  4. **THE LEDGER IS A STATE COUNT, NOT A PRICE, AND NOT A LOWER BOUND** — `FrameProgN`'s honest
     scope items 2 and 3 travel verbatim with every number here.  `famWidth` remains pessimistic and
     no wire count may be read off it.

  ## §C ★★★ THE FINDING — WHICH LOWERING THE GENERIC CHAIN COVERS

  Asked precisely, as the brief demands: **`StageParametric.StageSpec.prog` is hardwired to
  `ExactShorPPM.lowerFlatN`.**  `StageSpec.prog_eq` (`StageParametric.lean:193`) is

      S.prog n = lowerFlatN n 0 S.rots ++ S.sweep (PPMProg.cwidth (lowerFlatN n 0 S.rots))

  so the entire generic chain — `prog_wf`, `prog_then_sweep`, `prog_realizes_exactly`,
  `prog_cwidth`, `prog_magicT` — is about the UN-annotated lowering, at every `StageSpec`.  There is
  no `progN` on `StageSpec` and no marker-aware lemma anywhere in `StageParametric` or
  `VariantDemo` (`VariantDemo` reaches `lowerFlatNM` only by naming it directly, never through the
  structure).  §2 therefore SUPPLIES the annotated analogue, `stagesProgN`, and settles what the
  existing chain does and does not buy for it:

  * **COVERED, for free, via `eraseMarks`** — everything erasure-invariant: `wfN`, `cwidthN`, and
    the per-branch operator `progDenoteN`.  `eraseMarks_stagesProgN` is the one bridge and the other
    three are its corollaries; `prog_wf` is reused unchanged for the `wfN` case.
  * **NOT COVERED** — every marker-sensitive readout: `ancAmpsOfProg` (the input STATE),
    `countMagicN` (the per-depth ledger) and `magicMarkCount` (the total).  These are invisible to
    `eraseMarks` by construction, so no theorem about `S.prog` can reach them.  §2.2 proves them
    directly over `lowerFlatNM`, each gated on ONE side condition — `SweepUniform S.sweep c 0`,
    i.e. stage 4 consumes no magic wherever it is placed, which `StageParametric` already defines
    and discharges for `Prims.measurePhasePPM` (`sweepUniform_measurePhasePPM`).
  * **AND THE TWO LOWERINGS ARE GENUINELY DIFFERENT OBJECTS** — `stagesProgN_ne_map_prog`: whenever
    `S.rots` holds one rotation of depth `≥ 4`, `stagesProgN S n ≠ (S.prog n).map ofPPMStmt`.  So
    `stagesProgN` is not a renaming of the existing lowering and §2 is not bookkeeping.

  ## §D FREE-VARIABLE DEPENDENCY CHECK — RUN, not asserted

  An unlinked conjunction has been the defect four audits caught here, so §3's capstone was
  falsification-tested before being written down.  Both tests were RUN and their outcomes are
  recorded verbatim in §4; both were rejected.  Every conjunct of §3 names either

      P := stagesProgN (frameStages k bits N a ainv anc) (famWidth k bits N a ainv)     (the term)

  or `G := (frameStages k bits N a ainv anc).prog (famWidth k bits N a ainv)` (its erasure's
  subject), at the SAME `(k, bits, N, a, ainv, anc)`, and conjuncts 4–5 are exactly the link `P ↔ G`.

  ## §E REUSE (file:line) — nothing below is re-derived

  `StageParametric.lean:170` `StageSpec`, `:183` `.rots`, `:190,193` `.prog`/`prog_eq`, `:209`
  `StagesOK`, `:265` `prog_wf`, `:329` `prog_realizes_exactly`, `:352` `SweepUniform`, `:361,370`
  `prog_cwidth`/`prog_magicT`, `:385` `qpeStages`, `:424` `qpeStages_prog_frame` (the anchor §1.1
  builds on), `:441` `qpeStages_ok`, `:449` `qpeStages_sweepUniform`, `:725` `offSpec` (§4's control).
  `PPMProgN.lean:264` `ofPPMStmt`, `:392` `progDenoteN_ofPPMProg`, `:419` `eraseMarks`, `:441`
  `eraseMarks_append`, `:463,479,499` `cwidthN_eraseMarks`/`wfFromN_eraseMarks`/
  `progDenoteN_eraseMarks`, `:643` `ancAmpsOfProg_map_ofPPMStmt`, `:753` `lowerFlatNM`, `:833`
  `eraseMarks_lowerFlatNM`, `:864` `cwidthN_lowerFlatNM`, `:962` `ancAmpsOfProg_lowerFlatNM`,
  `:1095` `countMagicN_lowerFlatNM`.
  `FrameProgN.lean:110` `exactShorPPMFrameN`, `:271` `frameSuccessProbN`, `:344` `countMagicN_map_le`,
  `:421` `magicMarkCount`, `:465` `magicMarkCount_map`, `:476` `perRotMagic`, `:508`
  `magicMarkCount_lowerFlatNM`, `:522` `sum_perRotMagic`, `:580` `deep_rotation_present`, `:590`
  `countMagicT_strictly_undercounts`, `:739` `frameSuccessProbN_ge_kappa_minimal`, `:771`
  `witness15_four_hypotheses`.
  `FixedBridgeProof.lean:261,266` `framedOracleGate`/`exactShorPPMFrame`, `:1069`
  `sizing_of_basicRelaxed` (the four redundant hypotheses), `:1086`
  `frameSuccessProb_ge_kappa_minimal`.
  `ExactShorPPM.lean:213,224` `lowerFlatN_cwidth`/`lowerFlatN_magicT`, `:874` `exactIQFTRots_axisOK`.
  `PPMSuccessFam.lean:542` `famWidth`, `phase_le_famWidth`.

  No `sorry`, no `axiom`, no `native_decide`, no `admit`, and no `by decide` in any theorem with a
  bound parameter.  ⚠ The token `decide` below occurs only inside `List.countP` predicates and in
  `decide_eq_true_eq`; neither is the tactic.
-/
import FormalRV.Descent.StageParametric
import FormalRV.Descent.FrameProgN
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000
set_option maxRecDepth 400000

namespace FormalRV.Descent.FrameViaStages

open FormalRV.Framework FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.Descent FormalRV.Descent.ExactShorPPM
open FormalRV.Descent.StageParametric
open FormalRV.Descent.PPMProgN
open FormalRV.Descent.FrameProgN
open FormalRV.Descent.AngleDepth FormalRV.Descent.LowerRotN
open FormalRV.Descent.RotN (denoteSeq)
open FormalRV.Descent.PPMSuccessFam (famWidth phase_le_famWidth)
open FormalRV.Descent.FixedBridgeProof (framedOracleGate exactShorPPMFrame)
open FormalRV.Descent.ExactQFTInPPM (exactIQFTRots)
open FormalRV.Descent.PPMSuccess (cascadeWidth ppmWidth ppmInState ppmReadout)
open FormalRV.Descent.PPMBorn (nrm2 sumSlots)
open FormalRV.Resource (countMagicT)
open Matrix

/-! ## §1. THE CERTIFIED PROGRAM AS A `StageSpec`.

`FixedBridgeProof.exactShorPPMFrame` is the program `frameSuccessProb_ge_kappa` is about.  §1.1
names the four stages it is made of; §1.2 discharges `StagesOK`; §1.3 reads the generic chain's
columns off it.  Everything here is an APPLICATION — the anchor `qpeStages_prog_frame` already
shipped in `StageParametric` §5.2, and this section's job is to put the side conditions and the
consequences next to it. -/

/-! ### §1.1 The stage spec, and the two `rfl` anchors. -/

/-- **THE FRAMED-SHOR STAGE SPEC.**  `StageParametric.qpeStages` at the framed oracle gate and the
exact inverse-QFT ladder, with the `(k+1)`-wire measure-and-reset sweep based at ancilla `anc`.
Stage 1 the H layer, stage 2 `gateRots (framedOracleGate …)`, stage 3 `exactIQFTRots (k+1)`,
stage 4 `Prims.measurePhasePPM anc · (k+1)`. -/
def frameStages (k bits N a ainv anc : Nat) : StageSpec :=
  qpeStages k (k + 1) anc (framedOracleGate k bits N a ainv) (exactIQFTRots (k + 1))

/-- The stage spec's rotation sequence IS `FrameProgN.frameQpeRots` — the list both the certified
program and its annotated twin are built from. -/
theorem frameStages_rots (k bits N a ainv anc : Nat) :
    (frameStages k bits N a ainv anc).rots = frameQpeRots k bits N a ainv := rfl

/-- **★★★ ANCHOR 1 (`rfl`).**  The four-stage compiled program at this spec, on the family register,
IS `FixedBridgeProof.exactShorPPMFrame` — the subject of `frameSuccessProb_ge_kappa`.  This is
`StageParametric.qpeStages_prog_frame` at the frame parameters, not a new derivation. -/
theorem frameStages_prog (k bits N a ainv anc : Nat) :
    (frameStages k bits N a ainv anc).prog (famWidth k bits N a ainv)
      = exactShorPPMFrame k bits N a ainv anc :=
  qpeStages_prog_frame k bits N a ainv anc

/-! ### §1.2 The four generic side conditions, discharged. -/

/-- **`StagesOK` FOR THE CERTIFIED PROGRAM.**  Stage 1 by `ExactShorPPM.hLayer_axisOK`, stage 2 by
`gateRots_axisOK` at `framedOracleGate_opsOK` / `framedOracleGate_width_le`, stage 3 by
`exactIQFTRots_axisOK`, stage 4 by `MeasureStage.measurePhasePPM_wfFrom` — all assembled by
`StageParametric.qpeStages_ok`.  Hypotheses are `FixedBridgeProof.exactShorPPMFrame_wf`'s, unchanged.
-/
theorem frameStages_ok (k bits N a ainv anc : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    StagesOK (famWidth k bits N a ainv) (frameStages k bits N a ainv anc) :=
  qpeStages_ok (famWidth k bits N a ainv) k (k + 1) anc
    (phase_le_famWidth k bits N a ainv)
    (framedOracleGate k bits N a ainv)
    (FormalRV.Descent.FixedBridgeProof.framedOracleGate_opsOK k bits N a ainv hbits hN_pos hN hN2)
    (FormalRV.Descent.FixedBridgeProof.framedOracleGate_width_le k bits N a ainv hbits hN_pos hN
      hN2)
    (exactIQFTRots (k + 1))
    (exactIQFTRots_axisOK (famWidth k bits N a ainv) (k + 1)
      (phase_le_famWidth k bits N a ainv))

/-- Stage 4 binds `k+1` outcome slots and consumes no magic, wherever it is placed — the side
condition §2.2's marker lemmas and §1.3's columns are gated on. -/
theorem frameStages_sweepUniform (k bits N a ainv anc : Nat) :
    SweepUniform (frameStages k bits N a ainv anc).sweep (k + 1) 0 :=
  qpeStages_sweepUniform k (k + 1) anc (framedOracleGate k bits N a ainv) (exactIQFTRots (k + 1))

/-! ### §1.3 The generic chain's output, at this instance.

⚠ These are `StageParametric` §3–§4 applied, with the PARAMETRIC term as the visible subject.  Their
`exactShorPPMFrame`-subject twins already exist (`StageParametric.exactShorPPMFrame_wf_subsumed`,
`ExactShorPPM.exactShorPPM_magicT`); what is new is only that the subject here is
`(frameStages …).prog (famWidth …)`, which is what makes §3's conjunction linked. -/

/-- **WELL FORMED, THROUGH THE GENERIC LAYER.** -/
theorem frameStages_wf (k bits N a ainv anc : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    PPMProg.wf ((frameStages k bits N a ainv anc).prog (famWidth k bits N a ainv)) = true :=
  prog_wf (frameStages_ok k bits N a ainv anc hbits hN_pos hN hN2)

/-- **THE SLOT COLUMN, THROUGH THE GENERIC LAYER** — two slots per teleport block plus the sweep's
`k+1`.  ⚠ A slot count, not a wire count; `famWidth` is pessimistic. -/
theorem frameStages_cwidth (k bits N a ainv anc : Nat) :
    PPMProg.cwidth ((frameStages k bits N a ainv anc).prog (famWidth k bits N a ainv))
      = ((frameQpeRots k bits N a ainv).map rotSlotsN).sum + (k + 1) :=
  prog_cwidth (frameStages_sweepUniform k bits N a ainv anc) (famWidth k bits N a ainv)

/-- **THE `T` COLUMN, THROUGH THE GENERIC LAYER.**  ⚠ An UNDER-COUNT of magic consumption — §3's
conjunct 9 is that fact, on this very program. -/
theorem frameStages_magicT (k bits N a ainv anc : Nat) :
    countMagicT ((frameStages k bits N a ainv anc).prog (famWidth k bits N a ainv))
      = (frameQpeRots k bits N a ainv).countP (fun r => decide (3 ≤ r.angle.exp)) := by
  have h := prog_magicT (frameStages_sweepUniform k bits N a ainv anc) (famWidth k bits N a ainv)
  rw [Nat.add_zero] at h
  exact h

/-! ## §2. ★★★ THE ANNOTATED LOWERING OF A `StageSpec`.

§C's finding: `StageSpec.prog` is `lowerFlatN`-based, so the generic chain does not reach the
annotated IR at all.  `stagesProgN` is the analogue, defined at the same four-stage form: stages 1–3
lowered by `PPMProgN.lowerFlatNM` (which emits the `useMagic`/`useZero` markers `lowerFlatN` throws
away), stage 4 embedded by `ofPPMStmt` at the slot base the ANNOTATED prefix leaves behind. -/

/-- **★★★ THE ANNOTATED FOUR-STAGE PROGRAM.**  `StageSpec.prog` with `ExactShorPPM.lowerFlatN`
replaced by `PPMProgN.lowerFlatNM` and stage 4 embedded.  Nothing else changes: same four stages,
same ambient width, same slot base (§2.1's `prefix_cwidthN` proves the base is literally the same
number). -/
def stagesProgN (S : StageSpec) (n : Nat) : PPMProgN :=
  lowerFlatNM n 0 S.rots
    ++ (S.sweep (PPMProgN.cwidthN (lowerFlatNM n 0 S.rots))).map ofPPMStmt

/-- The un-annotated lowering, spelled out — `StageParametric.StageSpec.prog_eq`, restated here so
§C's claim "`StageSpec.prog` is hardwired to `lowerFlatN`" is inspectable next to `stagesProgN`
rather than only asserted in prose. -/
theorem prog_eq_lowerFlatN (S : StageSpec) (n : Nat) :
    S.prog n = lowerFlatN n 0 S.rots ++ S.sweep (PPMProg.cwidth (lowerFlatN n 0 S.rots)) := rfl

/-! ### §2.1 What the EXISTING chain buys for free — everything erasure-invariant. -/

/-- Markers bind no slots, so the annotated prefix leaves the sweep at the same slot base the
un-annotated one does. -/
theorem prefix_cwidthN (S : StageSpec) (n : Nat) :
    PPMProgN.cwidthN (lowerFlatNM n 0 S.rots) = PPMProg.cwidth (lowerFlatN n 0 S.rots) := by
  rw [cwidthN_lowerFlatNM, lowerFlatN_cwidth]

/-- **★★★ THE ONE BRIDGE.**  Erasing the annotated four-stage program gives the erasure of the
embedded un-annotated one, at EVERY `StageSpec` and every ambient width.  Every erasure-invariant
readout below is a corollary of this line.

⚠ The right-hand side is `eraseMarks ((S.prog n).map ofPPMStmt)`, not `(S.prog n).map ofPPMStmt`:
the un-annotated program carries `useT` markers of its own, which `ofPPMStmt` sends to
`useMagic false ⟨3⟩` — marks too.  This is `FrameProgN.eraseMarks_exactShorPPMFrameN`'s shape, with
the four stages abstract. -/
theorem eraseMarks_stagesProgN (S : StageSpec) (n : Nat) :
    eraseMarks (stagesProgN S n) = eraseMarks ((S.prog n).map ofPPMStmt) := by
  show eraseMarks (lowerFlatNM n 0 S.rots ++ _) = eraseMarks ((lowerFlatN n 0 S.rots ++ _).map _)
  rw [List.map_append, eraseMarks_append, eraseMarks_append, eraseMarks_lowerFlatNM,
    prefix_cwidthN]

/-- **THE PER-BRANCH OPERATOR IS UNCHANGED**, at every width, outcome stream and trace: annotation
is semantically free at every `StageSpec`.  So every matrix fact `StageParametric` §3 proves about
`S.prog n` holds of `stagesProgN S n` verbatim. -/
theorem progDenoteN_stagesProgN (S : StageSpec) (n d : Nat) (ω : Nat → Bool) (outs : List Bool) :
    progDenoteN d ω outs (stagesProgN S n) = progDenote d ω outs (S.prog n) := by
  rw [← progDenoteN_eraseMarks d ω (stagesProgN S n) outs, eraseMarks_stagesProgN,
    progDenoteN_eraseMarks, progDenoteN_ofPPMProg]

/-- The classical column is unchanged, so the annotated program has the same branch SET. -/
theorem cwidthN_stagesProgN (S : StageSpec) (n : Nat) :
    PPMProgN.cwidthN (stagesProgN S n) = PPMProg.cwidth (S.prog n) := by
  rw [← cwidthN_eraseMarks, eraseMarks_stagesProgN, cwidthN_eraseMarks, cwidthN_map]

/-- **THE ANNOTATED PROGRAM IS WELL FORMED, FROM `StagesOK` ALONE** — `StageParametric.prog_wf`
reused unchanged, through erasure.  No new obligation appears: markers are `wfAtN` at every bound. -/
theorem wfN_stagesProgN {n : Nat} {S : StageSpec} (h : StagesOK n S) :
    PPMProgN.wfN (stagesProgN S n) = true := by
  show PPMProgN.wfFromN 0 (stagesProgN S n) = true
  rw [← wfFromN_eraseMarks, eraseMarks_stagesProgN, wfFromN_eraseMarks, wfFromN_map]
  exact prog_wf h

/-! ### §2.2 What the existing chain does NOT buy — the marker-sensitive readouts.

Each is gated on `SweepUniform S.sweep c 0`: stage 4 consumes no magic wherever it is placed.  That
is the SAME side condition `StageParametric` §4 already needs for its resource columns, and
`sweepUniform_measurePhasePPM` discharges it for the measure-and-reset sweep. -/

/-- **★★★★ THE INPUT STATE IS THE PROGRAM'S OWN, AT EVERY `StageSpec`.**  The ancilla amplitude list
obtained by walking the annotated program's markers is `ExactShorPPM.ancAmpsN` of the stage spec's
rotation sequence — the list `PPMSuccess.ppmInState` builds the register from.  `FrameProgN` §3's
crux with the four stages abstract. -/
theorem ancAmpsOfProg_stagesProgN {S : StageSpec} {c : Nat} (hU : SweepUniform S.sweep c 0)
    (n : Nat) :
    ancAmpsOfProg (stagesProgN S n) = ancAmpsN S.rots := by
  show ancAmpsOfProg (lowerFlatNM n 0 S.rots ++ _) = _
  rw [ancAmpsOfProg_append, ancAmpsOfProg_lowerFlatNM, ancAmpsOfProg_map_ofPPMStmt, hU.2,
    List.replicate_zero, List.append_nil]

/-- **★★★ THE PER-DEPTH MAGIC LEDGER OF THE FOUR-STAGE FORM**, in closed form, at every depth `d`
and every `StageSpec`: a `countP` over the stage spec's own rotation sequence.  ⚠ A ledger of
consumed STATES, not a price. -/
theorem countMagicN_stagesProgN {S : StageSpec} {c : Nat} (hU : SweepUniform S.sweep c 0)
    (n d : Nat) :
    countMagicN ⟨d⟩ (stagesProgN S n)
      = S.rots.countP (fun r => decide ((r.angle.exp = 2 ∧ d = 2)
          ∨ (3 ≤ r.angle.exp ∧ 3 ≤ d ∧ d ≤ r.angle.exp))) := by
  show countMagicN ⟨d⟩ (lowerFlatNM n 0 S.rots ++ _) = _
  rw [countMagicN_append, countMagicN_lowerFlatNM]
  have h := countMagicN_map_le (⟨d⟩ : RAngleN) (S.sweep (PPMProgN.cwidthN (lowerFlatNM n 0 S.rots)))
  rw [hU.2] at h
  omega

/-- **THE TOTAL MAGIC BILL OF THE FOUR-STAGE FORM**, angle-blind, in closed form. -/
theorem magicMarkCount_stagesProgN {S : StageSpec} {c : Nat} (hU : SweepUniform S.sweep c 0)
    (n : Nat) :
    magicMarkCount (stagesProgN S n) = (S.rots.map (fun r => perRotMagic r.angle.exp)).sum := by
  show magicMarkCount (lowerFlatNM n 0 S.rots ++ _) = _
  rw [magicMarkCount_append, magicMarkCount_lowerFlatNM, magicMarkCount_map, hU.2, Nat.add_zero]

/-- **★★★ THE TWO LOWERINGS ARE DIFFERENT OBJECTS — PROVED, NOT ASSERTED.**  If the stage spec's
rotation sequence contains ONE rotation of depth `≥ 4`, then the annotated lowering is not the
embedding of the un-annotated one, at any ambient width.  The separator is `magicMarkCount`:
embedding can only report `Resource.countMagicT` (`magicMarkCount_map`), while `lowerFlatNM` emits
the deep cascade's markers too (`sum_perRotMagic`'s `deepMagicCount` column, positive by hypothesis).

This is why §2 is not bookkeeping: `stagesProgN` is outside the range of anything
`StageParametric` can name. -/
theorem stagesProgN_ne_map_prog {S : StageSpec} {c : Nat} (hU : SweepUniform S.sweep c 0)
    (n : Nat) {r : RotN} (hr : r ∈ S.rots) (hdeep : 4 ≤ r.angle.exp) :
    stagesProgN S n ≠ (S.prog n).map ofPPMStmt := by
  intro hEq
  have h1 : magicMarkCount (stagesProgN S n) = magicMarkCount ((S.prog n).map ofPPMStmt) := by
    rw [hEq]
  rw [magicMarkCount_stagesProgN hU, magicMarkCount_map, sum_perRotMagic,
    prog_magicT hU n, Nat.add_zero] at h1
  have hpos : 0 < deepMagicCount S.rots :=
    deepMagicCount_pos_of_mem hr (by
      show FormalRV.Descent.DepthPrice.isDeep r = true
      simp only [FormalRV.Descent.DepthPrice.isDeep, decide_eq_true_eq]
      exact hdeep)
  omega

/-! ### §2.3 ★★★★ THE FOUR-STAGE PER-BRANCH CAPSTONE, ON THE ANNOTATED PROGRAM AND ITS OWN STATE.

`StageParametric.prog_realizes_exactly` runs the un-annotated program on a state built from
`ancAmpsN S.rots` — data outside the program.  Composed with §2.1–§2.2 it becomes a statement about
the ANNOTATED program applied to the state ITS OWN MARKERS name.  ⚠ Honest scope inherited verbatim
from `StageParametric` §C: per-branch, un-normalised, and stage 4 stays an opaque factor. -/

/-- **★★★★ THE ANNOTATED FOUR-STAGE PER-BRANCH CAPSTONE.**  On every measurement branch, the
ANNOTATED compiled program of all four stages, applied to `ψ ⊗ (the ancillas its own markers name)`,
equals the branch scalar times the embedded stage 4's branch operator applied to
`(denoteSeq n S.meas · denoteSeq n S.oracle · denoteSeq n S.prep) · ψ`.  A composition of
`prog_realizes_exactly` with §2.1's transfer and §2.2's amplitude identity — no new denotational
fact. -/
theorem stagesProgN_realizes_exactly {n : Nat} {S : StageSpec} {c : Nat} (h : StagesOK n S)
    (hU : SweepUniform S.sweep c 0) (ω : Nat → Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenoteN (ampsWidth n (ancAmpsOfProg (stagesProgN S n))) ω [] (stagesProgN S n)).mulVec
      (stateOver (ancAmpsOfProg (stagesProgN S n)) (ancAmpsOfProg (stagesProgN S n)) n ψ)
    = branchScalarN ω S.rots 0
      • (progDenoteN (ampsWidth n (ancAmpsOfProg (stagesProgN S n))) ω
          (MeasureStage.afterTrace ω [] (lowerFlatN n 0 S.rots))
          ((S.sweep (PPMProg.cwidth (lowerFlatN n 0 S.rots))).map ofPPMStmt)).mulVec
        (stateOver (ancAmpsOfProg (stagesProgN S n)) (ancOutAmpsN ω S.rots 0) n
          ((denoteSeq n S.meas * denoteSeq n S.oracle * denoteSeq n S.prep).mulVec ψ)) := by
  rw [ancAmpsOfProg_stagesProgN hU n, progDenoteN_stagesProgN, progDenoteN_ofPPMProg]
  exact prog_realizes_exactly h ω ψ

/-! ## §3. ★★★★★ THE CAPSTONE — ONE OBJECT, PARAMETRIC ∧ ANNOTATED ∧ CERTIFIED.

§3.1 pins the subject with two `rfl` anchors so that no conjunct of §3.2 is about a different term;
§3.2 is the conjunction; §3.3 discharges its hypotheses at odd `N = 15`. -/

/-! ### §3.1 The two `rfl` anchors that pin the subject. -/

/-- **★★★ ANCHOR 2 (`rfl`).**  The ANNOTATED four-stage program at the framed stage spec, on the
family register, IS `FrameProgN.exactShorPPMFrameN` — the object
`exactShorPPMFrameN_succeeds_and_prices` is about.  Together with `frameStages_prog` this is what
makes §3.2's conjunction linked: both the certified `PPMProg` and its annotated twin are values of
the SAME `StageSpec`. -/
theorem frameStages_progN (k bits N a ainv anc : Nat) :
    stagesProgN (frameStages k bits N a ainv anc) (famWidth k bits N a ainv)
      = exactShorPPMFrameN k bits N a ainv anc := rfl

/-- **★★★ ANCHOR 3 (`rfl`) — THE PROBABILITY IS THE PARAMETRIC PROGRAM'S OWN.**
`FrameProgN.frameSuccessProbN` is, by definition, the ratio of two `sumSlots` of
`nrm2 ((progDenoteN … P).mulVec …)` over `P`'s own `cwidthN` branches, where
`P = stagesProgN (frameStages …) (famWidth …)`.  Stated with `P` written out so the reader does not
take on trust that the probability is about the parametric term. -/
theorem frameStages_successProbN_is_the_ratio (a ainv r N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    frameSuccessProbN a ainv r N bits k anc ψ
      = sumSlots
            (fun ω => FormalRV.SQIRPort.r_found
                (ppmReadout ω (cascadeWidth (famWidth k bits N a ainv) k
                  (framedOracleGate k bits N a ainv)) (k + 1)) (k + 1) r a N
              * nrm2 ((progDenoteN
                    (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
                    ω [] (stagesProgN (frameStages k bits N a ainv anc)
                          (famWidth k bits N a ainv))).mulVec
                  (ppmInState (famWidth k bits N a ainv) k
                    (framedOracleGate k bits N a ainv) ψ)))
            (cascadeWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) + (k + 1))
            0 (fun _ => false)
        / sumSlots
            (fun ω => nrm2 ((progDenoteN
                  (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
                  ω [] (stagesProgN (frameStages k bits N a ainv anc)
                        (famWidth k bits N a ainv))).mulVec
                (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) ψ)))
            (PPMProgN.cwidthN (stagesProgN (frameStages k bits N a ainv anc)
              (famWidth k bits N a ainv))) 0 (fun _ => false) := rfl

/-! ### §3.2 The conjunction. -/

/-- **★★★★★ ONE OBJECT, BUILT THROUGH THE PARAMETRIC LAYER, ANNOTATED, AND CERTIFIED.**

Write `S := frameStages k bits N a ainv anc`, `G := S.prog (famWidth k bits N a ainv)` and
`P := stagesProgN S (famWidth k bits N a ainv)`.  On FOUR hypotheses
(`FixedBridgeProof`'s three minimal ones plus `2 ≤ k`):

1. **PARAMETRIC** — `G` IS `FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc`, the program the
   repo's success bound is about;
2. `S` satisfies the generic four-stage side condition `StageParametric.StagesOK`;
3. …hence `G` is well formed, by `StageParametric.prog_wf` and nothing else;
4. **ANNOTATED** — `P` erases to `G`'s embedding, so `P` is `G`'s annotation and not another program;
5. …and `P`'s per-branch operator IS `G`'s, at every width, outcome stream and trace;
6. **CERTIFIED** — `P`'s Born ratio (accepting weight over total weight, both `sumSlots` of `nrm2`
   of `P`'s OWN `progDenoteN` branch operators over `P`'s OWN `cwidthN` branches) is
   `≥ κ/(log₂ N)⁴`;
7. `P`'s per-depth magic ledger is a closed-form `countP` over `S`'s OWN rotation sequence
   `S.rots`, at every depth;
8. that ledger's `d = 3` slice IS `Resource.countMagicT G` — the shared `Resource/` API is
   recovered, not replaced;
9. and `Resource.countMagicT G` is STRICTLY less than `P`'s total magic consumption;
10. so `P` is not the embedding of `G`: the annotated lowering is a genuinely different object
    (§2.2), which is what makes conjuncts 7–9 content rather than bookkeeping.

⚠ **Conjunct 6 is TRANSPORTED, not proved here** (§B.2): it is
`FixedBridgeProof.frameSuccessProb_ge_kappa_minimal` moved onto `P` by §3.1's `rfl` anchors.  The
parametric layer proves conjuncts 1–5 and 7–10; it proves no probability.  ⚠ And `frameStages` is
the VANILLA instance — this is not a certified non-vanilla variant (§B.1).  ⚠ `FrameProgN`'s honest
scope (markers determine the input STATE, not the matrix; state counts are not a price; nothing here
is a lower bound) travels with conjuncts 6–9 unchanged. -/
theorem frameStages_parametric_annotated_and_certified (a ainv r N bits k anc : Nat)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits) (h_inv : a * ainv % N = 1) (hk : 2 ≤ k) :
    (frameStages k bits N a ainv anc).prog (famWidth k bits N a ainv)
        = exactShorPPMFrame k bits N a ainv anc
    ∧ StagesOK (famWidth k bits N a ainv) (frameStages k bits N a ainv anc)
    ∧ PPMProg.wf ((frameStages k bits N a ainv anc).prog (famWidth k bits N a ainv)) = true
    ∧ eraseMarks (stagesProgN (frameStages k bits N a ainv anc) (famWidth k bits N a ainv))
        = eraseMarks
            (((frameStages k bits N a ainv anc).prog (famWidth k bits N a ainv)).map ofPPMStmt)
    ∧ (∀ (d : Nat) (ω : Nat → Bool) (outs : List Bool),
        progDenoteN d ω outs
            (stagesProgN (frameStages k bits N a ainv anc) (famWidth k bits N a ainv))
          = progDenote d ω outs
              ((frameStages k bits N a ainv anc).prog (famWidth k bits N a ainv)))
    ∧ sumSlots
            (fun ω => FormalRV.SQIRPort.r_found
                (ppmReadout ω (cascadeWidth (famWidth k bits N a ainv) k
                  (framedOracleGate k bits N a ainv)) (k + 1)) (k + 1) r a N
              * nrm2 ((progDenoteN
                    (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
                    ω [] (stagesProgN (frameStages k bits N a ainv anc)
                          (famWidth k bits N a ainv))).mulVec
                  (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv)
                    (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv))))
            (cascadeWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) + (k + 1))
            0 (fun _ => false)
        / sumSlots
            (fun ω => nrm2 ((progDenoteN
                  (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
                  ω [] (stagesProgN (frameStages k bits N a ainv anc)
                        (famWidth k bits N a ainv))).mulVec
                (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv)
                  (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv))))
            (PPMProgN.cwidthN (stagesProgN (frameStages k bits N a ainv anc)
              (famWidth k bits N a ainv))) 0 (fun _ => false)
        ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4
    ∧ (∀ d : Nat,
        countMagicN ⟨d⟩ (stagesProgN (frameStages k bits N a ainv anc) (famWidth k bits N a ainv))
          = (frameStages k bits N a ainv anc).rots.countP
              (fun r' => decide ((r'.angle.exp = 2 ∧ d = 2)
                ∨ (3 ≤ r'.angle.exp ∧ 3 ≤ d ∧ d ≤ r'.angle.exp))))
    ∧ countMagicN ⟨3⟩ (stagesProgN (frameStages k bits N a ainv anc) (famWidth k bits N a ainv))
        = countMagicT ((frameStages k bits N a ainv anc).prog (famWidth k bits N a ainv))
    ∧ countMagicT ((frameStages k bits N a ainv anc).prog (famWidth k bits N a ainv))
        < magicMarkCount
            (stagesProgN (frameStages k bits N a ainv anc) (famWidth k bits N a ainv))
    ∧ stagesProgN (frameStages k bits N a ainv anc) (famWidth k bits N a ainv)
        ≠ ((frameStages k bits N a ainv anc).prog (famWidth k bits N a ainv)).map ofPPMStmt := by
  obtain ⟨hN_pos, hN, hbits, _⟩ :=
    FormalRV.Descent.FixedBridgeProof.sizing_of_basicRelaxed h_basic_r hN2
  obtain ⟨rdeep, hrmem, hrdeep⟩ := deep_rotation_present k bits N a ainv hk
  exact ⟨frameStages_prog k bits N a ainv anc,
    frameStages_ok k bits N a ainv anc hbits hN_pos hN hN2,
    frameStages_wf k bits N a ainv anc hbits hN_pos hN hN2,
    eraseMarks_stagesProgN _ _,
    fun d ω outs => progDenoteN_stagesProgN _ _ _ _ _,
    frameSuccessProbN_ge_kappa_minimal a ainv r N bits k anc h_basic_r hN2 h_inv,
    countMagicN_stagesProgN (frameStages_sweepUniform k bits N a ainv anc) _,
    countMagicN_three_exactShorPPMFrameN k bits N a ainv anc,
    countMagicT_strictly_undercounts k bits N a ainv anc hk,
    stagesProgN_ne_map_prog (frameStages_sweepUniform k bits N a ainv anc) _ hrmem hrdeep⟩

/-! ### §3.3 ★ NON-VACUITY — the four hypotheses hold at an ODD modulus.

`#verify_clean` cannot see vacuity and this repo has shipped an axiom-clean capstone whose
hypotheses were jointly contradictory, so the four are discharged at
`(a, ainv, r, N, bits, k) = (2, 8, 4, 15, 5, 7)`, `N = 15` ODD, reusing
`FrameProgN.witness15_four_hypotheses`. -/

/-- **★★★★★ HYPOTHESIS-FREE, AT ODD `N = 15`: THE PARAMETRIC TERM IS ANNOTATED AND CERTIFIED.**
The five headline conjuncts of §3.2 at the repo's odd-`N` witness and EVERY `anc`.  (Conjuncts 2–5
and 7 are omitted only for length; they are `frameStages_parametric_annotated_and_certified`'s at the
same numbers.) -/
theorem frameStages_at_15 (anc : Nat) :
    (frameStages 7 5 15 2 8 anc).prog (famWidth 7 5 15 2 8) = exactShorPPMFrame 7 5 15 2 8 anc
    ∧ frameSuccessProbN 2 8 4 15 5 7 anc
          (FormalRV.Descent.FamInputStateRev.famInitStateRev 7 5 15 2 8)
        ≥ FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4
    ∧ countMagicN ⟨3⟩ (stagesProgN (frameStages 7 5 15 2 8 anc) (famWidth 7 5 15 2 8))
        = countMagicT ((frameStages 7 5 15 2 8 anc).prog (famWidth 7 5 15 2 8))
    ∧ countMagicT ((frameStages 7 5 15 2 8 anc).prog (famWidth 7 5 15 2 8))
        < magicMarkCount (stagesProgN (frameStages 7 5 15 2 8 anc) (famWidth 7 5 15 2 8))
    ∧ stagesProgN (frameStages 7 5 15 2 8 anc) (famWidth 7 5 15 2 8)
        ≠ ((frameStages 7 5 15 2 8 anc).prog (famWidth 7 5 15 2 8)).map ofPPMStmt := by
  have h := frameStages_parametric_annotated_and_certified 2 8 4 15 5 7 anc
    witness15_four_hypotheses.1 (by norm_num) witness15_four_hypotheses.2.2.1 (by norm_num)
  exact ⟨h.1,
    frameSuccessProbN_ge_kappa_minimal 2 8 4 15 5 7 anc witness15_four_hypotheses.1 (by norm_num)
      witness15_four_hypotheses.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-! ## §4. ⚠ THE FREE-VARIABLE DEPENDENCY CHECK — RUN, then deleted.  Verbatim outcomes.

§3.2's conjunction was falsification-tested against the failure mode audits have caught four times
here: conjuncts that look joint but are about different terms.  Both tests were RUN in a scratch
copy of this file and both were REJECTED; the scratch copy is deleted.

**TEST 1 — perturb the SUBJECT's parameter in ONE conjunct.**  Conjunct 9's `magicMarkCount` subject
was changed from `stagesProgN (frameStages k …) (famWidth k …)` to
`stagesProgN (frameStages (k+1) …) (famWidth (k+1) …)`, leaving the rest of the theorem and the whole
proof term untouched.  Verbatim:

    Application type mismatch: The argument
      countMagicT_strictly_undercounts k bits N a ainv anc hk
    has type
      countMagicT (exactShorPPMFrame k bits N a ainv anc) <
        magicMarkCount (exactShorPPMFrameN k bits N a ainv anc)
    but is expected to have type
      countMagicT ((frameStages k bits N a ainv anc).prog (famWidth k bits N a ainv)) <
        magicMarkCount (stagesProgN (frameStages (k + 1) bits N a ainv anc)
          (famWidth (k + 1) bits N a ainv))

  — so conjunct 9 is genuinely tied to the same `k` as conjuncts 1–8, and the anchors are what ties
  it (note the left-hand type is stated in `exactShorPPMFrame`/`exactShorPPMFrameN` and matches only
  because §1.1 and §3.1 are `rfl`).

**TEST 2 — swap the SUBJECT of the certified conjunct for another `StageSpec`'s program.**  In
conjunct 6 alone, `stagesProgN (frameStages k bits N a ainv anc) …` was replaced by
`stagesProgN (StageParametric.offSpec 3 anc) …` (the deliberately non-Shor spec of
`StageParametric` §7.3) in BOTH the `progDenoteN` and the `cwidthN` position.  Verbatim:

    (deterministic) timeout at `whnf`, maximum number of heartbeats (1600000) has been reached

  reported at the `theorem` line — i.e. the proof term does NOT prove the perturbed statement (the
  elaborator cannot even reduce the substituted subject to the one the transported bound is about).
  The failure is noisier than Test 1's but is a rejection all the same, and it is the discriminating
  one: it shows conjunct 6's `≥ κ/(log₂ N)⁴` is a claim about THIS program and does not survive
  substituting a different four-stage program at the same width.

⚠ Two perturbations that were considered and are NOT tests: changing `anc` uniformly inside conjunct
6 (the bound holds for every `anc`, so it stays provable — correctly), and replacing conjunct 6's
subject by `exactShorPPMFrameN k bits N a ainv anc` (which is `rfl`-equal by §3.1, so it stays
provable — also correctly).  Recording them is part of the check: a "falsification test" that any
perturbation fails would be measuring nothing.

## §5. NUMERIC VALIDATION — the generic layer, RUN, with negative controls.

`#guard` is the compiled evaluator on actual `PPMProgN` values, a DIFFERENT checker from the
kernel's `rfl`.  ⚠ `#guard` is an untrusted interpreter: corroboration, never a substitute.
⚠ The frame instance itself is not `#guard`-able (`exactShorPPMFrame` is `noncomputable`), so these
run at the vanilla QPE spec `StageParametric.qpeStages`, where §2's generic lemmas are the same
theorems. -/

/-! **THE ERASURE BRIDGE (§2.1), MEASURED** — and its negative control: the annotated program is NOT
the embedded un-annotated one, though the two erase to the same thing. -/
#guard eraseMarks (stagesProgN (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)) 3)
        == eraseMarks ((exactShorPPM 3 1 2 0 Gate.I).map ofPPMStmt)
#guard stagesProgN (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)) 3
        != (exactShorPPM 3 1 2 0 Gate.I).map ofPPMStmt
#guard PPMProgN.wfN (stagesProgN (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)) 3) == true
#guard PPMProgN.cwidthN (stagesProgN (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)) 3)
        == PPMProg.cwidth (exactShorPPM 3 1 2 0 Gate.I)

/-! **THE LEDGER (§2.2), MEASURED.**  Depth `3` recovers `Resource.countMagicT` exactly; the TOTAL
is strictly larger — `15` against `3` at the toy size, `313` against `91` at `(n,k,m) = (9,7,8)`, a
`3.44×` under-count.  ⚠ State counts, not a price (§B.4). -/
#guard countMagicN ⟨3⟩ (stagesProgN (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)) 3)
        == countMagicT (exactShorPPM 3 1 2 0 Gate.I)
#guard countMagicT (exactShorPPM 3 1 2 0 Gate.I) == 3
#guard magicMarkCount (stagesProgN (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)) 3) == 15
#guard countMagicT (exactShorPPM 9 7 8 0 (Gate.CCX 8 9 10)) == 91
#guard magicMarkCount (stagesProgN (qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)) 9) == 313
#guard countMagicN ⟨4⟩ (stagesProgN (qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)) 9) == 63

/-! **NEGATIVE CONTROL on the ledger**: the deep counts are exactly what the embedding cannot carry —
`ofPPMStmt` produces markers only at `⟨3⟩`, so the embedded program reports ZERO at depth `4` while
the annotated one reports `63`. -/
#guard countMagicN ⟨4⟩ ((exactShorPPM 9 7 8 0 (Gate.CCX 8 9 10)).map ofPPMStmt) == 0
#guard magicMarkCount ((exactShorPPM 9 7 8 0 (Gate.CCX 8 9 10)).map ofPPMStmt) == 91

/-! **ALL FOUR STAGES ARE STILL INDEPENDENTLY LIVE** in the ANNOTATED lowering: swapping any one
stage leaves a `wfN` program, so §2.1 is not passing only on the vanilla shape. -/
#guard PPMProgN.wfN (stagesProgN
        { qpeStages 1 2 0 Gate.I (exactIQFTRots 2) with prep := [] : StageSpec } 3) == true
#guard PPMProgN.wfN (stagesProgN
        { qpeStages 1 2 0 Gate.I (exactIQFTRots 2) with oracle := exactIQFTRots 2 : StageSpec } 3)
        == true
#guard PPMProgN.wfN (stagesProgN
        { qpeStages 1 2 0 Gate.I (exactIQFTRots 2) with sweep := framedSweep 0 2 : StageSpec } 3)
        == true
#guard PPMProgN.wfN (stagesProgN (offSpec 3 0) 6) == true

/-! ## §6. ⚠ THE LEDGER OF WHAT REMAINS — the audit's gap, half-closed.

1. **CLOSED HERE.**  "No object in the repo is simultaneously … annotated and certified, built
   through `StageParametric`" — `stagesProgN (frameStages …) (famWidth …)` is all three
   (§3.2 conjuncts 1, 4, 6).
2. **NOT CLOSED HERE.**  "… simultaneously a VARIANT …".  `frameStages` is `qpeStages` at the
   vanilla arguments.  A certified NON-vanilla variant needs the `RAngleN`-banded route the brief
   describes (band `c ≥ 18` at `N = 15`, `c ≥ 64` at RSA-2048, since positivity needs
   `2·eps < κ/(log₂ N)⁴`), and NOTHING in this file supplies it.  In particular the existing
   `VariantDemo.bandedStages` is still uncertified and still capped at band `3` by the old `RAngle`
   IR — annotating it would produce a NEGATIVE certificate, which is not a certificate.
3. **THE BOUND STILL COMES FROM `FixedBridgeProof`** (§B.2).  Making the parametric layer PROVE a
   probability requires a Born statement over an abstract stage 4, which `StageParametric` §C.3
   explicitly does not have and this file does not add.
4. **THE STAGE COUNT AND ORDER ARE STILL FIXED** — `StageParametric` §9.1, unchanged: three unitary
   stages then one readout, no feedforward in the middle.  `stagesProgN` inherits that shape
   exactly.
5. **NO MAGIC-MONOTONE LOWER BOUND** — conjunct 9 says the compiler EMITS more magic than
   `countMagicT` sees, never that any program for this unitary must.

## §7. GATES. -/

#verify_clean FormalRV.Descent.FrameViaStages.frameStages_rots
#verify_clean FormalRV.Descent.FrameViaStages.frameStages_prog
#verify_clean FormalRV.Descent.FrameViaStages.frameStages_ok
#verify_clean FormalRV.Descent.FrameViaStages.frameStages_sweepUniform
#verify_clean FormalRV.Descent.FrameViaStages.frameStages_wf
#verify_clean FormalRV.Descent.FrameViaStages.frameStages_cwidth
#verify_clean FormalRV.Descent.FrameViaStages.frameStages_magicT
#verify_clean FormalRV.Descent.FrameViaStages.prog_eq_lowerFlatN
#verify_clean FormalRV.Descent.FrameViaStages.prefix_cwidthN
#verify_clean FormalRV.Descent.FrameViaStages.eraseMarks_stagesProgN
#verify_clean FormalRV.Descent.FrameViaStages.progDenoteN_stagesProgN
#verify_clean FormalRV.Descent.FrameViaStages.cwidthN_stagesProgN
#verify_clean FormalRV.Descent.FrameViaStages.wfN_stagesProgN
#verify_clean FormalRV.Descent.FrameViaStages.ancAmpsOfProg_stagesProgN
#verify_clean FormalRV.Descent.FrameViaStages.countMagicN_stagesProgN
#verify_clean FormalRV.Descent.FrameViaStages.magicMarkCount_stagesProgN
#verify_clean FormalRV.Descent.FrameViaStages.stagesProgN_ne_map_prog
#verify_clean FormalRV.Descent.FrameViaStages.stagesProgN_realizes_exactly
#verify_clean FormalRV.Descent.FrameViaStages.frameStages_progN
#verify_clean FormalRV.Descent.FrameViaStages.frameStages_successProbN_is_the_ratio
#verify_clean FormalRV.Descent.FrameViaStages.frameStages_parametric_annotated_and_certified
#verify_clean FormalRV.Descent.FrameViaStages.frameStages_at_15

end FormalRV.Descent.FrameViaStages
