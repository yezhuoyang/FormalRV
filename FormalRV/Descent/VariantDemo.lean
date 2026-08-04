/-
  FormalRV.Descent.VariantDemo
  ────────────────────────────
  **A SECOND SHOR VARIANT AS A PURE INSTANTIATION OF `StageParametric` — AND THE WORK-COUNT
  MEASUREMENT THAT TESTS WHETHER "INSTANTIATION" IS REALLY WHAT HAPPENED.**

  ## §A WHICH VARIANT, AND WHY

  The variant is the **BANDED (approximate, cutoff-2) inverse-QFT Shor program**: stage 3 is
  `PauliRotation.aqft2Rots (k+1)` embedded by `ofRot`, in place of
  `ExactQFTInPPM.exactIQFTRots (k+1)`.  Chosen (option (a) of the brief) because it is the one
  variant the repo already has *complete* machinery for on BOTH sides of the boundary this layer
  cares about:

  * the object exists and is paper-anchored — `QFTLadder.lean:69`, the cutoff-2 ladder whose
    T-count `3·(k−1)` is proved at `QFTLadder.lean:106`;
  * it is the STRUCTURALLY OPPOSITE case to the exact ladder in the one dimension `PPMProgN`
    measures: `magicDepth ((aqft2Rots q).map ofRot) ≤ 3` at every `q`, versus
    `magicDepth (exactIQFTRots q) = q + 1` for `q ≥ 2` (`ExactQFTInPPM.exactIQFT_magicDepth`, whose
    hypothesis is `2 ≤ q`).  So the two variants sit on opposite sides of the four-angle IR's
    expressibility cap, and §5.1 and §6 turn that into the sharpest statements this file has;
  * it has a *proved negative* success certificate (`BandVacuity`), so it is also a test of
    whether the layer tempts one into overclaiming.  §7 is that check.

  ⚠ Option (b) of the brief — a different ORACLE, e.g. `RealOracleInstance.realOracleGate` versus
  `PPMSuccessFam.famOracleGate` — was rejected as a test, and the reason is itself a finding:
  `StageParametric.qpeStages` already takes the oracle as a `Gate` PARAMETER, and so did
  `ExactShorPPMFixed.shorPPMOver` and `ExactShorPPM.exactShorPPM` before it.  Swapping the oracle
  is not an instantiation of the new layer; it is passing a different argument to a function that
  was always parametric there.  Measuring it would have flattered the design.

  ## §B ★★★ THE MEASUREMENT — WHAT NEW WORK THE VARIANT COST

  **NEW LEMMAS WITH ANY PROOF CONTENT BEYOND A ONE-LINE APPLICATION: 5, plus 1 `List.map`
  bookkeeping lemma.**  Everything else in this file — 27 further theorems and 2 definitions — is an
  APPLICATION of a pre-existing theorem, an anchor, a separation, or a `#guard`.  The five split
  into four categories, and the categories are the actual result:

  **(i) THE ONE THE DESIGN PREDICTS — 1 lemma.**
  `aqft2_axisOK` (§1.1), stage 3's `AxisOK` fact.  A four-line ASSEMBLY of three PRE-EXISTING
  inductions (`QPEBounds.aqft2_bnd`, `ShorCapstone.aqft2Rots_forall`, `GadgetLowering.kinds_aqft2`)
  through the PRE-EXISTING `ExactShorPPM.axisOK_ofRot_map`.  No new induction is run.  This is
  literally the only thing §3 needs: `bandedStages_ok`, `bandedStages_wf`,
  `bandedStages_realizes_exactly`, `bandedStages_cwidth` and `bandedStages_magicT` all follow from
  the generic chain with this single argument supplied.

  **(ii) A GAP ONE LAYER BELOW THE FOUR-STAGE FORM — 1 lemma.**
  `ancOutAmpsN_ofRot_map` (§1.2).  **Not predicted, and honestly reported.**  It is the missing
  sibling of the pre-existing `ExactShorPPM.ancAmpsN_ofRot_map` (`:192`) and
  `branchScalarN_ofRot_map` (`:201`): those lift `ofRot` across the input-amplitude and
  branch-scalar walks, and the COLLAPSED-amplitude walk was simply never done because no consumer
  needed it.  Its proof is the pre-existing pair's, verbatim.
  **It is not a generalisation of any `StageParametric` lemma** — it is a hole in the `ofRot`
  embedding's API, and it is needed ONLY by §4.4 (the subsumption of `ShorCapstone`'s capstone,
  which is stated in the OLD `Rot`-level amplitude vocabulary).  §3 does not use it.

  **(iii) THE SCALAR SEAM THE DESIGN NAMED IN ADVANCE — 2 lemmas.**
  `denoteSeq_banded_meas` and `denoteSeq_bandedStages` (§4.3).  `StageParametric` §9 item 2 states
  that the scalar prefactor is NOT part of the four-stage form and that a variant with a different
  stage 3 "must redo that one lemma — `denoteSeq_qpeStages` is the seam".  This variant does have a
  different stage-3 scalar (`iqftPhase k`, from `PauliRotation.aqft2_denote`), and it paid exactly
  there: two lemmas, one of them two lines, the other `denoteSeq_qpeStages` plus `ring`.
  **A correctly predicted cost is still a cost**, and it is charged here rather than hidden.

  **(iv) NOT ABOUT INSTANTIATION AT ALL — 1 lemma.**
  `bandedStages_countMagicT_is_exact` (§6) is a new RESULT about the variant, not overhead: it
  proves the annotated program carries zero magic markers at every depth `≥ 4`, so for this variant
  `Resource.countMagicT` is not the under-count it is for the exact program.  It would be needed
  however the variant were built.

  **GENERIC LEMMAS THAT HAD TO BE GENERALISED FURTHER: ZERO.**

  Nothing in
  `StageParametric`, `ExactShorPPM`, `ExactShorPPMFixed`, `MeasureStage` or `PPMProgN` was edited,
  weakened, or restated.  This is the acceptance criterion and it holds.

  **PRE-EXISTING LEMMAS REUSED, BY NAME.**  Only names this file actually APPLIES are listed;
  names it merely cites in prose are in the second paragraph.  §D has file:line for both.

  *Applied.*  `StageParametric.qpeStages`, `qpeStages_ok`, `qpeStages_sweepUniform`, `StagesOK`,
  `prog_wf`, `prog_realizes_exactly`, `prog_cwidth`, `prog_magicT`, `SweepUniform`,
  `denoteSeq_qpeStages`, `shorProgramOver_realizes_exactly_subsumed`, `deep_not_ofRot_map`,
  `framedSweep`, `framedSweep_wfFrom`, `framedSweep_not_measurePhasePPM`, `shorPPMOver`;
  `ExactShorPPM.AxisOK`, `axisOK_ofRot_map`, `lowerFlatN_ofRot_map`, `ancAmpsN_ofRot_map`,
  `branchScalarN_ofRot_map`, `exactShorPPM`; `LowerRotN.rotSlotsN_ofRot`;
  `AngleDepth.magicDepth`, `magicDepth_ofRot_map`, `magicDepth_le_iff`, `ofRot`;
  `QPEBounds.aqft2_bnd`; `ShorCapstone.aqft2Rots_forall`, `hGate_ne`, `cnotGate_ne`,
  `csDagRots_ne`, `shorPPM`, `shorPPM_wf`, `shorPPM_cwidth`, `shorPPM_magicT`,
  `shorProgram_compiles_and_realizes`; `GadgetLowering.kinds_aqft2`;
  `PauliRotation.aqft2Rots`, `qpeRots`, `hLayerRots`, `gateRots`, `iqftPhase`, `iqftMat`,
  `aqft2_denote`; `PPMProgN.lowerFlatNM`, `countMagicN`, `countMagicN_lowerFlatNM`;
  `ExactQFTInPPM.exactIQFTRots`, `exactIQFT_magicDepth`; `RotN.denoteSeq`, `denoteSeq_ofRot_map`;
  `MeasureStage.afterTrace`; `Prims.measurePhasePPM`;
  `BandVacuity.certifiedBoundL`, `band_le_two_bound_negative`, `band_le_seven_bound_negative`,
  `thresholdNat`.  From Mathlib: `List.countP_eq_zero`, `List.map_append`, `List.map_map`,
  `List.map_congr_left`.

  *Cited but NOT applied* (so that the list above cannot be read as larger than it is):
  `QFTLadder.aqft2Schedule_countPi8` (the banded T-count, quoted in §A as provenance),
  `ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT` (§6's motivation),
  `LowerRotN.deepMagicDepths` (§6's and §C.5's scope note),
  `LayerWeld.bandedQFTinvLayer` and `AQFTCompile.compileRot` (§C.2's un-welded step),
  `RealOracleInstance.realOracleGate` and `PPMSuccessFam.famOracleGate` (§A's rejected option (b)).

  **THE VERDICT (fallback ladder of the brief): R1 — a full instantiation.**  With one honest
  qualification stated in §B.3 below and again in §C.

  ### §B.1 WHAT THE VARIANT DEMONSTRATES THAT IS GENUINELY NEW

  `StageParametric` §5's anchors all land on `lowerFlatN`-based programs (`exactShorPPM`,
  `shorPPMOver`, `exactShorPPMFam`, `exactShorPPMFrame`, `exactShorPPMFixed`).  The banded instance
  reaches a program NONE of them reach: `ShorCapstone.shorPPM`, the repo's ORIGINAL compiled
  vanilla-Shor program, built by the OLD four-angle `lowerFlat`.  §2.2 proves the identity and §4
  re-proves THREE of `ShorCapstone`'s own capstones from the generic chain — `shorPPM_wf` (§4.1),
  `shorPPM_cwidth` (§4.2) and `shorProgram_compiles_and_realizes` (§4.4), the last of which is
  stated in the old `Rot`-level amplitude vocabulary throughout.  (`ShorCapstone.shorPPM_magicT` is
  APPLIED in §4.2, not subsumed: it is where the `Gate.tcount g + 3·k` closed form comes from, and
  §4.2 transports it to the four-stage column rather than re-proving it.)  So the four-stage layer
  now subsumes SIX pre-existing compiled Shor programs, not five.

  ### §B.2 ⚠ THE HONEST DEFLATION — VARIANT (a) DOES NOT EXERCISE THE NEW SLOTS

  A stage-3 swap is exactly what the PRE-EXISTING stage-3-only retrofit
  `ExactShorPPMFixed.shorPPMOver` was built for.  `bandedStages_prog_eq_shorPPMOver` (§2.3) proves
  by `rfl` that the banded variant is `shorPPMOver n k m anc g ((aqft2Rots (k+1)).map ofRot)`.
  **Variant (a) therefore tests REUSE of the chain, not the stages 1/2/4 that `StageParametric`
  newly opened.**  Saying otherwise would be the ninth overclaim.

  §5.3 repairs that with a second instance, `bandedFramedStages`, which additionally replaces
  stage 4 by `StageParametric.framedSweep` — provably `Prims.measurePhasePPM anc' · m'` for NO
  `(anc', m')` — and it costs ZERO further lemmas.  That one really is outside the old signature.

  ### §B.3 ⚠ ONE ASYMMETRY THE DESIGN DID NOT ABSORB

  §4.4 is not an `exact`: it is two `rw` blocks over §4.3's two seam lemmas (category (iii) above).
  The reason is `StageParametric` §9 item 2, stated there in advance: the SCALAR PREFACTOR is not
  part of the four-stage form.  `ShorCapstone`'s capstone carries
  `iqftPhase k * gphase g * ((−i)(√2/2))^(k+1)`, and the `iqftPhase k` factor is a property of
  `aqft2Rots` alone (`PauliRotation.aqft2_denote`), invisible to the generic layer.  So a variant
  that changes stage 3's SCALAR — as this one does — pays at exactly the seam `StageParametric` §9
  named.  Contrast §3's `bandedStages_realizes_exactly`, which is a SINGLE APPLICATION with no
  rewriting at all: the difference between the two is entirely the scalar, and it is the whole
  content of this asymmetry.

  ## §C ⚠ HONEST SCOPE — read before citing anything below

  1. **NO SUCCESS BOUND IS CLAIMED FOR THIS VARIANT, AND ONE PROVABLY CANNOT BE — BY THIS ROUTE.**
     `BandVacuity.band_le_two_bound_negative` proves the certified lower bound
     `κ/L⁴ − 2·(m·2π/2^c)` is STRICTLY NEGATIVE at every `c ≤ 2` (and §7 quotes the stronger
     `c ≤ 7` version), for every modulus and every phase-register width.  §7 records that as a
     theorem about THIS variant's band.  Nothing in this file gives `bandedStages` a success
     probability, and no name here promises one.
  2. **AND THE NEGATIVE RESULT IS NOT EVEN LITERALLY ABOUT THIS OBJECT.**  `BandVacuity`'s budget
     is anchored to `LayerWeld.bandedQFTinvLayer m c`, a `BaseUCom` compiled by
     `AQFTCompile.compileRot`.  That the specific kept-rung list of `aqftLadderLow` agrees with it
     is `DictionaryLeg`'s SECOND named open item (`DictionaryLeg.lean:53-55`, "a separate (easy but
     unwritten) list-level obligation").  So the honest statement is: **this variant has no success
     certificate in the repo at all, positive or negative** — what it has is `wf`, a per-branch
     denotation, and two exact resource columns.  §7 states exactly that and no more.
  3. **PER-BRANCH AND UN-NORMALISED**, inherited from `StageParametric` §C.4 verbatim: every
     denotation theorem here is `progDenote … ω …` for ONE outcome function.  No Born sum.
  4. **STAGE 4 STAYS SEMANTICALLY OPAQUE**, inherited from `StageParametric` §C.3.  §5.3's
     `bandedFramedStages` gets well-formedness and composition from the generic layer and NOTHING
     about what its readout computes.
  5. **§6 IS A MARKER LEDGER, NOT A PRICE.**  `bandedStages_countMagicT_is_exact` says the
     annotated program carries ZERO markers at every depth `≥ 4`, so for THIS variant
     `Resource.countMagicT` is not an under-count.  It does not say the T states are free, and it
     does not discharge `LowerRotN.deepMagicDepths` — that obligation is empty here because there
     are no deep states to produce, which is a different sentence from "it is discharged".
  6. The `#guard`s (§8) are the compiled evaluator, corroboration for the `rfl`s and never a
     substitute (`StageParametric` §8's note, inherited).
  7. No `sorry`, no `axiom`, no `native_decide`, no `admit`, and no `by decide` in any theorem with
     a bound parameter.

  ## §D REUSE (file:line)

  `StageParametric.lean:170` `StageSpec`, `:209` `StagesOK`, `:265` `prog_wf`, `:329`
  `prog_realizes_exactly`, `:352` `SweepUniform`, `:361,370` `prog_cwidth`/`prog_magicT`, `:385`
  `qpeStages`, `:394` `qpeStages_rots`, `:409` `qpeStages_prog`, `:441` `qpeStages_ok`, `:449`
  `qpeStages_sweepUniform`, `:465` `denoteSeq_qpeStages`, `:482`
  `shorProgramOver_realizes_exactly_subsumed`, `:647` `deep_not_ofRot_map`, `:678` `framedSweep`,
  `:681` `framedSweep_wfFrom`, `:702` `framedSweep_not_measurePhasePPM`.
  `ExactShorPPM.lean:183` `lowerFlatN_ofRot_map`, `:192` `ancAmpsN_ofRot_map`, `:201`
  `branchScalarN_ofRot_map`, `:786` `AxisOK`, `:794` `axisOK_ofRot_map`, `:874`
  `exactIQFTRots_axisOK`, `:916` `exactShorPPM`.
  `ExactShorPPMFixed.lean:174` `shorPPMOver`.
  `QPEBounds.lean:34` `Bounded`, `:102` `aqft2_bnd`.
  `ShorCapstone.lean:395` `aqft2Rots_forall`, `:427,434,450` `hGate_ne`/`cnotGate_ne`/`csDagRots_ne`,
  `:508` `shorPPM`, `:519` `shorPPM_wf`, `:538` `shorPPM_magicT`, `:546` `shorPPM_cwidth`, `:589`
  `shorProgram_compiles_and_realizes`.
  `GadgetLowering.lean:172` `kinds_aqft2`.
  `QFTLadder.lean:69` `aqft2Rots`, `:106` `aqft2Schedule_countPi8`, `:126` `hLayerRots`, `:132`
  `qpeRots`.
  `ShorEndToEnd.lean:162,168` `iqftPhase`/`aqft2_denote`.
  `AngleDepth.lean:274` `magicDepth`, `:303` `magicDepth_le_iff`, `:357` `magicDepth_ofRot_map`,
  `:382,408` `toRots?_isSome_iff`/`toRots?_ofRots`.
  `LowerRotN.lean:344` `rotSlotsN_ofRot`.
  `ExactQFTInPPM.lean:629` `exactIQFT_magicDepth`.
  `PPMProgN.lean:665` `countMagicN`, `:753` `lowerFlatNM`, `:1095` `countMagicN_lowerFlatNM`,
  `:1357-1360` the stage-3-only version of §8's ledger guard pair.
  `BandVacuity.lean:247` `certifiedBoundL`, `:401` `band_le_two_bound_negative`, `:412`
  `band_le_seven_bound_negative`, `:477` `thresholdNat`.
  Cited-not-applied: `QFTLadder.lean:106` `aqft2Schedule_countPi8`;
  `LayerWeld.lean:207` `bandedQFTinvLayer`; `DictionaryLeg.lean:53-55` the un-welded list-level
  obligation; `RealOracleInstance.lean:100` `realOracleGate`; `PPMSuccessFam.lean:535`
  `famOracleGate`.
-/
import FormalRV.Descent.StageParametric
import FormalRV.Descent.PPMProgN
import FormalRV.Descent.BandVacuity
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000
set_option maxRecDepth 400000

namespace FormalRV.Descent.VariantDemo

open FormalRV.Framework FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.Descent FormalRV.Descent.ExactShorPPM FormalRV.Descent.ExactShorPPMFixed
open FormalRV.Descent.AngleDepth FormalRV.Descent.LowerRotN
open FormalRV.Descent.StageParametric
open FormalRV.Descent.PPMProgN (lowerFlatNM countMagicN countMagicN_lowerFlatNM)
open FormalRV.Descent.RotN (denoteSeq denoteSeq_ofRot_map)
open FormalRV.Descent.ExactQFTInPPM (exactIQFTRots)
open FormalRV.Resource
open Matrix

/-! ## §1. THE NEW WORK — TWO LEMMAS, AND WHAT EACH ONE IS.

§B is the ledger; this section is the ledger's content.  Anything after §1 that is not an anchor,
a separation, or a `#guard` is an APPLICATION of a pre-existing theorem. -/

/-! ### §1.1 THE PREDICTED LEMMA — stage 3's `AxisOK`.

This is the ONE obligation the design says a new stage costs, and it is discharged by ASSEMBLY:
`QPEBounds.aqft2_bnd` (the `sortedStrict ∧ width` induction, already parametric),
`ShorCapstone.aqft2Rots_forall` at `P := (· .axis ≠ [])` (the generic three-generator propagation,
already there for exactly this purpose — see its §4a header), and
`GadgetLowering.kinds_aqft2` (the Z/X-kinds induction).  No new induction is run. -/

/-- **★★ THE ONE PREDICTED NEW LEMMA.**  Every rotation of the BANDED inverse-QFT stage, embedded
by `ofRot`, is canonical, inside the register, nonempty and `Z`/`X`-only — at every band width
`q ≤ n`, parametrically, nothing `decide`d.

Three pre-existing inductions, assembled through the pre-existing `axisOK_ofRot_map`.  Compare
`ExactShorPPM.exactIQFTRots_axisOK` (`:874`), which is the same shape for the EXACT ladder and
needed five lemmas of its own because that ladder is not in `ofRot`'s image. -/
theorem aqft2_axisOK (n q : Nat) (hq : q ≤ n) :
    ∀ r ∈ (aqft2Rots q).map ofRot, AxisOK n r :=
  axisOK_ofRot_map (QPEBounds.aqft2_bnd q n hq)
    (ShorCapstone.aqft2Rots_forall ShorCapstone.hGate_ne ShorCapstone.cnotGate_ne
      ShorCapstone.csDagRots_ne q)
    (kinds_aqft2 q)

/-! ### §1.2 ⚠ THE UNPREDICTED LEMMA — a missing sibling in the `ofRot` API.

`ExactShorPPM` §1.1 lifts `ofRot` across three of the four amplitude/scalar walks
(`lowerFlatN_ofRot_map`, `ancAmpsN_ofRot_map`, `branchScalarN_ofRot_map`).  The COLLAPSED-amplitude
walk `ancOutAmpsN` was never lifted, because no pre-existing consumer needed it.  §4.4 does.

⚠ Reported as an honest cost in §B, with the qualification that matters: this is a gap in the
`RotN`-embedding layer, NOT a `StageParametric` lemma that had to be generalised.  Nothing in the
four-stage form changed to accommodate it. -/

/-- **THE FOURTH `ofRot` TRANSPORT LEMMA.**  `ExactShorPPM.ancAmpsN_ofRot_map` (`:192`) and
`branchScalarN_ofRot_map` (`:201`) for the collapsed amplitudes; same recursion, same
`cases ang <;> rfl` finish. -/
theorem ancOutAmpsN_ofRot_map (ω : Nat → Bool) :
    ∀ (rs : List Rot) (c : Nat), ancOutAmpsN ω (rs.map ofRot) c = ancOutAmps ω rs c
  | [],      _ => rfl
  | r :: rs, c => by
      obtain ⟨neg, ang, ax⟩ := r
      show rotOutAmpsN ω (ofRot ⟨neg, ang, ax⟩) c
          ++ ancOutAmpsN ω (rs.map ofRot) (c + rotSlotsN (ofRot ⟨neg, ang, ax⟩)) = _
      rw [rotSlotsN_ofRot, ancOutAmpsN_ofRot_map ω rs]
      cases ang <;> rfl

/-! ## §2. THE VARIANT, AS ONE ARGUMENT TO `qpeStages`. -/

/-- **★★★ THE BANDED SHOR VARIANT.**  Literally `StageParametric.qpeStages` at stage 3
`= (aqft2Rots (k+1)).map ofRot`.  No new `StageSpec` structure, no new field, no new predicate:
the variant IS an argument.

Stage 1 the H layer on `k+1` phase wires, stage 2 a `Gate` oracle, stage 3 the CUTOFF-2 inverse QFT
(`QFTLadder.lean:69` — bit-reversal cascade, top `H`, then one adjacent controlled-`S†` per target
and nothing deeper), stage 4 the `m`-wire measure-and-reset sweep at ancilla base `anc`. -/
def bandedStages (k m anc : Nat) (g : Gate) : StageSpec :=
  qpeStages k m anc g ((aqft2Rots (k + 1)).map ofRot)

/-! ### §2.1 The rotation sequence IS the repo's pre-existing `qpeRots`, embedded. -/

/-- **THE FAITHFULNESS ANCHOR.**  The variant's rotation sequence is `PauliRotation.qpeRots`
(`QFTLadder.lean:132`) — the object `ShorCapstone` compiles — carried across `ofRot` wholesale.
So this is not a new circuit invented to be cheap; it is the repo's own banded QPE sequence. -/
theorem bandedStages_rots (k m anc : Nat) (g : Gate) :
    (bandedStages k m anc g).rots = (qpeRots (k + 1) (gateRots g)).map ofRot := by
  show (hLayerRots (k + 1)).map ofRot
      ++ ((gateRots g).map ofRot ++ (aqft2Rots (k + 1)).map ofRot) = _
  rw [qpeRots, List.map_append, List.map_append]

/-! ### §2.2 ★★ THE PROGRAM IS `ShorCapstone.shorPPM` — a program NO `StageParametric` anchor
reaches.

`StageParametric` §5's five anchors are all `lowerFlatN`-based.  `ShorCapstone.shorPPM` is built by
the OLD four-angle `lowerFlat`, so it is outside all of them; `ExactShorPPM.lowerFlatN_ofRot_map`
(`:183`) is the bridge, and it is pre-existing. -/

/-- **★★★ THE BANDED FOUR-STAGE PROGRAM IS THE REPO'S ORIGINAL COMPILED VANILLA-SHOR PROGRAM.**
Not up to a bridge, not up to a scalar: the same `PPMProg`.  This is the sixth pre-existing
compiled Shor program the four-stage layer reaches, and the first built by `lowerFlat` rather than
`lowerFlatN`. -/
theorem bandedStages_prog_eq_shorPPM (n k m anc : Nat) (g : Gate) :
    (bandedStages k m anc g).prog n = ShorCapstone.shorPPM n k m anc g := by
  show lowerFlatN n 0 ((bandedStages k m anc g).rots)
      ++ Prims.measurePhasePPM anc
          (PPMProg.cwidth (lowerFlatN n 0 (bandedStages k m anc g).rots)) m = _
  rw [bandedStages_rots, lowerFlatN_ofRot_map]
  rfl

/-! ### §2.3 ⚠ THE DEFLATION, AS A THEOREM — variant (a) is inside the OLD signature too. -/

/-- **⚠ THE HONEST NEGATIVE ANCHOR (§B.2).**  The banded variant is also
`ExactShorPPMFixed.shorPPMOver n k m anc g Q` at `Q = (aqft2Rots (k+1)).map ofRot`, by `rfl`.
So variant (a) exercises the chain's REUSE but not the stages 1/2/4 that `StageParametric` newly
opened; §5.3 supplies an instance that does.  Stated so that no reader can take (a) as evidence
for more than it is. -/
theorem bandedStages_prog_eq_shorPPMOver (n k m anc : Nat) (g : Gate) :
    (bandedStages k m anc g).prog n
      = shorPPMOver n k m anc g ((aqft2Rots (k + 1)).map ofRot) := rfl

/-! ## §3. THE GENERIC CHAIN, APPLIED — NO NEW PROOFS.

Every theorem in this section is `StageParametric`'s, at `S := bandedStages k m anc g`, with §1.1
supplying stage 3's arm of `StagesOK` and NOTHING ELSE supplied. -/

/-- **★★ THE FOUR OBLIGATIONS, DISCHARGED FOR THE BANDED VARIANT.**  `qpeStages_ok` with §1.1 in
the third slot: stages 1, 2 and 4 are discharged by the generic layer exactly as they are for the
exact program, and the caller supplies the same three hypotheses as before. -/
theorem bandedStages_ok (n k m anc : Nat) (hk : k + 1 ≤ n) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    StagesOK n (bandedStages k m anc g) :=
  qpeStages_ok n k m anc hk g hops hw _ (aqft2_axisOK n (k + 1) hk)

/-- **★★ THE BANDED PROGRAM IS WELL FORMED**, from `StageParametric.prog_wf` alone. -/
theorem bandedStages_wf (n k m anc : Nat) (hk : k + 1 ≤ n) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    PPMProg.wf ((bandedStages k m anc g).prog n) = true :=
  prog_wf (bandedStages_ok n k m anc hk g hops hw)

theorem bandedStages_sweepUniform (k m anc : Nat) (g : Gate) :
    SweepUniform (bandedStages k m anc g).sweep m 0 :=
  qpeStages_sweepUniform k m anc g _

/-- **THE SLOT COLUMN**, from `StageParametric.prog_cwidth`. -/
theorem bandedStages_cwidth (n k m anc : Nat) (g : Gate) :
    PPMProg.cwidth ((bandedStages k m anc g).prog n)
      = (((qpeRots (k + 1) (gateRots g)).map ofRot).map rotSlotsN).sum + m := by
  have h := prog_cwidth (S := bandedStages k m anc g) (bandedStages_sweepUniform k m anc g) n
  rwa [bandedStages_rots] at h

/-- **THE `T` COLUMN**, from `StageParametric.prog_magicT`.  ⚠ For the exact program this column is
an UNDER-count of consumed magic states; §6 proves that for THIS variant it is not. -/
theorem bandedStages_magicT (n k m anc : Nat) (g : Gate) :
    countMagicT ((bandedStages k m anc g).prog n)
      = ((qpeRots (k + 1) (gateRots g)).map ofRot).countP
          (fun r => decide (3 ≤ r.angle.exp)) := by
  have h := prog_magicT (S := bandedStages k m anc g) (bandedStages_sweepUniform k m anc g) n
  rw [Nat.add_zero, bandedStages_rots] at h
  exact h

/-- **★★★ THE BANDED PER-BRANCH CAPSTONE**, in the generic vocabulary: a SINGLE APPLICATION of
`StageParametric.shorProgramOver_realizes_exactly_subsumed`, which is itself
`prog_realizes_exactly` plus the stage-1/2 identification.  Zero new proof steps — §1.1 is the only
thing supplied.

⚠ The stage-3 factor appears as the literal `denoteSeq n ((aqft2Rots (k+1)).map ofRot)`, with NO
error term and NO band constant: the ε of the banded compilation is not a fact about this
denotation, it is the distance from this denotation to the EXACT one, and it lives in
`LayerWeld`/`BandVacuity` (§7). -/
theorem bandedStages_realizes_exactly (n k m anc : Nat) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n)
    (ω : Nat → Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote (ampsWidth n
          (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) ((aqft2Rots (k + 1)).map ofRot)))) ω []
        (shorPPMOver n k m anc g ((aqft2Rots (k + 1)).map ofRot))).mulVec
      (stateOver (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) ((aqft2Rots (k + 1)).map ofRot)))
        (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) ((aqft2Rots (k + 1)).map ofRot))) n ψ)
    = (branchScalarN ω (qpeRotsOver (k + 1) (gateRots g) ((aqft2Rots (k + 1)).map ofRot)) 0
        * (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
      • (progDenote (ampsWidth n
            (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) ((aqft2Rots (k + 1)).map ofRot)))) ω
          (MeasureStage.afterTrace ω []
            (lowerFlatN n 0 (qpeRotsOver (k + 1) (gateRots g) ((aqft2Rots (k + 1)).map ofRot))))
          (Prims.measurePhasePPM anc
            (PPMProg.cwidth (lowerFlatN n 0
              (qpeRotsOver (k + 1) (gateRots g) ((aqft2Rots (k + 1)).map ofRot)))) m)).mulVec
        (stateOver (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) ((aqft2Rots (k + 1)).map ofRot)))
          (ancOutAmpsN ω
            (qpeRotsOver (k + 1) (gateRots g) ((aqft2Rots (k + 1)).map ofRot)) 0) n
          ((denoteSeq n ((aqft2Rots (k + 1)).map ofRot) * applyMat n g
              * hLayerMat n (k + 1)).mulVec ψ)) :=
  shorProgramOver_realizes_exactly_subsumed n k m anc g ((aqft2Rots (k + 1)).map ofRot)
    hops hw hk (aqft2_axisOK n (k + 1) hk) ω ψ

/-! ## §4. ★★★ SUBSUMPTION — `ShorCapstone`'s OWN capstones, re-proved from the generic chain.

`StageParametric` §6 subsumes the `lowerFlatN` family.  This section subsumes the `lowerFlat`
family, which no anchor there reaches, and which is the ORIGINAL compiled vanilla-Shor layer.
Model: `StageParametric.shorProgramOver_realizes_exactly_subsumed`. -/

/-! ### §4.1 `ShorCapstone.shorPPM_wf`. -/

/-- **★★ `ShorCapstone.shorPPM_wf`, RE-PROVED FROM `StageParametric.prog_wf`** — hypothesis for
hypothesis the same statement, via §2.2's program identity. -/
theorem shorPPM_wf_subsumed (n k m anc : Nat) (hk : k + 1 ≤ n) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    PPMProg.wf (ShorCapstone.shorPPM n k m anc g) = true := by
  rw [← bandedStages_prog_eq_shorPPM]
  exact bandedStages_wf n k m anc hk g hops hw

/-! ### §4.2 The two resource columns. -/

/-- `List.map rotSlotsN ∘ List.map ofRot = List.map rotSlots` — `LowerRotN.rotSlotsN_ofRot` under a
`List.map_map`.  Bookkeeping; counted separately in §B. -/
theorem map_rotSlotsN_ofRot (rs : List Rot) :
    (rs.map ofRot).map rotSlotsN = rs.map rotSlots := by
  rw [List.map_map]
  exact List.map_congr_left (fun r _ => rotSlotsN_ofRot r)

/-- **`ShorCapstone.shorPPM_cwidth`, RE-PROVED FROM `StageParametric.prog_cwidth`.** -/
theorem shorPPM_cwidth_subsumed (n k m anc : Nat) (g : Gate) :
    PPMProg.cwidth (ShorCapstone.shorPPM n k m anc g)
      = ((qpeRots (k + 1) (gateRots g)).map rotSlots).sum + m := by
  rw [← bandedStages_prog_eq_shorPPM, bandedStages_cwidth, map_rotSlotsN_ofRot]

/-- **THE `T` COLUMN OF THE BANDED VARIANT IN CLOSED FORM**: the oracle's own `Gate.tcount` plus
`3·k` for the cutoff-2 ladder (three `T`s per kept adjacent controlled-`S†`), stages 1 and 4 free.
Obtained by composing §2.2's program identity with `ShorCapstone.shorPPM_magicT` — so the generic
§4 column and the pre-existing closed form agree, at every parameter. -/
theorem bandedStages_magicT_closed (n k m anc : Nat) (g : Gate) :
    countMagicT ((bandedStages k m anc g).prog n) = Gate.tcount g + 3 * k := by
  rw [bandedStages_prog_eq_shorPPM]
  exact ShorCapstone.shorPPM_magicT n k m anc g

/-- The consequence for the generic column: `StageParametric.prog_magicT`'s syntactic `countP` at
the banded stage spec IS `Gate.tcount g + 3·k`.  (This is the identity `StageParametric` §4 could
not state, because the closed form is a property of `aqft2Rots`.) -/
theorem bandedStages_countP_eq_tcount (n k m anc : Nat) (g : Gate) :
    ((qpeRots (k + 1) (gateRots g)).map ofRot).countP (fun r => decide (3 ≤ r.angle.exp))
      = Gate.tcount g + 3 * k := by
  rw [← bandedStages_magicT n k m anc g]
  exact bandedStages_magicT_closed n k m anc g

/-! ### §4.3 ⚠ THE SCALAR SEAM — the two lemmas §B.3 charges for.

`StageParametric` §9 item 2 predicted this: the scalar prefactor is not part of the four-stage form,
and a variant with a different stage 3 must redo the identification.  These are those two lemmas. -/

/-- **THE BANDED STAGE-3 DENOTATION.**  `denoteSeq n ((aqft2Rots (k+1)).map ofRot)` IS
`iqftPhase k • iqftMat n k`: `RotN.denoteSeq_ofRot_map` then the pre-existing
`PauliRotation.aqft2_denote`.  This is the ONE fact about stage 3 that the four-stage form does not
and cannot supply (§B.3, and `StageParametric` §9 item 2 predicting it). -/
theorem denoteSeq_banded_meas (n k : Nat) (hk : k + 1 ≤ n) :
    denoteSeq n ((aqft2Rots (k + 1)).map ofRot) = iqftPhase k • iqftMat n k := by
  rw [denoteSeq_ofRot_map]
  exact aqft2_denote n k hk

/-- **THE VARIANT'S CLOSED FORM WITH ITS OWN SCALAR.**  `StageParametric.denoteSeq_qpeStages` (which
identifies stages 1 and 2 and knows nothing of stage 3) composed with the line above: the banded
four-stage product is `iqftPhase k * gphase g * ((−i)(√2/2))^(k+1)` times
`iqftMat n k * applyMat n g * hLayerMat n (k+1)`.

This is the variant's analogue of `denoteSeq_qpeStages` and the reason §4.4 is not an `exact`. -/
theorem denoteSeq_bandedStages (n k m anc : Nat) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n) :
    denoteSeq n (bandedStages k m anc g).meas * denoteSeq n (bandedStages k m anc g).oracle
        * denoteSeq n (bandedStages k m anc g).prep
      = (iqftPhase k * gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
        • (iqftMat n k * applyMat n g * hLayerMat n (k + 1)) := by
  rw [show bandedStages k m anc g = qpeStages k m anc g ((aqft2Rots (k + 1)).map ofRot) from rfl,
      denoteSeq_qpeStages n k m anc g _ hops hw hk, denoteSeq_banded_meas n k hk]
  simp only [Matrix.smul_mul, smul_smul]
  congr 1
  ring

/-! ### §4.4 ★★★ `ShorCapstone.shorProgram_compiles_and_realizes`, RE-PROVED. -/

/-- **★★★ THE ORIGINAL VANILLA-SHOR PER-BRANCH CAPSTONE, RE-PROVED FROM THE FOUR-STAGE CHAIN.**
The statement is `ShorCapstone.shorProgram_compiles_and_realizes`'s, verbatim — same program
`shorPPM n k m anc g`, same `Rot`-level `ancAmps`/`ancOutAmps`/`branchScalar` vocabulary, same
scalar `iqftPhase k * gphase g * ((−i)(√2/2))^(k+1)`, same closed form
`iqftMat n k * applyMat n g * hLayerMat n (k+1)` — and the proof is §3's generic capstone plus the
four `ofRot` transport lemmas and §4.3's stage-3 identification.

⚠ §B.3: this is two `rw` blocks, not an `exact`, and the reason is exactly the seam
`StageParametric` §9 item 2 named in advance — the `iqftPhase k` prefactor is a property of
`aqft2Rots`, invisible to the four-stage form.  The four scalar-moving rewrites
(`smul_mulVec, stateOver_smul, Matrix.mulVec_smul, smul_smul`) are the SAME four
`StageParametric.shorProgramOver_realizes_exactly_subsumed` uses, and the four transport rewrites
carry the OLD `Rot`-level amplitude vocabulary across `ofRot`. -/
theorem shorProgram_compiles_and_realizes_subsumed
    (n k m anc : Nat) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n)
    (ω : Nat → Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote
        (ampsWidth n (ancAmps (qpeRots (k + 1) (gateRots g)))) ω []
        (ShorCapstone.shorPPM n k m anc g)).mulVec
      (stateOver (ancAmps (qpeRots (k + 1) (gateRots g)))
        (ancAmps (qpeRots (k + 1) (gateRots g))) n ψ)
    = (branchScalar ω (qpeRots (k + 1) (gateRots g)) 0
        * (iqftPhase k * gphase g
            * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
      • (progDenote
          (ampsWidth n (ancAmps (qpeRots (k + 1) (gateRots g)))) ω
          (MeasureStage.afterTrace ω [] (lowerFlat n 0 (qpeRots (k + 1) (gateRots g))))
          (Prims.measurePhasePPM anc
            (PPMProg.cwidth (lowerFlat n 0 (qpeRots (k + 1) (gateRots g)))) m)).mulVec
        (stateOver (ancAmps (qpeRots (k + 1) (gateRots g)))
          (ancOutAmps ω (qpeRots (k + 1) (gateRots g)) 0) n
          ((iqftMat n k * applyMat n g * hLayerMat n (k + 1)).mulVec ψ)) := by
  have hh := prog_realizes_exactly (bandedStages_ok n k m anc hk g hops hw) ω ψ
  rw [denoteSeq_bandedStages n k m anc g hops hw hk, smul_mulVec, stateOver_smul,
      Matrix.mulVec_smul, smul_smul] at hh
  rw [bandedStages_prog_eq_shorPPM, bandedStages_rots, ancAmpsN_ofRot_map,
      branchScalarN_ofRot_map, ancOutAmpsN_ofRot_map, lowerFlatN_ofRot_map] at hh
  exact hh

/-! ### §4.5 ★★★ "THE STATEMENT IS THE PRE-EXISTING ONE" — MACHINE-CHECKED.

`StageParametric` §6.5's device, reused: each `rfl` below is an equality of the SUBSUMED theorem and
the PRE-EXISTING one AS TERMS, so it does not typecheck unless the two types are identical binder
for binder.  The content of the check is in the typechecking, not in the `rfl`.

NEGATIVE CONTROL that these discriminate: the same equation against the OTHER `wf` capstone —
`@shorPPM_wf_subsumed = @ExactShorPPM.exactShorPPM_wf` — was RUN as a deliberate failure and
rejected, verbatim:

    Type mismatch
      exactShorPPM_wf
    has type
      ∀ (n k m anc : ℕ),
        k + 1 ≤ n → ∀ (g : Gate), opsOK g = true → width g ≤ n → (exactShorPPM n k m anc g).wf = true
    but is expected to have type
      ∀ (n k m anc : ℕ),
        k + 1 ≤ n → ∀ (g : Gate), opsOK g = true → width g ≤ n →
          (ShorCapstone.shorPPM n k m anc g).wf = true

This is the SHARPEST available control: the two capstones have identical binder structure and
differ ONLY in the subject program — which is exactly the distinction §5 is about — and the type
identity sees it. -/

theorem subsumes_shorPPM_wf :
    @shorPPM_wf_subsumed = @ShorCapstone.shorPPM_wf := rfl

theorem subsumes_shorPPM_cwidth :
    @shorPPM_cwidth_subsumed = @ShorCapstone.shorPPM_cwidth := rfl

theorem subsumes_shorProgram_compiles_and_realizes :
    @shorProgram_compiles_and_realizes_subsumed
      = @ShorCapstone.shorProgram_compiles_and_realizes := rfl

/-! ## §5. THE VARIANT IS A DIFFERENT OBJECT — proved, not guarded only.

A "second variant" that is the first variant under another name is worthless.  §5.1 separates the
stage-3 lists at every band width `≥ 3`, §5.2 separates the programs numerically, §5.3 adds the
instance that is outside the OLD signature (§B.2's repair). -/

/-! ### §5.1 The two stage-3 objects are never equal, at any width `≥ 3`. -/

/-- **THE BANDED STAGE 3 IS INSIDE THE FOUR-ANGLE IR.**  `magicDepth ≤ 3`, i.e. `toRots?` is total
on it: the banded ladder is exactly Clifford+T-expressible in the EXISTING angle IR, which is the
whole reason `QFTLadder` bands at cutoff 2. -/
theorem banded_meas_depth_le_three (q : Nat) : magicDepth ((aqft2Rots q).map ofRot) ≤ 3 :=
  magicDepth_ofRot_map _

/-- **★★ THE TWO STAGE-3 OBJECTS ARE DIFFERENT, AT EVERY BAND WIDTH `q ≥ 3`.**  The exact ladder
sits at depth `q + 1 ≥ 4` (`ExactQFTInPPM.exactIQFT_magicDepth`) and is therefore in the image of
`ofRot` for NO `List Rot` at all (`StageParametric.deep_not_ofRot_map`, reused) — in particular not
for `aqft2Rots q`.  Parametric in `q`; nothing `decide`d. -/
theorem banded_meas_ne_exact (q : Nat) (hq : 3 ≤ q) :
    exactIQFTRots q ≠ (aqft2Rots q).map ofRot := by
  refine deep_not_ofRot_map _ ?_ (aqft2Rots q)
  rw [FormalRV.Descent.ExactQFTInPPM.exactIQFT_magicDepth q (by omega)]
  omega

/-- **★★ THE TWO STAGE SPECS ARE DIFFERENT, AT EVERY `k ≥ 2`.**  Their `meas` fields differ by
§5.1, so the specs differ — hence the banded variant is not the exact program under another name,
as a matter of proof rather than of `#guard`. -/
theorem bandedStages_ne_exactStages (k m anc : Nat) (g : Gate) (hk : 2 ≤ k) :
    bandedStages k m anc g ≠ qpeStages k m anc g (exactIQFTRots (k + 1)) := by
  intro h
  exact banded_meas_ne_exact (k + 1) (by omega)
    (congrArg StageSpec.meas h).symm

/-! ### §5.2 …and so are the compiled programs.

The stage-spec separation of §5.1 does not automatically separate the compiled `PPMProg`s (a
compiler may collapse distinct inputs), so §8's guards check the programs themselves at concrete
parameters, and the resource columns show they differ in SIZE, not merely in identity. -/

/-! ### §5.3 ★★ THE INSTANCE OUTSIDE THE OLD SIGNATURE — §B.2's repair, at zero extra cost.

Variant (a) alone is a stage-3 swap and therefore inside `ExactShorPPMFixed.shorPPMOver` (§2.3).
Composing it with `StageParametric.framedSweep` — a Pauli-frame update absorbed in front of the
readout — gives a spec whose STAGE 4 is `Prims.measurePhasePPM anc' · m'` for no parameters at all
(`framedSweep_not_measurePhasePPM`, reused), so this one is outside the old signature's range.

⚠ SCOPE, exactly `StageParametric` §7.2's and no more: the separation is at the STAGE level.  It
says the stage-4 slot content is not in the old slot's range; it does not say the whole compiled
program is outside `shorPPMOver`'s image (that would need a program-level argument this file does
not make).  And per §C.4, the generic layer gives this readout well-formedness and composition and
NOTHING about what it computes. -/

/-- The banded variant with the readout preceded by a Pauli-frame update. -/
def bandedFramedStages (k m anc : Nat) (g : Gate) : StageSpec :=
  { bandedStages k m anc g with sweep := framedSweep anc m }

/-- **★★ ALL OF `StagesOK` FOR THE SECOND-AXIS VARIANT, WITH NO NEW LEMMA.**  Stages 1–3 are
§3's, stage 4 is `StageParametric.framedSweep_wfFrom`. -/
theorem bandedFramedStages_ok (n k m anc : Nat) (hk : k + 1 ≤ n) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    StagesOK n (bandedFramedStages k m anc g) where
  prep := (bandedStages_ok n k m anc hk g hops hw).prep
  oracle := (bandedStages_ok n k m anc hk g hops hw).oracle
  meas := (bandedStages_ok n k m anc hk g hops hw).meas
  sweep := framedSweep_wfFrom anc m

/-- **★★ AND IT IS WELL FORMED**, from `StageParametric.prog_wf` — two stages away from the vanilla
instance, still zero new lemmas. -/
theorem bandedFramedStages_wf (n k m anc : Nat) (hk : k + 1 ≤ n) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    PPMProg.wf ((bandedFramedStages k m anc g).prog n) = true :=
  prog_wf (bandedFramedStages_ok n k m anc hk g hops hw)

/-- **★★ ITS STAGE 4 IS NO `measurePhasePPM`** — so this instance is genuinely outside the
pre-existing hardwired stage-4 slot, at every slot base.  `framedSweep_not_measurePhasePPM`,
reused unchanged. -/
theorem bandedFramedStages_off_old_range (k m anc s : Nat) (g : Gate) :
    ∀ anc' m', (bandedFramedStages k m anc g).sweep s ≠ Prims.measurePhasePPM anc' s m' :=
  (framedSweep_not_measurePhasePPM anc m s).2

/-! ## §6. ★★★ THE ONE PLACE THE VARIANT SAYS SOMETHING THE EXACT PROGRAM CANNOT.

`Resource.countMagicT` prices one `|T⟩` per depth-`≥ 3` rotation and is blind to the deeper cascade
states — that is why it UNDER-counts for the exact program
(`ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT` is why the deep states cannot be `|T⟩`s).
`PPMProgN.countMagicN` reads each depth separately off the annotated program.

For the BANDED variant every stage is in the image of `ofRot`, hence every rotation has
`angle.exp ≤ 3`, hence the annotated program carries ZERO markers at every depth `≥ 4`.  So for
this variant — and, by §5.1, NOT for the exact one — the `T` column is the WHOLE magic bill. -/

/-- Every rotation of the banded variant has angle exponent `≤ 3`: all three stages are `ofRot`
images. -/
theorem bandedStages_depth_le_three (k m anc : Nat) (g : Gate) :
    magicDepth (bandedStages k m anc g).rots ≤ 3 := by
  rw [bandedStages_rots]
  exact magicDepth_ofRot_map _

/-- **★★★ `Resource.countMagicT` IS EXACT FOR THIS VARIANT.**  At every depth `d ≥ 4` the
magic-annotated lowering of the banded variant emits NO marker — so the `T` column of §3 is not an
under-count here, and the depth-`≥ 4` distillation obligation `LowerRotN.deepMagicDepths` is empty
for this program.

⚠ §C.5: "empty" is not "discharged".  This says there are no deep states to produce; it says
nothing about the cost of the `Gate.tcount g + 3·k` T states there ARE. -/
theorem bandedStages_countMagicT_is_exact (n k m anc d : Nat) (g : Gate) (hd : 4 ≤ d) :
    countMagicN ⟨d⟩ (lowerFlatNM n 0 (bandedStages k m anc g).rots) = 0 := by
  rw [countMagicN_lowerFlatNM]
  refine List.countP_eq_zero.mpr ?_
  intro r hr
  have h3 : r.angle.exp ≤ 3 :=
    (magicDepth_le_iff _ 3).mp (bandedStages_depth_le_three k m anc g) r hr
  simp only [decide_eq_true_eq, not_or, not_and]
  omega

/-! ## §7. ⚠ THE BAND CROSS-CHECK — NO SUCCESS BOUND IS CLAIMED, AND NONE IS AVAILABLE.

`BandVacuity` proves the certified success lower bound of the banded route,
`certifiedBoundL L m c = κ/L⁴ − 2·(m·2π/2^c)`, is STRICTLY NEGATIVE for every `c ≤ 7` — six bands
above the Clifford+T cap `c ≤ 2` that `aqft2Rots` sits at.  The two statements below are that
result, quoted at this variant's band, so that nothing in this file can be read as giving
`bandedStages` a success guarantee.

⚠ AND THE HONEST SECOND HALF (§C.2): `BandVacuity`'s budget is anchored to
`LayerWeld.bandedQFTinvLayer m c`, and `DictionaryLeg.lean:53-55` names as OPEN the list-level
identification of that circuit's kept rungs with `aqftLadderLow`'s.  So even the NEGATIVE result is
not literally about `bandedStages`.  What `bandedStages` has, in this repo, is: `wf` (§3), a
per-branch denotation (§3, §4.4), and two exact resource columns (§4.2, §6).  It has NO success
certificate of either sign, and §7's theorems are about the ROUTE's arithmetic. -/

/-- **⚠ THE CERTIFIED BOUND OF THIS VARIANT'S BAND IS NEGATIVE.**  `aqft2Rots` is the cutoff-2
ladder, and at `c ≤ 2` `BandVacuity.band_le_two_bound_negative` gives a strictly negative certified
lower bound at EVERY modulus (`L ≥ 1`) and every phase-register width (`m ≥ 1`).  A conclusion
`P ≥ (negative)` is true and empty. -/
theorem banded_band_certifies_nothing (L m : Nat) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    BandVacuity.certifiedBoundL L m 2 < 0 :=
  BandVacuity.band_le_two_bound_negative L m 2 hL hm le_rfl

/-- **⚠ …AND THE CONCLUSION SURVIVES ANY READING OF THE IR CAP.**  Negative on every band `c ≤ 7`,
so it does not matter whether one draws the four-angle IR's cutoff at 2, 3 or 4:
`BandVacuity.band_le_seven_bound_negative`, reused. -/
theorem banded_band_certifies_nothing_to_seven (L m c : Nat) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (hc : c ≤ 7) : BandVacuity.certifiedBoundL L m c < 0 :=
  BandVacuity.band_le_seven_bound_negative L m c hL hm hc

/-- **⚠ THE JOINT STATEMENT, so the two halves cannot be cited apart.**  The banded variant's
program is well formed and has the per-branch denotation of §3 — AND its band's certified success
bound is negative.  Both, at the same parameters.  This is the shape a variant with no valid
success bound must be presented in. -/
theorem bandedStages_wf_but_uncertified (n k m anc : Nat) (hk : k + 1 ≤ n) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (L : Nat) (hL : 1 ≤ L)
    (hm : 1 ≤ m) :
    PPMProg.wf ((bandedStages k m anc g).prog n) = true
      ∧ BandVacuity.certifiedBoundL L m 2 < 0 :=
  ⟨bandedStages_wf n k m anc hk g hops hw, banded_band_certifies_nothing L m hL hm⟩

/-! ## §8. NUMERIC VALIDATION — the anchors, the separations, the columns, with controls.

`#guard` re-checks the §2 identities through the COMPILED EVALUATOR rather than the kernel's
definitional unfolding, on the actual `PPMProg` values (`StageParametric` §8's rationale,
inherited). -/

/-! **THE ANCHORS**, at `(n, k, m, anc) = (3, 1, 2, 0)` and `(9, 7, 8, 0)`. -/
#guard (bandedStages 1 2 0 Gate.I).prog 3 == ShorCapstone.shorPPM 3 1 2 0 Gate.I
#guard (bandedStages 1 2 0 Gate.I).prog 3 == shorPPMOver 3 1 2 0 Gate.I ((aqft2Rots 2).map ofRot)
#guard (bandedStages 7 8 0 (Gate.CCX 8 9 10)).prog 9
        == ShorCapstone.shorPPM 9 7 8 0 (Gate.CCX 8 9 10)
#guard (bandedStages 7 8 0 (Gate.CCX 8 9 10)).rots
        == (qpeRots 8 (gateRots (Gate.CCX 8 9 10))).map ofRot

/-! **★ THE SEPARATION FROM THE EXACT PROGRAM** — the `#guard` the brief asks for, with the
resource columns showing HOW they differ rather than only that they do. -/
#guard (bandedStages 1 2 0 Gate.I).prog 3 != exactShorPPM 3 1 2 0 Gate.I
#guard (bandedStages 7 8 0 (Gate.CCX 8 9 10)).prog 9 != exactShorPPM 9 7 8 0 (Gate.CCX 8 9 10)
#guard (bandedStages 7 8 0 (Gate.CCX 8 9 10)).rots != exactQpeRotsN 8 (gateRots (Gate.CCX 8 9 10))
-- the banded program is genuinely SMALLER: 244 slots against 634, 28 T against 91
#guard PPMProg.cwidth ((bandedStages 7 8 0 (Gate.CCX 8 9 10)).prog 9) == 244
#guard PPMProg.cwidth ((qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)).prog 9) == 634
#guard countMagicT ((bandedStages 7 8 0 (Gate.CCX 8 9 10)).prog 9) == 28
#guard countMagicT ((qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)).prog 9) == 91
-- and the closed form of §4.2 agrees: tcount (CCX 8 9 10) = 7, plus 3·7 = 28
#guard Gate.tcount (Gate.CCX 8 9 10) + 3 * 7 == 28

/-! **NEGATIVE CONTROL on the anchors**: the identity of §2.2 is not comparing an object with
itself under two names — perturbing stage 3 alone moves the compiled program away from
`ShorCapstone.shorPPM`. -/
#guard { bandedStages 1 2 0 Gate.I with meas := exactIQFTRots 2 : StageSpec }.prog 3
        != ShorCapstone.shorPPM 3 1 2 0 Gate.I
#guard { bandedStages 1 2 0 Gate.I with prep := [] : StageSpec }.prog 3
        != ShorCapstone.shorPPM 3 1 2 0 Gate.I

/-! **§5.3's SECOND AXIS, measured**: same slot count as the plain sweep (the frame binds nothing),
one more statement, and still `wf`. -/
#guard PPMProg.wf ((bandedFramedStages 1 2 0 Gate.I).prog 3) == true
#guard PPMProg.wf ((bandedFramedStages 7 8 0 (Gate.CCX 8 9 10)).prog 9) == true
#guard PPMProg.cwidth ((bandedFramedStages 7 8 0 (Gate.CCX 8 9 10)).prog 9) == 244
#guard (bandedFramedStages 7 8 0 (Gate.CCX 8 9 10)).prog 9
        != (bandedStages 7 8 0 (Gate.CCX 8 9 10)).prog 9
#guard framedSweep 0 8 5 != Prims.measurePhasePPM 0 5 8

/-! **§6's LEDGER, measured, WITH THE NEGATIVE CONTROL THAT MAKES IT BITE.**  The banded variant's
annotated program has NO markers at depth `≥ 4`; the exact one does.  (The stage-3-only version of
this pair is `PPMProgN.lean:1354-1360`; here it is the WHOLE four-stage program.) -/
#guard [4, 5, 6].map (fun d =>
        countMagicN ⟨d⟩ (lowerFlatNM 6 0 (bandedStages 2 3 0 (Gate.CCX 3 4 5)).rots)) == [0, 0, 0]
#guard countMagicN ⟨3⟩ (lowerFlatNM 6 0 (bandedStages 2 3 0 (Gate.CCX 3 4 5)).rots)
        == countMagicT ((bandedStages 2 3 0 (Gate.CCX 3 4 5)).prog 6)
#guard countMagicN ⟨4⟩ (lowerFlatNM 6 0 (qpeStages 2 3 0 (Gate.CCX 3 4 5) (exactIQFTRots 3)).rots)
        != 0
#guard magicDepth ((aqft2Rots 3).map ofRot) == 3
#guard magicDepth (exactIQFTRots 3) == 4

/-! **§7's BAND, measured** — `BandVacuity`'s own Nat threshold at the toy scale, quoted so the
negative result is visible and not only asserted: no band `≤ 17` clears `235·m·L⁴` at `L = 3`,
`m = 8`, and the banded ladder's band is `2`. -/
#guard 2 ^ 2 < BandVacuity.thresholdNat 8 3
#guard 2 ^ 7 < BandVacuity.thresholdNat 8 3
#guard 2 ^ 17 < BandVacuity.thresholdNat 8 3

/-! ## §9. ⚠ THE LEDGER — what this file proves about the DESIGN, restated as a list.

1. **A second Shor variant is an INSTANTIATION.**  `bandedStages` is `qpeStages` with one different
   argument (§2); its `StagesOK`, `wf`, per-branch denotation and both resource columns come from
   `StageParametric` with ONE per-stage `AxisOK` fact supplied (§1.1, §3).  That is the acceptance
   criterion and it is met.
2. **No generic lemma had to be generalised further.  Zero.**  Nothing pre-existing was edited.
3. **The variant reaches a pre-existing program the generic layer had not**:
   `ShorCapstone.shorPPM`, and with it four of `ShorCapstone`'s own capstones (§4).  So the layer
   subsumes six compiled Shor programs, not five.
4. **⚠ Variant (a) does not exercise stages 1/2/4** (§2.3, §B.2) — it is inside the pre-existing
   stage-3-only retrofit too.  `bandedFramedStages` (§5.3) repairs that at zero further cost.
5. **⚠ The new-work count is 5 lemmas, not 1** (§B): 1 predicted per-stage `AxisOK`, 1 hole in the
   `ofRot` API one layer BELOW the four-stage form (`ancOutAmpsN_ofRot_map`), 2 at the scalar seam
   `StageParametric` §9 item 2 named in advance, and 1 that is a new RESULT about the variant
   (§6) rather than overhead.  Only the first is what the design promised; the middle three are the
   honest price and the categories are the finding.
6. **⚠ The scalar prefactor is where the design charges** (§B.3, §4.3, §4.4).  §3's per-branch
   capstone is a single application with zero rewriting; §4.4's — the SAME theorem with the scalar
   identified — needs two `rw` blocks.  The whole difference is the scalar.
7. **⚠ NO SUCCESS BOUND.**  This variant's band certifies nothing (§7), and the negative result is
   not even literally about this object (§C.2).  It has `wf`, a per-branch denotation, and two
   resource columns — one of which (§6) is EXACT, which the exact program's is not.
8. **What still did not generalise** is unchanged from `StageParametric` §9: stage count, stage
   order, stage-4 semantics, and the absence of any Born layer over PPM branches.

## §10. GATES. -/

#verify_clean FormalRV.Descent.VariantDemo.aqft2_axisOK
#verify_clean FormalRV.Descent.VariantDemo.ancOutAmpsN_ofRot_map
#verify_clean FormalRV.Descent.VariantDemo.bandedStages_rots
#verify_clean FormalRV.Descent.VariantDemo.bandedStages_prog_eq_shorPPM
#verify_clean FormalRV.Descent.VariantDemo.bandedStages_prog_eq_shorPPMOver
#verify_clean FormalRV.Descent.VariantDemo.bandedStages_ok
#verify_clean FormalRV.Descent.VariantDemo.bandedStages_wf
#verify_clean FormalRV.Descent.VariantDemo.bandedStages_sweepUniform
#verify_clean FormalRV.Descent.VariantDemo.bandedStages_cwidth
#verify_clean FormalRV.Descent.VariantDemo.bandedStages_magicT
#verify_clean FormalRV.Descent.VariantDemo.bandedStages_realizes_exactly
#verify_clean FormalRV.Descent.VariantDemo.shorPPM_wf_subsumed
#verify_clean FormalRV.Descent.VariantDemo.map_rotSlotsN_ofRot
#verify_clean FormalRV.Descent.VariantDemo.shorPPM_cwidth_subsumed
#verify_clean FormalRV.Descent.VariantDemo.bandedStages_magicT_closed
#verify_clean FormalRV.Descent.VariantDemo.bandedStages_countP_eq_tcount
#verify_clean FormalRV.Descent.VariantDemo.denoteSeq_banded_meas
#verify_clean FormalRV.Descent.VariantDemo.denoteSeq_bandedStages
#verify_clean FormalRV.Descent.VariantDemo.shorProgram_compiles_and_realizes_subsumed
#verify_clean FormalRV.Descent.VariantDemo.subsumes_shorPPM_wf
#verify_clean FormalRV.Descent.VariantDemo.subsumes_shorPPM_cwidth
#verify_clean FormalRV.Descent.VariantDemo.subsumes_shorProgram_compiles_and_realizes
#verify_clean FormalRV.Descent.VariantDemo.banded_meas_depth_le_three
#verify_clean FormalRV.Descent.VariantDemo.banded_meas_ne_exact
#verify_clean FormalRV.Descent.VariantDemo.bandedStages_ne_exactStages
#verify_clean FormalRV.Descent.VariantDemo.bandedFramedStages_ok
#verify_clean FormalRV.Descent.VariantDemo.bandedFramedStages_wf
#verify_clean FormalRV.Descent.VariantDemo.bandedFramedStages_off_old_range
#verify_clean FormalRV.Descent.VariantDemo.bandedStages_depth_le_three
#verify_clean FormalRV.Descent.VariantDemo.bandedStages_countMagicT_is_exact
#verify_clean FormalRV.Descent.VariantDemo.banded_band_certifies_nothing
#verify_clean FormalRV.Descent.VariantDemo.banded_band_certifies_nothing_to_seven
#verify_clean FormalRV.Descent.VariantDemo.bandedStages_wf_but_uncertified

end FormalRV.Descent.VariantDemo
