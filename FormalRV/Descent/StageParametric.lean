/-
  FormalRV.Descent.StageParametric
  ────────────────────────────────
  **EVERY COMPILATION STAGE A PARAMETER — the four-stage form of the compiled Shor/QPE `PPMProg`,
  with all four stages abstract and their side conditions in ONE predicate.**

  ## §A THE PROBLEM THIS FILE SOLVES

  `ExactShorPPM.exactQpeRotsN k oracle = (hLayerRots k).map ofRot ++ (oracle.map ofRot
  ++ exactIQFTRots k)` names `exactIQFTRots` IN ITS DEFINITION.  When stage 3 had to change (the
  bit-reversal repair), the capstone could not be instantiated, and `ExactShorPPMFixed` had to
  RETROFIT `qpeRotsOver` / `shorPPMOver` — abstracting stage 3 and stage 3 only.  Stages 1 (the H
  layer), 2 (the oracle) and 4 (the measure-and-reset sweep) are still hardwired there: stage 1 is
  `(hLayerRots (k+1)).map ofRot` for a `Nat` parameter `k`, stage 2 is `(gateRots g).map ofRot` for a
  `Gate` parameter `g`, and stage 4 is `Prims.measurePhasePPM anc · m`.  The next Shor VARIANT that
  changes any of those three has to repeat the retrofit.

  This file states the chain ONCE with all four stages as parameters, so a variant is an
  INSTANTIATION.

  ## §B WHAT IS HERE

  * §1 `StageSpec` — the four stages as a record: `prep`, `oracle`, `meas` (three `List RotN`) and
    `sweep : Nat → PPMProg` (stage 4, a function of the slot base it is placed at).  `StageSpec.rots`
    is the unitary rotation sequence, `StageSpec.prog n` the compiled `PPMProg`.
  * §2 `StagesOK n S` — the side conditions, ONE predicate, four fields: `AxisOK n` on each of the
    three rotation stages (the model is `ExactShorPPM.AxisOK`) and slot-base-uniform
    well-formedness for stage 4.
  * §3 the chain re-derived over `StageSpec`: `rots_axisOK`, `denoteSeq_rots`, `prog_wf`,
    `prog_then_sweep`, `prog_realizes_exactly`.  Two GENERIC composition lemmas replace the two
    `measurePhasePPM`-specific ones (`wf_append_tail` for `MeasureStage.wf_append_sweep`,
    `progDenote_append_tail_mulVec` for `MeasureStage.progDenote_append_sweep_mulVec`); both are the
    originals' proofs with the sweep left abstract, because both were already generic in the PREFIX
    and their sweep-specific input is exactly one hypothesis (`wfFrom`-uniformity) and nothing at
    all, respectively.
  * §4 the resource columns over an abstract stage 4, gated on a `SweepUniform` side condition.
  * §5 `qpeStages` — the QPE instance, and the `rfl` anchors: `exactQpeRotsN`, `exactShorPPM`,
    `ExactShorPPMFixed.qpeRotsOver` / `shorPPMOver` / `exactShorPPMFixed`,
    `PPMSuccessFam.exactShorPPMFam`, `FixedBridgeProof.exactShorPPMFrame`.
  * §6 **SUBSUMPTION, not a parallel development.**  The pre-existing capstones' EXACT statements
    re-proved from §3: `ExactShorPPMFixed.shorProgramOver_realizes_exactly`,
    `ExactShorPPM.exactShorProgram_compiles_and_realizes_exactly`, and the three `wf` capstones
    (`exactShorPPM_wf`, `PPMSuccessFam.exactShorPPMFam_wf`, `FixedBridgeProof.exactShorPPMFrame_wf`)
    and the two resource columns.  Model: `ExactShorPPMFixed.shorProgramOver_subsumes_exact`.
    §6.5 turns "the statement is the pre-existing one" from a docstring adjective into seven
    machine-checked TYPE IDENTITIES `@…_subsumed = @<pre-existing>`, with a run negative control.
  * §7 **THE GENERALISATION IS STRICT, PROVED NOT ASSERTED.**  For stages 1 and 2:
    `deep_not_ofRot_map` shows a `magicDepth ≥ 4` list is `(gateRots g).map ofRot` for NO `Gate g`
    and `(hLayerRots k).map ofRot` for NO `k`, so the generic slots hold objects the old signature
    cannot name.  For stage 4: `framedSweep_not_measurePhasePPM` exhibits a stage 4 that satisfies
    `StagesOK` and is `Prims.measurePhasePPM anc · m` for NO `(anc, m)`.
  * §8 numeric validation with negative controls.

  ## §B.1 THE "THE ORIGINAL PROOFS TRANSFER VERBATIM" CLAIM — CHECKED, AND CORRECTED

  `ExactShorPPMFixed` §1's header reports that abstracting stage 3 let the original proofs transfer
  verbatim because "nothing in those six proofs uses a single property of `exactIQFTRots` beyond
  `AxisOK`".  Re-derived here over all four stages, that claim splits three ways:

  * **STAGE 3 — CONFIRMED verbatim.**  `qpeRotsOver_axisOK`, `shorQPEOver_then_sweep` and
    `shorProgramOver_realizes_exactly` transfer with `Q` in place of `exactIQFTRots (k+1)`, nothing
    else touched.
  * **STAGES 1 AND 2 — the transfer is NOT verbatim, it is STRICTLY SHORTER.**  Abstracting them
    DELETES proof steps: `denoteSeq_qpeRotsOver`'s chain
    `[…, denoteSeq_ofRot_map, denoteSeq_ofRot_map, gateRots_denote_applyNat, hLayer_denote]` plus its
    `simp only [smul_mul, mul_smul, smul_smul]; congr 1; ring` collapses to `denoteSeq_append` twice
    (§3.3), and `shorQPEOver_then_sweep`'s four scalar-moving rewrites
    `[smul_mulVec, stateOver_smul, smul_smul, Matrix.mulVec_smul]` disappear from §3.4 entirely.
    The deleted steps do not vanish — they move, unchanged, into ONE lemma
    (`denoteSeq_qpeStages`, §6) whose only job is to identify stage 1 as the H layer and stage 2 as a
    `Gate`.  That relocation is the actual content of this file.
  * **STAGE 4 — one lemma had to be restated.**  `MeasureStage.wf_append_sweep` names
    `measurePhasePPM_wfFrom` inside its proof, so it cannot be instantiated at another readout;
    §3.1's `wf_append_tail` is that proof with the appeal replaced by a hypothesis.
    `MeasureStage.progDenote_append_sweep_mulVec` needed no hypothesis at all — it was already
    generic in both halves and only its STATEMENT mentioned the sweep.
    ⚠ Per the standing rule, `MeasureStage` was NOT edited; the two generic lemmas live here.

  Net: at the well-formedness and per-branch-denotation level **nothing resisted** — all four stages
  generalise.  What resists is elsewhere, and §9 is the ledger.

  ## §C ⚠ HONEST SCOPE — read before citing anything below

  1. **This is COMPILER STRUCTURE, not new semantics.**  §3's content is exactly the content of
     `ExactShorPPMFixed` §1 with three more slots opened; every hard lemma it stands on
     (`ExactShorPPM.lowerFlatN_denote`, `lowerFlatN_wf`, `RotN.denoteSeq_append`,
     `Induction.progDenote_append'`) is REUSED unchanged.  No new denotational fact is proved here.
  2. **THE CLOSED FORM LOSES THE SCALARS, ON PURPOSE.**  `denoteSeq_rots` is a bare matrix product
     `denoteSeq n S.meas * denoteSeq n S.oracle * denoteSeq n S.prep`.  The familiar
     `gphase g * ((−i)(√2/2))^(k+1)` prefactor of `ExactShorPPMFixed.denoteSeq_qpeRotsOver` is NOT a
     property of the four-stage form — it appears only when stage 1 is IDENTIFIED as the H layer
     (`hLayer_denote`) and stage 2 as a `Gate` (`gateRots_denote_applyNat`).  §6 does that
     identification and recovers the pre-existing statements verbatim.
  3. **⚠ STAGE 4 IS OPAQUE IN THE DENOTATION.**  `prog_realizes_exactly` leaves the stage-4 factor
     as an un-analysed `progDenote … (S.sweep base)`.  What generalises about stage 4 is (i) that it
     composes at the slot base the prefix leaves behind and (ii) that it keeps `wf` — NOT any
     semantic property.  `MeasureStage`'s actual content about the sweep (`sweepSel`, the 0/1 branch
     selector) is `measurePhasePPM`-specific and is neither generalised nor used here.  Anyone
     wanting a Born statement over an abstract stage 4 must supply it separately.
  4. **PER-BRANCH AND UN-NORMALISED**, inherited verbatim: every denotation theorem is
     `progDenote … ω …` for ONE outcome function.  No Born sum, no probability.  In particular this
     file does NOT touch `FixedBridgeProof.frameSuccessProb_ge_kappa` — it re-proves that capstone's
     `wf` half from the generic layer and leaves its probability half exactly where it is.
  5. **THE STAGE ORDER AND THE STAGE COUNT ARE STILL FIXED.**  `StageSpec.rots` is
     `prep ++ (oracle ++ meas)` and stage 4 is LAST.  A program that measures in the MIDDLE
     (feedforward between unitary stages) is not expressible, and neither is a fifth unitary stage.
     Generalising the count to `List (List RotN)` was deliberately NOT done: `List.flatten [a,b,c]`
     is `a ++ (b ++ (c ++ []))`, which is not `rfl`-equal to `a ++ (b ++ c)` for a variable `c`, so
     it would break every anchor in §5 and turn subsumption into a parallel development.  §9 records
     this as the one structural axis that did not generalise.
  6. `famWidth` remains wildly pessimistic and no resource number may be read off §4's `cwidth`.
  7. No `sorry`, no `axiom`, no `native_decide`, no `admit`, and no `by decide` in any theorem with a
     bound parameter.

  ## §D REUSE (file:line)

  `ExactShorPPM.lean:786` `AxisOK` (the predicate model), `:790` `AxisOK.toRotOKN`, `:263`
  `lowerFlatN_wf`, `:542` `lowerFlatN_denote`, `:804,811` `hLayer_axisOK`/`gateRots_axisOK`, `:874`
  `exactIQFTRots_axisOK`, `:213,224` `lowerFlatN_cwidth`/`lowerFlatN_magicT`, `:782` `exactQpeRotsN`,
  `:916` `exactShorPPM`.
  `ExactShorPPMFixed.lean:134,174` `qpeRotsOver`/`shorPPMOver` (the stage-3-only retrofit this layer
  subsumes), `:157` `denoteSeq_qpeRotsOver`, `:238` `shorProgramOver_realizes_exactly`, `:277`
  `shorProgramOver_subsumes_exact` (the subsumption MODEL), `:355` `exactShorPPMFixed`.
  `RotN.lean:162` `denoteSeq_append`.  `Induction.lean:52,133` `stateOver_smul`/`progDenote_append'`.
  `MeasureStage.lean:183` `measurePhasePPM_wfFrom`, `:211,216,226` `sweep_cwidth`/`sweep_magicT`/
  `sweep_length`, `:254,257` `afterTrace`/`afterTrace_length`.
  `Program.lean:186` `PPMProg.wfFrom_append`.  `AngleDepth.lean:382,408` `toRots?_isSome_iff`/
  `toRots?_ofRots`.  `ExactQFTInPPM.lean:629` `exactIQFT_magicDepth`.
  `PPMSuccessFam.lean:535,545,600` `famOracleGate`/`famWidth`/`exactShorPPMFam`.
  `FixedBridgeProof.lean:261,266` `framedOracleGate`/`exactShorPPMFrame`.
-/
import FormalRV.Descent.ExactShorPPMFixed
import FormalRV.Descent.FixedBridgeProof
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000
set_option maxRecDepth 400000

namespace FormalRV.Descent.StageParametric

open FormalRV.Framework FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.Descent FormalRV.Descent.ExactShorPPM FormalRV.Descent.ExactShorPPMFixed
open FormalRV.Descent.AngleDepth FormalRV.Descent.LowerRotN
open FormalRV.Descent.RotN (denoteSeq denoteSeq_append denoteSeq_ofRot_map)
open FormalRV.Descent.ExactQFTInPPM (exactIQFTRots)
open FormalRV.Descent.ExactQFTFull (exactIQFTRotsFull)
open FormalRV.Descent.PPMSuccessFam (famWidth famOracleGate exactShorPPMFam
  famOracleGate_opsOK famOracleGate_width_le phase_le_famWidth)
open FormalRV.Resource
open Matrix

/-! ## §1. THE FOUR STAGES AS DATA. -/

/-- **THE FOUR COMPILATION STAGES, ALL PARAMETERS.**

* `prep`   — stage 1, the state-preparation rotation layer (the H layer, in vanilla Shor);
* `oracle` — stage 2, the arithmetic rotation sequence (the controlled powers, in vanilla Shor);
* `meas`   — stage 3, the measurement-basis-change rotation sequence (the inverse QFT);
* `sweep`  — stage 4, the readout, as a FUNCTION OF THE SLOT BASE it is placed at (the
  measure-and-reset sweep `fun s => Prims.measurePhasePPM anc s m`, in vanilla Shor).

Stage 4 must be a function of the slot base rather than a fixed `PPMProg` because PPM
well-formedness is slot-base-sensitive: `Prims.measurePhasePPM anc s m` binds slots `s …  s+m−1`, so
the object placed after the unitary prefix depends on how many slots that prefix bound.  This is the
same reason `ExactShorPPMFixed.shorPPMOver` writes
`Prims.measurePhasePPM anc (PPMProg.cwidth (lowerFlatN n 0 …)) m`.

⚠ `prep`/`oracle`/`meas` are `List RotN`, i.e. the EXTENDED (any-angle-depth) rotation IR — strictly
larger than the `List Rot` the old stage 1 and stage 2 slots could hold (§7). -/
structure StageSpec where
  /-- Stage 1: state preparation. -/
  prep : List RotN
  /-- Stage 2: the arithmetic / oracle stage. -/
  oracle : List RotN
  /-- Stage 3: the measurement-basis change. -/
  meas : List RotN
  /-- Stage 4: the readout, as a function of the outcome-slot base it is placed at. -/
  sweep : Nat → PPMProg

/-- The unitary rotation sequence of all three unitary stages, in EXECUTION order (stage 1 first).
Associated to match `ExactShorPPM.exactQpeRotsN` and `ExactShorPPMFixed.qpeRotsOver` on the nose, so
that §5's anchors are `rfl`. -/
def StageSpec.rots (S : StageSpec) : List RotN := S.prep ++ (S.oracle ++ S.meas)

/-- The compiled unitary prefix at ambient width `n`. -/
def StageSpec.prefixProg (S : StageSpec) (n : Nat) : PPMProg := lowerFlatN n 0 S.rots

/-- **★ THE COMPILED FOUR-STAGE `PPMProg`.**  Stages 1–3 lowered by `ExactShorPPM.lowerFlatN`, then
stage 4 placed at the slot base the prefix leaves behind. -/
def StageSpec.prog (S : StageSpec) (n : Nat) : PPMProg :=
  lowerFlatN n 0 S.rots ++ S.sweep (PPMProg.cwidth (lowerFlatN n 0 S.rots))

theorem StageSpec.prog_eq (S : StageSpec) (n : Nat) :
    S.prog n = S.prefixProg n ++ S.sweep (PPMProg.cwidth (S.prefixProg n)) := rfl

/-! ## §2. THE SIDE CONDITIONS — ONE PREDICATE, ONE FIELD PER STAGE.

The model is `ExactShorPPM.AxisOK` (`ExactShorPPM.lean:786`): everything the lowering and its
denotation need of one rotation, in one predicate.  This is the same idea one level up — everything
the four-stage chain needs of one STAGE SPEC, in one predicate, one field per stage. -/

/-- **★★ THE FOUR-STAGE SIDE CONDITION.**  Three `AxisOK` obligations — one per unitary stage — plus
slot-base-uniform well-formedness for stage 4.

`sweep`'s obligation is `∀ s, PPMProg.wfFrom s (S.sweep s) = true`: the readout must be well formed
WHEREVER it is placed, because the placement is determined by the prefix's slot count and the layer
is parametric in the prefix.  `Prims.measurePhasePPM` satisfies it
(`MeasureStage.measurePhasePPM_wfFrom`) and so does every stage 4 in §7's separation. -/
structure StagesOK (n : Nat) (S : StageSpec) : Prop where
  /-- Stage 1's rotations are canonical, inside the register, nonempty and `Z`/`X`-only. -/
  prep : ∀ r ∈ S.prep, AxisOK n r
  /-- Stage 2's rotations likewise. -/
  oracle : ∀ r ∈ S.oracle, AxisOK n r
  /-- Stage 3's rotations likewise. -/
  meas : ∀ r ∈ S.meas, AxisOK n r
  /-- Stage 4 is well formed from EVERY slot base. -/
  sweep : ∀ s, PPMProg.wfFrom s (S.sweep s) = true

/-- The three unitary stages' obligations, assembled — the exact shape `lowerFlatN_wf` and
`lowerFlatN_denote` consume.  This is `ExactShorPPMFixed.qpeRotsOver_axisOK` with the H-layer and
oracle arms handed to the caller instead of being discharged internally. -/
theorem rots_axisOK {n : Nat} {S : StageSpec} (h : StagesOK n S) :
    ∀ r ∈ S.rots, AxisOK n r := by
  intro r hr
  rcases List.mem_append.mp hr with h' | h'
  · exact h.prep r h'
  · rcases List.mem_append.mp h' with h'' | h''
    · exact h.oracle r h''
    · exact h.meas r h''

/-! ## §3. THE CHAIN, RE-DERIVED OVER ALL FOUR STAGES.

### §3.1 The two composition lemmas, with stage 4 abstract.

`MeasureStage.wf_append_sweep` and `MeasureStage.progDenote_append_sweep_mulVec` are the only two
places the pre-existing chain touches stage 4.  Both were ALREADY generic in the prefix program; the
generalisations below are their proofs verbatim with `measurePhasePPM a · m` replaced by an abstract
`T : Nat → PPMProg`.  The first needs exactly one hypothesis (`wfFrom`-uniformity); the second needs
NONE, because `Induction.progDenote_append'` is generic in both halves. -/

/-- **`MeasureStage.wf_append_sweep` WITH STAGE 4 ABSTRACT.**  Appending a slot-base-uniformly
well-formed tail at the slot base the prefix leaves behind keeps the whole program well formed. -/
theorem wf_append_tail (P : PPMProg) (hP : PPMProg.wf P = true) (T : Nat → PPMProg)
    (hT : ∀ s, PPMProg.wfFrom s (T s) = true) :
    PPMProg.wf (P ++ T (PPMProg.cwidth P)) = true := by
  show PPMProg.wfFrom 0 (P ++ _) = true
  rw [PPMProg.wfFrom_append, show PPMProg.wfFrom 0 P = true from hP, Nat.zero_add, hT,
      Bool.and_self]

/-- **`MeasureStage.progDenote_append_sweep_mulVec` WITH STAGE 4 ABSTRACT** — and with NO side
condition: the composition of branch operators never used a property of the sweep. -/
theorem progDenote_append_tail_mulVec (d : Nat) (ω : Nat → Bool) (outs : List Bool) (P : PPMProg)
    (T : Nat → PPMProg) (v : Fin (2 ^ d) → ℂ) :
    (progDenote d ω outs (P ++ T (MeasureStage.afterTrace ω outs P).length)).mulVec v
      = (progDenote d ω (MeasureStage.afterTrace ω outs P)
            (T (MeasureStage.afterTrace ω outs P).length)).mulVec
          ((progDenote d ω outs P).mulVec v) := by
  rw [progDenote_append', Matrix.mulVec_mulVec]

/-! ### §3.2 Well-formedness. -/

/-- **★★ THE FOUR-STAGE PROGRAM IS WELL FORMED.**  Every outcome slot binds in order, every selector
and correction reads an already-bound slot, every emitted Pauli product is canonical and nonempty —
from `StagesOK` alone, at every ambient width, for every four stages.  Nothing is `decide`d. -/
theorem prog_wf {n : Nat} {S : StageSpec} (h : StagesOK n S) :
    PPMProg.wf (S.prog n) = true :=
  wf_append_tail _
    (lowerFlatN_wf _ n (fun r hr => (rots_axisOK h r hr).toRotOKN)) S.sweep h.sweep

/-! ### §3.3 The closed form of the unitary stages.

⚠ §C.2: this is a BARE product.  No scalar appears, because no scalar is a property of the
four-stage FORM — `gphase` and `((−i)(√2/2))^(k+1)` come from IDENTIFYING stages 2 and 1 (§6). -/

/-- **★★ THE FOUR-STAGE CLOSED FORM.**  The unitary prefix denotes the stages' product in reverse
execution order, with NO error term and NO side condition whatsoever: `RotN.denoteSeq_append` alone.
This is `ExactShorPPMFixed.denoteSeq_qpeRotsOver` with stages 1 and 2 abstract, and what falls away
with them is not just the H-layer and oracle hypotheses but the entire scalar prefactor. -/
theorem denoteSeq_rots (n : Nat) (S : StageSpec) :
    denoteSeq n S.rots
      = denoteSeq n S.meas * denoteSeq n S.oracle * denoteSeq n S.prep := by
  show denoteSeq n (S.prep ++ (S.oracle ++ S.meas)) = _
  rw [denoteSeq_append, denoteSeq_append]

/-! ### §3.4 The unitary stages, then the readout. -/

/-- The analogue of `ExactShorPPMFixed.shorQPEOver_then_sweep` over all four stages, at an arbitrary
trace position.  `ExactShorPPM.lowerFlatN_denote` is reused unchanged; §3.1's composition lemma
replaces the `measurePhasePPM`-specific one. -/
theorem prog_then_sweep {n : Nat} {S : StageSpec} (h : StagesOK n S)
    (ω : Nat → Bool) (outs : List Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote (ampsWidth n (ancAmpsN S.rots)) ω outs
        (lowerFlatN n outs.length S.rots
          ++ S.sweep
              (MeasureStage.afterTrace ω outs (lowerFlatN n outs.length S.rots)).length)).mulVec
      (stateOver (ancAmpsN S.rots) (ancAmpsN S.rots) n ψ)
    = branchScalarN ω S.rots outs.length
      • (progDenote (ampsWidth n (ancAmpsN S.rots)) ω
          (MeasureStage.afterTrace ω outs (lowerFlatN n outs.length S.rots))
          (S.sweep
            (MeasureStage.afterTrace ω outs (lowerFlatN n outs.length S.rots)).length)).mulVec
        (stateOver (ancAmpsN S.rots) (ancOutAmpsN ω S.rots outs.length) n
          ((denoteSeq n S.meas * denoteSeq n S.oracle * denoteSeq n S.prep).mulVec ψ)) := by
  have hax := rots_axisOK h
  rw [progDenote_append_tail_mulVec,
      lowerFlatN_denote S.rots n ψ ω outs
        (fun r hr => (hax r hr).1) (fun r hr => (hax r hr).2.1)
        (fun r hr => (hax r hr).2.2.2),
      Matrix.mulVec_smul, denoteSeq_rots]

/-! ### §3.5 ★★★ THE FOUR-STAGE PER-BRANCH CAPSTONE. -/

/-- **★★★ THE FULLY STAGE-PARAMETRIC PER-BRANCH CAPSTONE.**  On every measurement branch `ω`, the
compiled PPM program of all four stages — ALL FOUR ABSTRACT — applied to `ψ ⊗ ancillas` equals the
branch scalar times stage 4's branch operator applied to

    (denoteSeq n S.meas · denoteSeq n S.oracle · denoteSeq n S.prep) · ψ

with the ancilla register in its collapsed configuration.

§6 instantiates this at the QPE stage spec and re-proves
`ExactShorPPMFixed.shorProgramOver_realizes_exactly` and
`ExactShorPPM.exactShorProgram_compiles_and_realizes_exactly` from it, so this is a strict
generalisation and not a parallel development.

⚠ Honest scope inherited verbatim, plus one new item: PER-BRANCH and un-normalised (no Born sum, no
probability); and **stage 4 stays an opaque `progDenote … (S.sweep base)` factor** — what this
theorem says about stage 4 is that it composes at the right slot base, not what it does (§C.3). -/
theorem prog_realizes_exactly {n : Nat} {S : StageSpec} (h : StagesOK n S)
    (ω : Nat → Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote (ampsWidth n (ancAmpsN S.rots)) ω [] (S.prog n)).mulVec
      (stateOver (ancAmpsN S.rots) (ancAmpsN S.rots) n ψ)
    = branchScalarN ω S.rots 0
      • (progDenote (ampsWidth n (ancAmpsN S.rots)) ω
          (MeasureStage.afterTrace ω [] (lowerFlatN n 0 S.rots))
          (S.sweep (PPMProg.cwidth (lowerFlatN n 0 S.rots)))).mulVec
        (stateOver (ancAmpsN S.rots) (ancOutAmpsN ω S.rots 0) n
          ((denoteSeq n S.meas * denoteSeq n S.oracle * denoteSeq n S.prep).mulVec ψ)) := by
  have hh := prog_then_sweep h ω [] ψ
  rw [MeasureStage.afterTrace_length] at hh
  simpa only [List.length_nil, Nat.zero_add, StageSpec.prog] using hh

/-! ## §4. THE RESOURCE COLUMNS, OVER AN ABSTRACT STAGE 4.

⚠ Stage 4 being an arbitrary `Nat → PPMProg`, its slot count and magic bill may depend on where it
is placed, and then no closed form exists.  `SweepUniform` is exactly the side condition that
restores one, and `Prims.measurePhasePPM` satisfies it (`sweepUniform_measurePhasePPM`).  This is
the honest shape of "independent resource proof": the columns are readable off the four-stage form
GIVEN a stated property of stage 4, and the property is discharged per instance. -/

/-- Stage 4 binds `c` outcome slots and consumes `t` `|T⟩` markers wherever it is placed. -/
def SweepUniform (T : Nat → PPMProg) (c t : Nat) : Prop :=
  (∀ s, PPMProg.cwidth (T s) = c) ∧ (∀ s, countMagicT (T s) = t)

theorem sweepUniform_measurePhasePPM (anc m : Nat) :
    SweepUniform (fun s => Prims.measurePhasePPM anc s m) m 0 :=
  ⟨fun s => MeasureStage.sweep_cwidth anc s m, fun s => MeasureStage.sweep_magicT anc s m⟩

/-- **THE SLOT COLUMN.**  Two outcome slots per teleport block of the unitary stages, plus stage 4's
own uniform slot count.  Recovers `ExactShorPPMFixed.shorPPMOver_cwidth` at §6. -/
theorem prog_cwidth {S : StageSpec} {c t : Nat} (hU : SweepUniform S.sweep c t) (n : Nat) :
    PPMProg.cwidth (S.prog n) = (S.rots.map rotSlotsN).sum + c := by
  show PPMProg.cwidth (lowerFlatN n 0 S.rots ++ S.sweep _) = _
  rw [PPMProg.cwidth_append, lowerFlatN_cwidth, hU.1]

/-- **THE `T` COLUMN.**  One `useT` marker per unitary-stage rotation of depth `≥ 3`, plus stage 4's
own uniform bill.  ⚠ As in `ExactShorPPM.exactShorPPM_magicT` this is an UNDER-COUNT of consumed
magic states: the depth-`≥ 4` cascade states are not `useT` markers
(`ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT` is why they cannot be). -/
theorem prog_magicT {S : StageSpec} {c t : Nat} (hU : SweepUniform S.sweep c t) (n : Nat) :
    countMagicT (S.prog n)
      = S.rots.countP (fun r => decide (3 ≤ r.angle.exp)) + t := by
  show countMagicT (lowerFlatN n 0 S.rots ++ S.sweep _) = _
  rw [countMagicT_append, lowerFlatN_magicT, hU.2]

/-! ## §5. THE QPE INSTANCE, AND THE `rfl` ANCHORS.

Everything below is `rfl`.  These are the negative controls on §1–§4: if the four-stage form had
drifted from the shapes `ExactShorPPM` / `ExactShorPPMFixed` / `PPMSuccessFam` / `FixedBridgeProof`
actually use, the `rfl`s would fail. -/

/-- **THE VANILLA-SHOR STAGE SPEC.**  Stage 1 the H layer on `k+1` phase wires, stage 2 a `Gate`
oracle's rotation sequence, stage 3 an abstract measurement-basis list, stage 4 the `m`-wire
measure-and-reset sweep based at ancilla `anc`. -/
def qpeStages (k m anc : Nat) (g : Gate) (Q : List RotN) : StageSpec where
  prep := (hLayerRots (k + 1)).map ofRot
  oracle := (gateRots g).map ofRot
  meas := Q
  sweep := fun s => Prims.measurePhasePPM anc s m

/-! ### §5.1 The rotation-sequence anchors. -/

/-- The four-stage rotation sequence at the QPE spec IS the stage-3-only retrofit's. -/
theorem qpeStages_rots (k m anc : Nat) (g : Gate) (Q : List RotN) :
    (qpeStages k m anc g Q).rots = qpeRotsOver (k + 1) (gateRots g) Q := rfl

/-- …and at `Q = exactIQFTRots (k+1)` it is LITERALLY `ExactShorPPM.exactQpeRotsN`. -/
theorem qpeStages_rots_exact (k m anc : Nat) (g : Gate) :
    (qpeStages k m anc g (exactIQFTRots (k + 1))).rots = exactQpeRotsN (k + 1) (gateRots g) := rfl

/-- …and at `Q = exactIQFTRotsFull (k+1)` it is `ExactShorPPMFixed.exactQpeRotsFixed`. -/
theorem qpeStages_rots_fixed (k m anc : Nat) (g : Gate) :
    (qpeStages k m anc g (exactIQFTRotsFull (k + 1))).rots
      = exactQpeRotsFixed (k + 1) (gateRots g) := rfl

/-! ### §5.2 The program anchors — all four pre-existing compiled programs. -/

/-- The four-stage program at the QPE spec IS `ExactShorPPMFixed.shorPPMOver`. -/
theorem qpeStages_prog (n k m anc : Nat) (g : Gate) (Q : List RotN) :
    (qpeStages k m anc g Q).prog n = shorPPMOver n k m anc g Q := rfl

/-- …and at `Q = exactIQFTRots (k+1)` it is `ExactShorPPM.exactShorPPM`. -/
theorem qpeStages_prog_exact (n k m anc : Nat) (g : Gate) :
    (qpeStages k m anc g (exactIQFTRots (k + 1))).prog n = exactShorPPM n k m anc g := rfl

/-- …at the family width and family oracle it is `PPMSuccessFam.exactShorPPMFam`. -/
theorem qpeStages_prog_fam (k bits N a ainv anc : Nat) :
    (qpeStages k (k + 1) anc (famOracleGate k bits N a ainv) (exactIQFTRots (k + 1))).prog
        (famWidth k bits N a ainv)
      = exactShorPPMFam k bits N a ainv anc := rfl

/-- …at the FRAMED oracle it is `FixedBridgeProof.exactShorPPMFrame` — the program
`FixedBridgeProof.frameSuccessProb_ge_kappa` is about. -/
theorem qpeStages_prog_frame (k bits N a ainv anc : Nat) :
    (qpeStages k (k + 1) anc (FixedBridgeProof.framedOracleGate k bits N a ainv)
        (exactIQFTRots (k + 1))).prog (famWidth k bits N a ainv)
      = FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc := rfl

/-- …and at the FULL inverse QFT it is `ExactShorPPMFixed.exactShorPPMFixed`. -/
theorem qpeStages_prog_fixed (k bits N a ainv anc : Nat) :
    (qpeStages k (k + 1) anc (famOracleGate k bits N a ainv) (exactIQFTRotsFull (k + 1))).prog
        (famWidth k bits N a ainv)
      = exactShorPPMFixed k bits N a ainv anc := rfl

/-! ### §5.3 The QPE spec satisfies `StagesOK`. -/

/-- **THE FOUR OBLIGATIONS, DISCHARGED FOR VANILLA SHOR.**  Stage 1 by
`ExactShorPPM.hLayer_axisOK`, stage 2 by `ExactShorPPM.gateRots_axisOK`, stage 3 by the caller,
stage 4 by `MeasureStage.measurePhasePPM_wfFrom`.  Hypothesis for hypothesis the same as
`ExactShorPPMFixed.qpeRotsOver_axisOK`'s; nothing is `decide`d. -/
theorem qpeStages_ok (n k m anc : Nat) (hk : k + 1 ≤ n) (g : Gate) (hops : opsOK g = true)
    (hw : FormalRV.Resource.width g ≤ n) (Q : List RotN) (hQ : ∀ r ∈ Q, AxisOK n r) :
    StagesOK n (qpeStages k m anc g Q) where
  prep := hLayer_axisOK (k + 1) n hk
  oracle := gateRots_axisOK g hops n hw
  meas := hQ
  sweep := fun s => MeasureStage.measurePhasePPM_wfFrom anc m s

theorem qpeStages_sweepUniform (k m anc : Nat) (g : Gate) (Q : List RotN) :
    SweepUniform (qpeStages k m anc g Q).sweep m 0 :=
  sweepUniform_measurePhasePPM anc m

/-! ## §6. ★★★ SUBSUMPTION — the pre-existing capstones' EXACT statements, re-proved from §3.

The model is `ExactShorPPMFixed.shorProgramOver_subsumes_exact`: re-PROVE a pre-existing capstone's
statement from the generalised one, so that the generalisation is strict and the older layer is
exactly the truncation.  §6.1 does the identification of stages 1 and 2 that §C.2 says the scalar
prefactor comes from; §6.2–§6.4 are the capstones. -/

/-- **THE STAGE-1/STAGE-2 IDENTIFICATION.**  At the QPE spec the bare product of §3.3 IS the
familiar scalar-carrying form: stage 1's factor is `hLayerMat` up to `((−i)(√2/2))^(k+1)`
(`hLayer_denote`) and stage 2's is `applyMat n g` up to `gphase g`
(`gateRots_denote_applyNat`).  This is the ONE place the four-stage layer touches what the stages
ARE, and it is exactly `ExactShorPPMFixed.denoteSeq_qpeRotsOver` read through §3.3. -/
theorem denoteSeq_qpeStages (n k m anc : Nat) (g : Gate) (Q : List RotN)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n) :
    denoteSeq n (qpeStages k m anc g Q).meas * denoteSeq n (qpeStages k m anc g Q).oracle
        * denoteSeq n (qpeStages k m anc g Q).prep
      = (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
        • (denoteSeq n Q * applyMat n g * hLayerMat n (k + 1)) := by
  rw [← denoteSeq_rots]
  exact denoteSeq_qpeRotsOver n k g Q hops hw hk

/-! ### §6.1 The stage-3-only retrofit is subsumed. -/

/-- **★★★ `ExactShorPPMFixed.shorProgramOver_realizes_exactly`, RE-PROVED FROM THE FOUR-STAGE
CAPSTONE.**  The statement is that theorem's, verbatim — same program `shorPPMOver n k m anc g Q`,
same branch scalar including the `gphase`/`((−i)(√2/2))^(k+1)` prefactor, same
`denoteSeq n Q * applyMat n g * hLayerMat n (k+1)` — and the proof is §3.5 plus §6's stage
identification.  So the pre-existing stage-3-only layer is exactly the four-stage layer's `qpeStages`
truncation, not a parallel development. -/
theorem shorProgramOver_realizes_exactly_subsumed
    (n k m anc : Nat) (g : Gate) (Q : List RotN)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n)
    (hQ : ∀ r ∈ Q, AxisOK n r)
    (ω : Nat → Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote (ampsWidth n (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) Q))) ω []
        (shorPPMOver n k m anc g Q)).mulVec
      (stateOver (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) Q))
        (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) Q)) n ψ)
    = (branchScalarN ω (qpeRotsOver (k + 1) (gateRots g) Q) 0
        * (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
      • (progDenote (ampsWidth n (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) Q))) ω
          (MeasureStage.afterTrace ω []
            (lowerFlatN n 0 (qpeRotsOver (k + 1) (gateRots g) Q)))
          (Prims.measurePhasePPM anc
            (PPMProg.cwidth (lowerFlatN n 0 (qpeRotsOver (k + 1) (gateRots g) Q))) m)).mulVec
        (stateOver (ancAmpsN (qpeRotsOver (k + 1) (gateRots g) Q))
          (ancOutAmpsN ω (qpeRotsOver (k + 1) (gateRots g) Q) 0) n
          ((denoteSeq n Q * applyMat n g * hLayerMat n (k + 1)).mulVec ψ)) := by
  have hh := prog_realizes_exactly (qpeStages_ok n k m anc hk g hops hw Q hQ) ω ψ
  rw [denoteSeq_qpeStages n k m anc g Q hops hw hk, smul_mulVec, stateOver_smul,
      Matrix.mulVec_smul, smul_smul] at hh
  exact hh

/-! ### §6.2 The ORIGINAL capstone is subsumed. -/

/-- **★★★ `ExactShorPPM.exactShorProgram_compiles_and_realizes_exactly`, RE-PROVED.**  Its statement
verbatim, obtained from §6.1 at `Q = exactIQFTRots (k+1)` — the same route
`ExactShorPPMFixed.shorProgramOver_subsumes_exact` took one level down. -/
theorem exactShorProgram_realizes_exactly_subsumed
    (n k m anc : Nat) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n)
    (ω : Nat → Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote (ampsWidth n (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))) ω []
        (exactShorPPM n k m anc g)).mulVec
      (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
        (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g))) n ψ)
    = (branchScalarN ω (exactQpeRotsN (k + 1) (gateRots g)) 0
        * (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
      • (progDenote (ampsWidth n (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))) ω
          (MeasureStage.afterTrace ω []
            (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g))))
          (Prims.measurePhasePPM anc
            (PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) m)).mulVec
        (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
          (ancOutAmpsN ω (exactQpeRotsN (k + 1) (gateRots g)) 0) n
          ((denoteSeq n (exactIQFTRots (k + 1)) * applyMat n g
              * hLayerMat n (k + 1)).mulVec ψ)) :=
  shorProgramOver_realizes_exactly_subsumed n k m anc g (exactIQFTRots (k + 1)) hops hw hk
    (exactIQFTRots_axisOK n (k + 1) hk) ω ψ

/-! ### §6.3 The three `wf` capstones are subsumed. -/

/-- `ExactShorPPM.exactShorPPM_wf`, re-proved from §3.2. -/
theorem exactShorPPM_wf_subsumed (n k m anc : Nat) (hk : k + 1 ≤ n) (g : Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) :
    PPMProg.wf (exactShorPPM n k m anc g) = true :=
  prog_wf (qpeStages_ok n k m anc hk g hops hw (exactIQFTRots (k + 1))
    (exactIQFTRots_axisOK n (k + 1) hk))

/-- `PPMSuccessFam.exactShorPPMFam_wf`, re-proved from §3.2 — same four hypotheses. -/
theorem exactShorPPMFam_wf_subsumed (k bits N a ainv anc : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    PPMProg.wf (exactShorPPMFam k bits N a ainv anc) = true :=
  prog_wf (qpeStages_ok (famWidth k bits N a ainv) k (k + 1) anc
    (phase_le_famWidth k bits N a ainv) (famOracleGate k bits N a ainv)
    (famOracleGate_opsOK k bits N a ainv hbits hN_pos hN hN2)
    (famOracleGate_width_le k bits N a ainv hbits hN_pos hN hN2)
    (exactIQFTRots (k + 1))
    (exactIQFTRots_axisOK (famWidth k bits N a ainv) (k + 1)
      (phase_le_famWidth k bits N a ainv)))

/-- **`FixedBridgeProof.exactShorPPMFrame_wf`, re-proved from §3.2** — the `wf` half of the semantic
capstone `FixedBridgeProof.frameSuccessProb_ge_kappa`'s program.  ⚠ Only the `wf` half: the
probability half is untouched by this file (§C.4). -/
theorem exactShorPPMFrame_wf_subsumed (k bits N a ainv anc : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    PPMProg.wf (FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc) = true :=
  prog_wf (qpeStages_ok (famWidth k bits N a ainv) k (k + 1) anc
    (phase_le_famWidth k bits N a ainv) (FixedBridgeProof.framedOracleGate k bits N a ainv)
    (FixedBridgeProof.framedOracleGate_opsOK k bits N a ainv hbits hN_pos hN hN2)
    (FixedBridgeProof.framedOracleGate_width_le k bits N a ainv hbits hN_pos hN hN2)
    (exactIQFTRots (k + 1))
    (exactIQFTRots_axisOK (famWidth k bits N a ainv) (k + 1)
      (phase_le_famWidth k bits N a ainv)))

/-! ### §6.4 The resource columns are subsumed. -/

/-- `ExactShorPPMFixed.shorPPMOver_cwidth`, re-proved from §4. -/
theorem shorPPMOver_cwidth_subsumed (n k m anc : Nat) (g : Gate) (Q : List RotN) :
    PPMProg.cwidth (shorPPMOver n k m anc g Q)
      = ((qpeRotsOver (k + 1) (gateRots g) Q).map rotSlotsN).sum + m :=
  prog_cwidth (S := qpeStages k m anc g Q) (qpeStages_sweepUniform k m anc g Q) n

/-- `ExactShorPPMFixed.shorPPMOver_magicT`, re-proved from §4. -/
theorem shorPPMOver_magicT_subsumed (n k m anc : Nat) (g : Gate) (Q : List RotN) :
    countMagicT (shorPPMOver n k m anc g Q)
      = (qpeRotsOver (k + 1) (gateRots g) Q).countP (fun r => decide (3 ≤ r.angle.exp)) := by
  have h := prog_magicT (S := qpeStages k m anc g Q) (qpeStages_sweepUniform k m anc g Q) n
  rw [Nat.add_zero] at h
  exact h

/-! ### §6.5 ★★★ "THE STATEMENT IS THE PRE-EXISTING ONE" — MACHINE-CHECKED, not asserted.

Eight overclaims have been caught by audit in this effort, so "verbatim" is not left as a docstring
adjective.  Each `rfl` below is an equality between the SUBSUMED theorem and the PRE-EXISTING one as
TERMS: it does not even typecheck unless the two have the identical type, binder for binder, so it
certifies that §6 re-proves the pre-existing statements and does not merely resemble them.  (The
`rfl`s themselves are cheap — definitional proof irrelevance makes any two proofs of one `Prop`
defeq; the CONTENT of the check is entirely in the typechecking of the equation.)

NEGATIVE CONTROL that these are not vacuous: the same equation against a DIFFERENT pre-existing
theorem was RUN as a deliberate failure — `@exactShorPPM_wf_subsumed =
@ExactShorPPMFixed.exactShorPPMFixed_wf` — and rejected, verbatim:

    Type mismatch
      exactShorPPMFixed_wf
    has type
      ∀ (k bits N a : ℕ) (ainv anc : ℕ),
        1 ≤ bits → 0 < N → N ≤ 2 ^ bits → 2 * N ≤ 2 ^ bits →
          (exactShorPPMFixed k bits N a ainv anc).wf = true
    but is expected to have type
      ∀ (n k m anc : ℕ), k + 1 ≤ n → ∀ (g : Gate), opsOK g = true → width g ≤ n →
        (exactShorPPM n k m anc g).wf = true

so the check discriminates between two `wf` capstones that differ only in their subject program. -/

theorem subsumes_shorProgramOver_realizes_exactly :
    @shorProgramOver_realizes_exactly_subsumed
      = @ExactShorPPMFixed.shorProgramOver_realizes_exactly := rfl

theorem subsumes_exactShorProgram_compiles_and_realizes_exactly :
    @exactShorProgram_realizes_exactly_subsumed
      = @ExactShorPPM.exactShorProgram_compiles_and_realizes_exactly := rfl

theorem subsumes_exactShorPPM_wf :
    @exactShorPPM_wf_subsumed = @ExactShorPPM.exactShorPPM_wf := rfl

theorem subsumes_exactShorPPMFam_wf :
    @exactShorPPMFam_wf_subsumed = @PPMSuccessFam.exactShorPPMFam_wf := rfl

theorem subsumes_exactShorPPMFrame_wf :
    @exactShorPPMFrame_wf_subsumed = @FixedBridgeProof.exactShorPPMFrame_wf := rfl

theorem subsumes_shorPPMOver_cwidth :
    @shorPPMOver_cwidth_subsumed = @ExactShorPPMFixed.shorPPMOver_cwidth := rfl

theorem subsumes_shorPPMOver_magicT :
    @shorPPMOver_magicT_subsumed = @ExactShorPPMFixed.shorPPMOver_magicT := rfl

/-! ## §7. ★★ THE GENERALISATION IS STRICT — proved, not asserted.

A "generalisation" whose every satisfying instance is already an instance of the old form is not one.
§7.1 settles stages 1 and 2, §7.2 settles stage 4.  (Stage 3 needs no argument: it was already
abstract in `ExactShorPPMFixed`, and that layer's own §1 records why the abstraction was needed.) -/

/-! ### §7.1 Stages 1 and 2 hold objects no `Gate` and no H layer can name.

The old stage-1 slot was `(hLayerRots k).map ofRot` and the old stage-2 slot `(gateRots g).map ofRot`
— both in the IMAGE of `ofRot`, hence of `magicDepth ≤ 3` (`AngleDepth.toRots?_ofRots` plus
`toRots?_isSome_iff`).  A `magicDepth ≥ 4` list is therefore in neither slot's range, while the
four-stage form accepts it. -/

/-- **NOTHING OF DEPTH `≥ 4` IS IN THE IMAGE OF `ofRot`.**  `toRots?` is total on that image
(`toRots?_ofRots`) and total exactly below depth `4` (`toRots?_isSome_iff`). -/
theorem deep_not_ofRot_map (L : List RotN) (hL : ¬ magicDepth L ≤ 3) :
    ∀ rs : List Rot, L ≠ rs.map ofRot := by
  intro rs hrs
  refine hL ((toRots?_isSome_iff L).mp ?_)
  rw [hrs, toRots?_ofRots]
  rfl

/-- **★★ STAGES 1 AND 2 GENUINELY GENERALISE.**  The exact inverse-QFT ladder at width `q ≥ 3` sits
at depth `q + 1 ≥ 4`, so it is the old stage-1 slot's content for NO `k` and the old stage-2 slot's
content for NO `Gate g` — while `StageSpec` holds it in either slot and `StagesOK` is satisfiable
there (§7.3).  Hence the four-stage form is strictly larger than `qpeStages`' range in stages 1 and
2, and not only in stage 3. -/
theorem stage12_strictly_generalise (q : Nat) (hq : 3 ≤ q) :
    (∀ k : Nat, exactIQFTRots q ≠ (hLayerRots k).map ofRot)
      ∧ (∀ g : Gate, exactIQFTRots q ≠ (gateRots g).map ofRot) := by
  have hdeep : ¬ magicDepth (exactIQFTRots q) ≤ 3 := by
    rw [FormalRV.Descent.ExactQFTInPPM.exactIQFT_magicDepth q (by omega)]
    omega
  exact ⟨fun k => deep_not_ofRot_map _ hdeep (hLayerRots k),
         fun g => deep_not_ofRot_map _ hdeep (gateRots g)⟩

/-! ### §7.2 Stage 4 holds a readout that is no `measurePhasePPM`.

`Prims.measurePhasePPM anc s m` is `2m` statements binding `m` slots (`MeasureStage.sweep_length`,
`sweep_cwidth`) — so slot count DETERMINES length.  Prefixing one Pauli-frame update breaks that
(`m` slots, `2m+1` statements) while keeping `wfFrom` at every base, because `PPMStmt.frame`'s
`wfAt` does not depend on the base. -/

/-- A readout that is a Pauli-frame update followed by the `m`-wire sweep.  Physically ordinary — a
basis change absorbed into the frame — and not `Prims.measurePhasePPM` for any parameters (§7.2's
theorem). -/
def framedSweep (anc m : Nat) (s : Nat) : PPMProg :=
  PPMStmt.frame [⟨0, PKind.z⟩] :: Prims.measurePhasePPM anc s m

theorem framedSweep_wfFrom (anc m : Nat) : ∀ s, PPMProg.wfFrom s (framedSweep anc m s) = true := by
  intro s
  show (PPMStmt.wfAt s (PPMStmt.frame [⟨0, PKind.z⟩])
      && PPMProg.wfFrom (s + 0) (Prims.measurePhasePPM anc s m)) = true
  rw [show PPMStmt.wfAt s (PPMStmt.frame [(⟨0, PKind.z⟩ : PFactor)]) = true from rfl,
      Nat.add_zero, MeasureStage.measurePhasePPM_wfFrom, Bool.and_self]

theorem framedSweep_cwidth (anc m s : Nat) : PPMProg.cwidth (framedSweep anc m s) = m := by
  show PPMStmt.binds (PPMStmt.frame [⟨0, PKind.z⟩])
      + PPMProg.cwidth (Prims.measurePhasePPM anc s m) = m
  rw [show PPMStmt.binds (PPMStmt.frame [(⟨0, PKind.z⟩ : PFactor)]) = 0 from rfl,
      MeasureStage.sweep_cwidth, Nat.zero_add]

theorem framedSweep_length (anc m s : Nat) : (framedSweep anc m s).length = 2 * m + 1 := by
  show (Prims.measurePhasePPM anc s m).length + 1 = 2 * m + 1
  rw [MeasureStage.sweep_length]

/-- **★★ STAGE 4 GENUINELY GENERALISES.**  `framedSweep` satisfies stage 4's obligation at every
slot base, and is `Prims.measurePhasePPM anc' · m'` for NO `(anc', m')`: matching slot counts forces
`m' = m`, which forces `2m` statements, but `framedSweep` has `2m+1`.  So the abstract stage-4 slot
is strictly larger than the pre-existing hardwired one. -/
theorem framedSweep_not_measurePhasePPM (anc m s : Nat) :
    (∀ t, PPMProg.wfFrom t (framedSweep anc m t) = true)
      ∧ ∀ anc' m', framedSweep anc m s ≠ Prims.measurePhasePPM anc' s m' := by
  refine ⟨framedSweep_wfFrom anc m, ?_⟩
  intro anc' m' h
  have hc : PPMProg.cwidth (framedSweep anc m s) = m := framedSweep_cwidth anc m s
  have hc' : PPMProg.cwidth (Prims.measurePhasePPM anc' s m') = m' :=
    MeasureStage.sweep_cwidth anc' s m'
  have hl : (framedSweep anc m s).length = 2 * m + 1 := framedSweep_length anc m s
  have hl' : (Prims.measurePhasePPM anc' s m').length = 2 * m' :=
    MeasureStage.sweep_length anc' m' s
  rw [h, hc'] at hc
  rw [h, hl'] at hl
  omega

/-! ### §7.3 A stage spec OUTSIDE `qpeStages`' range that still satisfies `StagesOK`.

Stages 1, 2 and 4 all replaced at once: the H layer dropped entirely, the oracle slot holding the
DEEP exact ladder that §7.1 proves no `Gate` produces, and `framedSweep` as the readout.  So the
chain of §3 is not vacuous outside the vanilla instance. -/

/-- Stage 1 empty, stage 2 the deep exact ladder at width `q`, stage 3 the exact ladder at width `q`,
stage 4 `framedSweep`.  A deliberately non-Shor spec whose only purpose is to be a witness. -/
def offSpec (q anc : Nat) : StageSpec where
  prep := []
  oracle := exactIQFTRots q
  meas := exactIQFTRots q
  sweep := framedSweep anc q

theorem offSpec_ok (n q anc : Nat) (hq : q ≤ n) : StagesOK n (offSpec q anc) where
  prep := by intro r hr; cases hr
  oracle := exactIQFTRots_axisOK n q hq
  meas := exactIQFTRots_axisOK n q hq
  sweep := framedSweep_wfFrom anc q

/-- **★★ THE CHAIN APPLIES OFF THE VANILLA INSTANCE.**  `offSpec` is well formed and has the
four-stage per-branch denotation, at every ambient width `n ≥ q`; and (for `q ≥ 3`) its stage 2 is
the content of the old stage-2 slot for no `Gate` at all, while its stage 4 is no `measurePhasePPM`.
So §3 is a generalisation with instances, not a re-parameterisation of one object. -/
theorem offSpec_wf_and_off_range (n q anc : Nat) (hq : q ≤ n) (hq3 : 3 ≤ q) :
    PPMProg.wf ((offSpec q anc).prog n) = true
      ∧ (∀ g : Gate, (offSpec q anc).oracle ≠ (gateRots g).map ofRot)
      ∧ (∀ anc' m' : Nat, (offSpec q anc).sweep 0 ≠ Prims.measurePhasePPM anc' 0 m') :=
  ⟨prog_wf (offSpec_ok n q anc hq),
   (stage12_strictly_generalise q hq3).2,
   (framedSweep_not_measurePhasePPM anc q 0).2⟩

/-! ## §8. NUMERIC VALIDATION — the anchors and the separations, at toy size, with controls.

`#guard` on the ANCHORS re-checks the §5 `rfl`s at concrete tuples through a DIFFERENT checker: `rfl`
is the kernel's definitional unfolding, `#guard` is the compiled evaluator on the actual `PPMProg`
values.  Agreeing there is a second witness that the four-stage form compiles to the pre-existing
program and not merely to something the elaborator will unfold to it.  `#guard` on the SEPARATIONS is
the negative control on §7.  ⚠ `#guard` is an untrusted interpreter — it is corroboration for the
`rfl`s, never a substitute. -/

/-! **THE ANCHORS, at `(n, k, m, anc) = (3, 1, 2, 0)` and `(9, 7, 8, 0)`.** -/
#guard (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)).prog 3 == exactShorPPM 3 1 2 0 Gate.I
#guard (qpeStages 1 2 0 Gate.I (exactIQFTRotsFull 2)).prog 3
        == shorPPMOver 3 1 2 0 Gate.I (exactIQFTRotsFull 2)
#guard (qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)).prog 9
        == exactShorPPM 9 7 8 0 (Gate.CCX 8 9 10)
#guard (qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)).rots
        == exactQpeRotsN 8 (gateRots (Gate.CCX 8 9 10))

/-! **NEGATIVE CONTROL on the anchors**: perturbing ONE stage moves the compiled program, so `==`
above is not comparing an object with itself under two names. -/
#guard (qpeStages 1 2 0 Gate.I (exactIQFTRotsFull 2)).prog 3 != exactShorPPM 3 1 2 0 Gate.I
#guard { qpeStages 1 2 0 Gate.I (exactIQFTRots 2) with prep := [] : StageSpec }.prog 3
        != exactShorPPM 3 1 2 0 Gate.I
#guard { qpeStages 1 2 0 Gate.I (exactIQFTRots 2) with oracle := exactIQFTRots 2 : StageSpec }.prog 3
        != exactShorPPM 3 1 2 0 Gate.I
#guard { qpeStages 1 2 0 Gate.I (exactIQFTRots 2) with sweep := framedSweep 0 2 : StageSpec }.prog 3
        != exactShorPPM 3 1 2 0 Gate.I

/-! **ALL FOUR STAGES ARE INDEPENDENTLY LIVE**: replacing each one alone gives a program that is
still `wf`, so §3.2 is not passing only on the vanilla shape. -/
#guard PPMProg.wf ({ qpeStages 1 2 0 Gate.I (exactIQFTRots 2) with prep := [] : StageSpec }.prog 3)
        == true
#guard PPMProg.wf ({ qpeStages 1 2 0 Gate.I (exactIQFTRots 2)
        with oracle := exactIQFTRots 2 : StageSpec }.prog 3) == true
#guard PPMProg.wf ({ qpeStages 1 2 0 Gate.I (exactIQFTRots 2)
        with meas := exactIQFTRotsFull 2 : StageSpec }.prog 3) == true
#guard PPMProg.wf ({ qpeStages 1 2 0 Gate.I (exactIQFTRots 2)
        with sweep := framedSweep 0 2 : StageSpec }.prog 3) == true
#guard PPMProg.wf ((offSpec 3 0).prog 6) == true

/-! **THE STAGE-4 SEPARATION, measured**: `framedSweep` binds the same slots as the sweep but has one
more statement — the fact §7.2 turns into a proof.  NEGATIVE CONTROL: the plain sweep does NOT have
the odd length. -/
#guard PPMProg.cwidth (framedSweep 0 8 5) == PPMProg.cwidth (Prims.measurePhasePPM 0 5 8)
#guard (framedSweep 0 8 5).length == (Prims.measurePhasePPM 0 5 8).length + 1
#guard (Prims.measurePhasePPM 0 5 8).length == 2 * 8
#guard framedSweep 0 8 5 != Prims.measurePhasePPM 0 5 8

/-! **THE STAGE-1/2 SEPARATION, measured**: the deep ladder is not in the image of `ofRot`, whereas
both hardwired stages always are. -/
#guard (toRots? (exactIQFTRots 3)).isSome == false
#guard (toRots? ((hLayerRots 3).map ofRot)).isSome == true
#guard (toRots? ((gateRots (Gate.CCX 8 9 10)).map ofRot)).isSome == true
#guard magicDepth (exactIQFTRots 3) == 4

/-! **THE RESOURCE COLUMNS over the four-stage form**, and the price of each stage swap. -/
#guard PPMProg.cwidth ((qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)).prog 9) == 634
#guard PPMProg.cwidth ((qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRotsFull 8)).prog 9) == 706
#guard countMagicT ((qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)).prog 9) == 91
#guard PPMProg.cwidth ({ qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)
        with sweep := framedSweep 0 8 : StageSpec }.prog 9) == 634
#guard countMagicT ({ qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)
        with sweep := framedSweep 0 8 : StageSpec }.prog 9) == 91

/-! ## §9. ⚠ WHAT DID **NOT** GENERALISE — the honest ledger.

1. **THE STAGE COUNT AND THE STAGE ORDER.**  `rots = prep ++ (oracle ++ meas)` with stage 4 LAST.
   Three unitary stages, one readout, in that order.  A `List (List RotN)` of unitary stages would
   be the real generalisation, and it is NOT here: `List.flatten [a, b, c] = a ++ (b ++ (c ++ []))`
   is not `rfl`-equal to `a ++ (b ++ c)` for a variable `c`, so it would break every §5 anchor and
   with them §6's subsumption.  Adaptive variants that MEASURE BETWEEN unitary stages (feedforward)
   are therefore out of this form's reach.
2. **THE SCALAR PREFACTOR IS NOT PART OF THE FORM** (§C.2).  It comes back only through §6's
   identification of stage 1 as the H layer and stage 2 as a `Gate`.  Any variant with a different
   preparation layer gets a DIFFERENT prefactor and must redo that one lemma — `denoteSeq_qpeStages`
   is the seam.
3. **STAGE 4 IS SEMANTICALLY OPAQUE** (§C.3).  `prog_realizes_exactly` leaves it as an un-analysed
   `progDenote` factor.  `MeasureStage`'s real content about the sweep — that it is a 0/1 branch
   selector on basis states — is `measurePhasePPM`-specific and does not generalise along this axis;
   a variant with a different readout inherits well-formedness and composition, and NOTHING about
   what its readout computes.
4. **THE RESOURCE COLUMNS NEED A STAGE-4 SIDE CONDITION** (`SweepUniform`, §4).  Without it a stage
   4 whose cost depends on its slot base has no closed-form column.  This is a real restriction, not
   a technicality: it is what makes the cost of the readout independent of the unitary prefix.
5. **NO BORN LAYER, HERE OR ANYWHERE OVER PPM BRANCHES** — unchanged (§C.4).
   `FixedBridgeProof.frameSuccessProb_ge_kappa` is reached by this file only in its `wf` half.

## §10. GATES. -/

#verify_clean FormalRV.Descent.StageParametric.StageSpec.prog_eq
#verify_clean FormalRV.Descent.StageParametric.rots_axisOK
#verify_clean FormalRV.Descent.StageParametric.wf_append_tail
#verify_clean FormalRV.Descent.StageParametric.progDenote_append_tail_mulVec
#verify_clean FormalRV.Descent.StageParametric.prog_wf
#verify_clean FormalRV.Descent.StageParametric.denoteSeq_rots
#verify_clean FormalRV.Descent.StageParametric.prog_then_sweep
#verify_clean FormalRV.Descent.StageParametric.prog_realizes_exactly
#verify_clean FormalRV.Descent.StageParametric.sweepUniform_measurePhasePPM
#verify_clean FormalRV.Descent.StageParametric.prog_cwidth
#verify_clean FormalRV.Descent.StageParametric.prog_magicT
#verify_clean FormalRV.Descent.StageParametric.qpeStages_rots
#verify_clean FormalRV.Descent.StageParametric.qpeStages_rots_exact
#verify_clean FormalRV.Descent.StageParametric.qpeStages_rots_fixed
#verify_clean FormalRV.Descent.StageParametric.qpeStages_prog
#verify_clean FormalRV.Descent.StageParametric.qpeStages_prog_exact
#verify_clean FormalRV.Descent.StageParametric.qpeStages_prog_fam
#verify_clean FormalRV.Descent.StageParametric.qpeStages_prog_frame
#verify_clean FormalRV.Descent.StageParametric.qpeStages_prog_fixed
#verify_clean FormalRV.Descent.StageParametric.qpeStages_ok
#verify_clean FormalRV.Descent.StageParametric.qpeStages_sweepUniform
#verify_clean FormalRV.Descent.StageParametric.denoteSeq_qpeStages
#verify_clean FormalRV.Descent.StageParametric.shorProgramOver_realizes_exactly_subsumed
#verify_clean FormalRV.Descent.StageParametric.exactShorProgram_realizes_exactly_subsumed
#verify_clean FormalRV.Descent.StageParametric.exactShorPPM_wf_subsumed
#verify_clean FormalRV.Descent.StageParametric.exactShorPPMFam_wf_subsumed
#verify_clean FormalRV.Descent.StageParametric.exactShorPPMFrame_wf_subsumed
#verify_clean FormalRV.Descent.StageParametric.shorPPMOver_cwidth_subsumed
#verify_clean FormalRV.Descent.StageParametric.shorPPMOver_magicT_subsumed
#verify_clean FormalRV.Descent.StageParametric.subsumes_shorProgramOver_realizes_exactly
#verify_clean FormalRV.Descent.StageParametric.subsumes_exactShorProgram_compiles_and_realizes_exactly
#verify_clean FormalRV.Descent.StageParametric.subsumes_exactShorPPM_wf
#verify_clean FormalRV.Descent.StageParametric.subsumes_exactShorPPMFam_wf
#verify_clean FormalRV.Descent.StageParametric.subsumes_exactShorPPMFrame_wf
#verify_clean FormalRV.Descent.StageParametric.subsumes_shorPPMOver_cwidth
#verify_clean FormalRV.Descent.StageParametric.subsumes_shorPPMOver_magicT
#verify_clean FormalRV.Descent.StageParametric.deep_not_ofRot_map
#verify_clean FormalRV.Descent.StageParametric.stage12_strictly_generalise
#verify_clean FormalRV.Descent.StageParametric.framedSweep_wfFrom
#verify_clean FormalRV.Descent.StageParametric.framedSweep_cwidth
#verify_clean FormalRV.Descent.StageParametric.framedSweep_length
#verify_clean FormalRV.Descent.StageParametric.framedSweep_not_measurePhasePPM
#verify_clean FormalRV.Descent.StageParametric.offSpec_ok
#verify_clean FormalRV.Descent.StageParametric.offSpec_wf_and_off_range

end FormalRV.Descent.StageParametric
