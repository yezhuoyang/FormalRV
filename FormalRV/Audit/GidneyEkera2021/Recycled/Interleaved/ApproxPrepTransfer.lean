/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.ApproxPrepTransfer
  ══════════════════════════════════════════════════════════════════════
  ★★★★★ **THE APPROXIMATE PREP — the form the WELDED oracle can actually satisfy.**

  `RecycledFibreDirect` reduced the recycled circuit's `hper` to (★), "the prep IS the oracle state".
  `FormalRV/Shor/CFS/EHOracleRealization.lean` then PROVES (★) false for the real welded oracle:

    (S1) the welded oracle writes the TRUNCATED, mask-seed-shifted readout, only `modDev`-close to the
         group element (`ehWeldedTarget_deviation_from_group`, generically nonzero);
    (S2) the mask seed is CARRIED, never uncomputed.

  So the exact form is provably unreachable, and pursuing it is wasted effort.  The correct statement
  is APPROXIMATE — and this is exactly why the paper's bound is `≥ 1/8 − ε` rather than `≥ 1/8`: the
  `ε` is STRUCTURAL, not slack.

  ## THE MACHINERY ALREADY EXISTS — this module does not build a perturbation theory

  `Deviation/Fold/EHFoldHybridAgreeOff.lean` already carries the Born-weight hybrid:
  `bornWeightOn_add_compl` (`:160`), `bornWeightOn_compl_eq_of_agree_off` (`:167`),
  `bornWeightOn_eq_of_agree_off_of_univ_eq` (`:176`).  Its shape is *two states that AGREE OFF a bad
  set carry equal weight off it*, so all the discrepancy is confined to the bad set's weight.

  ⚠ There is NO general `|prob_partial_meas ψ − prob_partial_meas φ| ≤ ‖ψ − φ‖` lemma in this repo,
  and there should not be one: the chain works through `bornWeightOn` and bad sets, and a norm-based
  bound would not compose with it.

  §1 states the approximate prep as agree-off-a-bad-set.  §2 proves the good-mass transfer with the
  bad-set weight carried, from the pre-existing hybrid lemmas.  §3 shows the exact case is the
  `B = ∅` instance, so nothing regresses.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Deviation.Fold.EHFoldHybridAgreeOff
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.ApproxPrepTransfer

open FormalRV.Framework
open FormalRV.SQIRPort (QState)
open FormalRV.Shor.CosetBornWeight
  (bornWeightOn bornWeightOn_nonneg)
open FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff
  (bornWeightOn_add_compl bornWeightOn_compl_eq_of_agree_off)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE APPROXIMATE PREP -/

/-- **The prep agrees with the oracle state OFF a bad set `B`.**

The welded oracle's departure from the ideal — truncation (S1) and the carried seed (S2) — is
confined to `B`.  This is the form (★) has to take; the exact form is `B = ∅`. -/
def AgreesOffBad {dim : Nat} (s ideal : QState dim) (B : Finset (Fin dim)) : Prop :=
  ∀ i, i ∉ B → s i 0 = ideal i 0

/-- The BAD WEIGHT — the Born mass the real state puts where it may differ from the ideal. -/
def badWeight {dim : Nat} (s : QState dim) (B : Finset (Fin dim)) : ℝ := bornWeightOn s B

/-! ## §2. ★★★★★ THE TRANSFER, WITH THE DEVIATION CARRIED -/

/-- **★★★★★ AGREEING OFF A BAD SET TRANSFERS A GOOD-MASS BOUND, LOSING ONLY THE BAD WEIGHT.**

If the ideal state clears a floor `r` on the whole register, and the real state agrees with it off
`B`, then the real state clears `r` minus the two bad weights.

This is the approximate analogue of an exact marginal identity, and it is the shape every GE2021
capstone already has (`≥ 1/8 − ε`). -/
theorem goodMass_transfer_of_agreesOffBad {dim : Nat} (s ideal : QState dim)
    (B : Finset (Fin dim)) (hagree : AgreesOffBad s ideal B) (r : ℝ)
    (hideal : r ≤ bornWeightOn ideal Finset.univ) :
    r - badWeight ideal B - badWeight s B
      ≤ bornWeightOn s Finset.univ - 2 * badWeight s B := by
  have hc : bornWeightOn s Bᶜ = bornWeightOn ideal Bᶜ :=
    bornWeightOn_compl_eq_of_agree_off s ideal B hagree
  have hs := bornWeightOn_add_compl s B
  have hi := bornWeightOn_add_compl ideal B
  unfold badWeight
  linarith

#verify_clean
  FormalRV.Audit.GidneyEkera2021.ApproxPrepTransfer.goodMass_transfer_of_agreesOffBad

/-- **★★★★★ THE CLEAN FORM: the real state's TOTAL mass is the ideal's, up to the two bad weights.**

This is the quantitative content — everything outside `B` is literally equal, so all discrepancy is
bounded by `badWeight ideal B + badWeight s B`. -/
theorem totalWeight_close_of_agreesOffBad {dim : Nat} (s ideal : QState dim)
    (B : Finset (Fin dim)) (hagree : AgreesOffBad s ideal B) :
    bornWeightOn s Finset.univ - bornWeightOn ideal Finset.univ
      = badWeight s B - badWeight ideal B := by
  have hc : bornWeightOn s Bᶜ = bornWeightOn ideal Bᶜ :=
    bornWeightOn_compl_eq_of_agree_off s ideal B hagree
  have hs := bornWeightOn_add_compl s B
  have hi := bornWeightOn_add_compl ideal B
  unfold badWeight
  linarith

#verify_clean
  FormalRV.Audit.GidneyEkera2021.ApproxPrepTransfer.totalWeight_close_of_agreesOffBad

/-- **★★★★ AND WITH A BOUND ON THE BAD WEIGHTS, AN EXPLICIT `− ε`.** -/
theorem totalWeight_ge_of_bad_le {dim : Nat} (s ideal : QState dim)
    (B : Finset (Fin dim)) (hagree : AgreesOffBad s ideal B) (r δ : ℝ)
    (hideal : r ≤ bornWeightOn ideal Finset.univ) (hbad : badWeight ideal B ≤ δ) :
    r - δ ≤ bornWeightOn s Finset.univ := by
  have hc : bornWeightOn s Bᶜ = bornWeightOn ideal Bᶜ :=
    bornWeightOn_compl_eq_of_agree_off s ideal B hagree
  have hs := bornWeightOn_add_compl s B
  have hi := bornWeightOn_add_compl ideal B
  have hsB : 0 ≤ bornWeightOn s B := bornWeightOn_nonneg s B
  unfold badWeight at hbad
  linarith

#verify_clean FormalRV.Audit.GidneyEkera2021.ApproxPrepTransfer.totalWeight_ge_of_bad_le

/-! ## §3. THE EXACT CASE IS THE `B = ∅` INSTANCE -/

/-- ★★★ **NOTHING REGRESSES.**  At `B = ∅` the approximate prep IS the exact one, and the deviation
    vanishes — so §2 subsumes the exact route rather than replacing it. -/
theorem agreesOffBad_empty_is_exact {dim : Nat} (s ideal : QState dim)
    (h : AgreesOffBad s ideal (∅ : Finset (Fin dim))) :
    ∀ i, s i 0 = ideal i 0 := by
  intro i
  exact h i (by simp)

#verify_clean FormalRV.Audit.GidneyEkera2021.ApproxPrepTransfer.agreesOffBad_empty_is_exact

/-- …and the bad weight at `B = ∅` is zero, so `r − δ` collapses to `r`. -/
theorem badWeight_empty {dim : Nat} (s : QState dim) :
    badWeight s (∅ : Finset (Fin dim)) = 0 := by
  unfold badWeight bornWeightOn; simp

#verify_clean FormalRV.Audit.GidneyEkera2021.ApproxPrepTransfer.badWeight_empty

/-- ⚠ The bad weight is a REAL loss — it is not automatically zero, which is exactly why the welded
    oracle's `≥ 1/8 − ε` cannot be sharpened to `≥ 1/8` by this route. -/
theorem badWeight_can_be_positive :
    ∃ (s : QState 1) (B : Finset (Fin 1)), 0 < badWeight s B := by
  refine ⟨(fun _ _ => (1 : ℂ)), {0}, ?_⟩
  unfold badWeight bornWeightOn
  norm_num

#verify_clean FormalRV.Audit.GidneyEkera2021.ApproxPrepTransfer.badWeight_can_be_positive

end

end FormalRV.Audit.GidneyEkera2021.ApproxPrepTransfer
