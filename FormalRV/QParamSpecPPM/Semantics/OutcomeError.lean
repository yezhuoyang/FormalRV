import FormalRV.QParamSpec.QParam.QParamMeaning
import Mathlib.Analysis.CStarAlgebra.Matrix
import FormalRV.Verifier.ProofGate

/-!
# Continuity of the actual specification probability readouts

The full-register operator norm controls every Born read in the existing specification
semantics. The explicit conservative factors count Hilbert-space dimension and event readings.
The statements apply to arbitrary matrices, including unnormalized specification inputs.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.OutcomeError

open FormalRV.Framework FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open Matrix WithLp
open scoped Matrix.Norms.L2Operator

def bandFactor (dim : Nat) : ℝ := (2 ^ dim : Nat)

noncomputable def eventFactor (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (pr : SProp') : ℝ := (2 ^ eventWidth de fuel c pr : Nat) * bandFactor dim

theorem bandFactor_nonneg (dim : Nat) : 0 ≤ bandFactor dim := by
  unfold bandFactor
  positivity

theorem eventFactor_nonneg (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (pr : SProp') : 0 ≤ eventFactor de fuel c dim pr := by
  unfold eventFactor
  exact mul_nonneg (by positivity) (bandFactor_nonneg dim)

/-- A matrix entry is bounded by the Euclidean operator norm, by evaluating a unit basis vector. -/
theorem entry_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ n := toLp 2 (Pi.single j 1)
  have h := (PiLp.norm_apply_le (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A e) i).trans
    ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm e)
  simpa [e, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one] using! h

theorem trace_norm_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ‖Matrix.trace A‖ ≤ (Fintype.card n : ℝ) * ‖A‖ := by
  calc
    ‖Matrix.trace A‖ ≤ ∑ i, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : n, ‖A‖ := Finset.sum_le_sum (fun i _ ↦ entry_norm_le A i i)
    _ = _ := by simp

theorem proj_norm_le (q dim : Nat) (b : Bool) : ‖BaseUCom.proj q dim b‖ ≤ 1 := by
  apply IsStarProjection.norm_le
  exact ⟨BaseUCom.proj_mul_proj q dim b, BaseUCom.proj_conjTranspose q dim b⟩

private theorem projector_fold_norm_le (dim : Nat) (xs : List (Nat × Nat))
    (bitAt : Nat → Bool) (P : Square dim) (hP : ‖P‖ ≤ 1) :
    ‖xs.foldl (fun R p ↦ R * BaseUCom.proj p.1 dim (bitAt p.2)) P‖ ≤ 1 := by
  induction xs generalizing P with
  | nil => exact hP
  | cons p xs ih =>
      apply ih
      calc
        ‖P * BaseUCom.proj p.1 dim (bitAt p.2)‖ ≤
          ‖P‖ * ‖BaseUCom.proj p.1 dim (bitAt p.2)‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul hP (proj_norm_le _ _ _) (norm_nonneg _) (by norm_num)
        _ = 1 := one_mul 1

theorem bandProj_norm_le (dim : Nat) (ws : List Nat) (bitAt : Nat → Bool) :
    ‖bandProj dim ws bitAt‖ ≤ 1 := by
  apply projector_fold_norm_le
  simp

/-- Actual Born readout, with an explicit factor and no state-normalization premise. -/
theorem bandReadsProb_norm_le (dim : Nat) (ws : List Nat) (v : Nat)
    (ρ σ : DensityMat dim) :
    ‖bandReadsProb dim ws v ρ - bandReadsProb dim ws v σ‖ ≤
      bandFactor dim * ‖ρ - σ‖ := by
  rw [bandReadsProb, bandReadsProb, ← Matrix.trace_sub, ← Matrix.mul_sub]
  calc
    ‖Matrix.trace (bandProj dim ws (Nat.testBit v) * (ρ - σ))‖ ≤
      (Fintype.card (Fin (2 ^ dim)) : ℝ) * ‖bandProj dim ws (Nat.testBit v) * (ρ - σ)‖ :=
        trace_norm_le _
    _ ≤ bandFactor dim * (‖bandProj dim ws (Nat.testBit v)‖ * ‖ρ - σ‖) := by
      simpa only [Fintype.card_fin, bandFactor] using!
        mul_le_mul_of_nonneg_left (norm_mul_le (bandProj dim ws (Nat.testBit v)) (ρ - σ))
          (bandFactor_nonneg dim)
    _ ≤ bandFactor dim * ‖ρ - σ‖ := by
      apply mul_le_mul_of_nonneg_left _ (bandFactor_nonneg dim)
      simpa only [one_mul] using!
        mul_le_mul_of_nonneg_right (bandProj_norm_le dim ws (Nat.testBit v)) (norm_nonneg (ρ - σ))

theorem bandReadsProb_re_le (dim : Nat) (ws : List Nat) (v : Nat)
    (ρ σ : DensityMat dim) :
    |(bandReadsProb dim ws v ρ).re - (bandReadsProb dim ws v σ).re| ≤
      bandFactor dim * ‖ρ - σ‖ :=
  (Complex.abs_re_le_norm _).trans (bandReadsProb_norm_le dim ws v ρ σ)

private theorem list_sum_difference_le (xs : List Nat) (f g : Nat → ℂ) (K : ℝ)
    (h : ∀ v ∈ xs, ‖f v - g v‖ ≤ K) :
    ‖(xs.map f).sum - (xs.map g).sum‖ ≤ (xs.length : ℝ) * K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [add_sub_add_comm]
      calc
        ‖(f x - g x) + ((xs.map f).sum - (xs.map g).sum)‖ ≤
          ‖f x - g x‖ + ‖(xs.map f).sum - (xs.map g).sum‖ := norm_add_le _ _
        _ ≤ K + (xs.length : ℝ) * K :=
          add_le_add (h x (by simp)) (ih (fun v hv ↦ h v (by simp [hv])))
        _ = _ := by ring

theorem eventProbAtWidth_norm_le (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (pr : SProp') (w : Nat) (ρ σ : DensityMat dim) :
    ‖eventProbAtWidth de fuel c dim ρ pr w - eventProbAtWidth de fuel c dim σ pr w‖ ≤
      ((2 ^ w : Nat) : ℝ) * bandFactor dim * ‖ρ - σ‖ := by
  classical
  unfold eventProbAtWidth
  have h := list_sum_difference_le (List.range (2 ^ w))
    (fun v ↦ if SProp'.holds de fuel { c with regs := fun k ↦ Nat.testBit v k } pr
      then bandReadsProb dim ((List.range w).map (fun j ↦ c.recBase + j)) v ρ else 0)
    (fun v ↦ if SProp'.holds de fuel { c with regs := fun k ↦ Nat.testBit v k } pr
      then bandReadsProb dim ((List.range w).map (fun j ↦ c.recBase + j)) v σ else 0)
    (bandFactor dim * ‖ρ - σ‖) (by
      intro v _
      dsimp only
      split_ifs
      · exact bandReadsProb_norm_le dim _ v ρ σ
      · simp only [sub_self, norm_zero]
        exact mul_nonneg (bandFactor_nonneg dim) (norm_nonneg _))
  simpa only [List.length_range, mul_assoc] using! h

theorem eventProb_norm_le (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (pr : SProp') (ρ σ : DensityMat dim) :
    ‖eventProb de fuel c dim ρ pr - eventProb de fuel c dim σ pr‖ ≤
      eventFactor de fuel c dim pr * ‖ρ - σ‖ :=
  eventProbAtWidth_norm_le de fuel c dim pr (eventWidth de fuel c pr) ρ σ

theorem eventProb_re_le (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (pr : SProp') (ρ σ : DensityMat dim) :
    |(eventProb de fuel c dim ρ pr).re - (eventProb de fuel c dim σ pr).re| ≤
      eventFactor de fuel c dim pr * ‖ρ - σ‖ :=
  (Complex.abs_re_le_norm _).trans (eventProb_norm_le de fuel c dim pr ρ σ)

theorem bandReadsProb_re_of_error (dim : Nat) (ws : List Nat) (v : Nat)
    (ρ σ ρin : DensityMat dim) (ε : ℝ) (h : ‖ρ - σ‖ ≤ ε * ‖ρin‖) :
    |(bandReadsProb dim ws v ρ).re - (bandReadsProb dim ws v σ).re| ≤
      bandFactor dim * ε * ‖ρin‖ := by
  simpa only [mul_assoc] using! (bandReadsProb_re_le dim ws v ρ σ).trans
    (mul_le_mul_of_nonneg_left h (bandFactor_nonneg dim))

theorem eventProb_re_of_error (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (pr : SProp') (ρ σ ρin : DensityMat dim) (ε : ℝ) (h : ‖ρ - σ‖ ≤ ε * ‖ρin‖) :
    |(eventProb de fuel c dim ρ pr).re - (eventProb de fuel c dim σ pr).re| ≤
      eventFactor de fuel c dim pr * ε * ‖ρin‖ := by
  simpa only [mul_assoc] using! (eventProb_re_le de fuel c dim pr ρ σ).trans
    (mul_le_mul_of_nonneg_left h (eventFactor_nonneg de fuel c dim pr))

theorem bandReadsProb_zero_error (dim : Nat) (ws : List Nat) (v : Nat)
    (ρ σ : DensityMat dim) (h : ‖ρ - σ‖ ≤ 0) :
    bandReadsProb dim ws v ρ = bandReadsProb dim ws v σ := by
  have he : ρ = σ := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  rw [he]

theorem eventProb_zero_error (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (pr : SProp') (ρ σ : DensityMat dim) (h : ‖ρ - σ‖ ≤ 0) :
    eventProb de fuel c dim ρ pr = eventProb de fuel c dim σ pr := by
  have he : ρ = σ := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  rw [he]

#verify_clean FormalRV.QParamSpecPPM.OutcomeError.bandReadsProb_norm_le
#verify_clean FormalRV.QParamSpecPPM.OutcomeError.bandReadsProb_re_of_error
#verify_clean FormalRV.QParamSpecPPM.OutcomeError.eventProb_norm_le
#verify_clean FormalRV.QParamSpecPPM.OutcomeError.eventProb_re_of_error
#verify_clean FormalRV.QParamSpecPPM.OutcomeError.bandReadsProb_zero_error
#verify_clean FormalRV.QParamSpecPPM.OutcomeError.eventProb_zero_error

end FormalRV.QParamSpecPPM.OutcomeError


