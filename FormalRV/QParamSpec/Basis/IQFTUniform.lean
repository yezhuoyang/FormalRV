import FormalRV.Audit.Textbook.Semantic.Composition.Proof
import FormalRV.Verifier.ProofGate

/-!
# A uniform suffix invariant for the existing inverse-QFT ladder

Each stage uses the established `stage_step_over` theorem. The paired inputs cancel
at output one, leaving zero processed bits and a uniform unprocessed suffix.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FormalRV.QParamSpec.BasisIQFTUniform

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusShor.QftInv
open Matrix

private theorem sum_pairs {α : Type*} [AddCommMonoid α] (f : Nat → α) (n : Nat) :
    ∑ x ∈ Finset.range (2 * n), f x =
      ∑ x ∈ Finset.range n, (f (2 * x) + f (2 * x + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      exact add_assoc _ _ _

private theorem twice_half_square :
    (Real.sqrt 2 / 2 : ℂ) * (2 * (Real.sqrt 2 / 2 : ℂ)) = 1 := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination (1 / 2 : ℂ) * h

/-- The two possible values of the next unprocessed bit cancel at output one. -/
theorem stage_pair (dim base n i x : Nat) (bg : Nat → Bool)
    (hfit : base + n ≤ dim) (hi : i < n) :
    stageMat dim base i *
        (bketOver bg dim base n (2 ^ i * (2 * x)) +
          bketOver bg dim base n (2 ^ i * (2 * x + 1))) =
      (2 * (Real.sqrt 2 / 2 : ℂ)) •
        bketOver bg dim base n (2 ^ (i + 1) * x) := by
  have he := stage_step_over dim base n i bg hfit hi 0 (2 * x) (by positivity)
  have ho := stage_step_over dim base n i bg hfit hi 0 (2 * x + 1) (by positivity)
  have hbe : Nat.testBit (2 * x) 0 = false := by
    simp [Nat.testBit_eq_decide_div_mod_eq]
  have hbo : Nat.testBit (2 * x + 1) 0 = true := by
    simp [Nat.testBit_eq_decide_div_mod_eq]
  simp only [Nat.zero_add, hbe, hbo, bnat, Bool.false_eq_true, if_false, if_true,
    Nat.zero_mul, Nat.one_mul, ph_zero, ph_half, mul_one, mul_neg_one] at he ho
  have hdiv : (2 * x + 1) / 2 = x := by omega
  have hdiv' : (2 * x) / 2 = x := by omega
  rw [hdiv'] at he
  rw [hdiv] at ho
  rw [Matrix.mul_add, he, ho]
  module

/-- Zero in the processed prefix; uniform amplitudes in the remaining suffix. -/
noncomputable def remaining (dim base n i : Nat) (bg : Nat → Bool) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  (Real.sqrt 2 / 2 : ℂ) ^ (n - i) •
    ∑ x ∈ Finset.range (2 ^ (n - i)), bketOver bg dim base n (2 ^ i * x)

/-- The loop starts at the repository's existing Hadamard-band output. -/
theorem remaining_initial (dim base n : Nat) (bg : Nat → Bool)
    (hfit : base + n ≤ dim) (hbg : ∀ i, i < n → bg (base + i) = false) :
    remaining dim base n 0 bg =
      FormalRV.QParam.Ex1.bandMat dim base n * f_to_vec dim bg := by
  rw [FormalRV.QParam.Ex1.bandMat_on_band_zero dim base bg n hfit hbg]
  simp only [remaining, Nat.sub_zero, pow_zero, Nat.one_mul, bketOver]

theorem remaining_step (dim base n i : Nat) (bg : Nat → Bool)
    (hfit : base + n ≤ dim) (hi : i < n) :
    stageMat dim base i * remaining dim base n i bg =
      remaining dim base n (i + 1) bg := by
  have hlen : n - i = (n - (i + 1)) + 1 := by omega
  unfold remaining
  rw [Matrix.mul_smul, hlen,
    show 2 ^ (n - (i + 1) + 1) = 2 * 2 ^ (n - (i + 1)) by ring,
    sum_pairs, Matrix.mul_sum]
  simp_rw [stage_pair dim base n i _ bg hfit hi]
  rw [← Finset.smul_sum, smul_smul, pow_succ]
  congr 1
  rw [mul_assoc, twice_half_square, mul_one]

theorem ladder_uniform (dim base n : Nat) (bg : Nat → Bool)
    (hfit : base + n ≤ dim) :
    ∀ i, i ≤ n → ascMat (stageMat dim base) i * remaining dim base n 0 bg =
      remaining dim base n i bg := by
  intro i
  induction i with
  | zero => intro _; rw [ascMat_zero, Matrix.one_mul]
  | succ i ih =>
      intro hi
      rw [ascMat_succ, Matrix.mul_assoc, ih (by omega),
        remaining_step dim base n i bg hfit (by omega)]

theorem ladder_uniform_zero (dim base n : Nat) (bg : Nat → Bool)
    (hfit : base + n ≤ dim) :
    ascMat (stageMat dim base) n * remaining dim base n 0 bg =
      bketOver bg dim base n 0 := by
  rw [ladder_uniform dim base n bg hfit n (le_refl n)]
  simp [remaining]

/-- Writing zero over a band already known to be zero preserves the background. -/
theorem zero_band_background (base n : Nat) (bg : Nat → Bool)
    (hbg : ∀ i, i < n → bg (base + i) = false) :
    FormalRV.QParam.Ex1W.bandOverW bg (fun i ↦ base + i) n 0 = bg := by
  funext w
  by_cases hw : ∃ i, i < n ∧ w = base + i
  · obtain ⟨i, hi, rfl⟩ := hw
    rw [FormalRV.QParam.Ex1W.bandOverW_at bg (fun i ↦ base + i) 0 n i hi
      (fun a b _ _ hab ↦ Nat.add_left_cancel hab), hbg i hi]
    simp
  · exact FormalRV.QParam.Ex1W.bandOverW_off bg (fun i ↦ base + i) 0 n w
      (fun i hi he ↦ hw ⟨i, hi, he⟩)

theorem ladder_after_hadamards (dim base n : Nat) (bg : Nat → Bool)
    (hfit : base + n ≤ dim) (hbg : ∀ i, i < n → bg (base + i) = false) :
    ascMat (stageMat dim base) n *
        (FormalRV.QParam.Ex1.bandMat dim base n * f_to_vec dim bg) = f_to_vec dim bg := by
  rw [← remaining_initial dim base n bg hfit hbg, ladder_uniform_zero dim base n bg hfit,
    bketOver, zero_band_background base n bg hbg]

#verify_clean stage_pair
#verify_clean remaining_initial
#verify_clean remaining_step
#verify_clean ladder_uniform_zero
#verify_clean ladder_after_hadamards

end FormalRV.QParamSpec.BasisIQFTUniform
