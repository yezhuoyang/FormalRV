import FormalRV.Shor.MainAlgorithm.QuantumAndContinuedFractions.QuantumPrimitives
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import FormalRV.Verifier.ProofGate

/-!
# Perturbation bounds for Born events of pure states

This module proves dimension-independent perturbation bounds for the finite diagonal Born sums of
existing pure state vectors. The squared change of any diagonal Born event is at most the squared vector
distance (`born_event_sub_sq_le`), so the event probability is Lipschitz with constant one
(`born_event_sub_le_sqrt`, `born_event_sub_le_twice_sqrt`); a shared isometry transports the bound
(`sum_normSq_isometry`, `born_event_isometry_sub_sq_le`), and `probability_of_outcome_event_sub_le_sqrt`
applies it to the existing Born probability meaning. Normalization lets the event and its complement
cancel before applying Cauchy--Schwarz. No trace-distance semantics or output distribution is introduced
here.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisPureEventDistance

open scoped BigOperators
open FormalRV.SQIRPort (QState)

private theorem sum_real_dot_sq_le {ι : Type*} [Fintype ι] (f g : ι → ℂ) :
    (∑ i, ((f i).re * (g i).re + (f i).im * (g i).im)) ^ 2 ≤
      (∑ i, Complex.normSq (f i)) * ∑ i, Complex.normSq (g i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι ⊕ ι))
    (Sum.elim (fun i ↦ (f i).re) (fun i ↦ (f i).im))
    (Sum.elim (fun i ↦ (g i).re) (fun i ↦ (g i).im))
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Complex.normSq_apply,
    Finset.sum_add_distrib, pow_two] using! h

private theorem sum_signed_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (event : Finset ι) (r : ι → ℝ) :
    (∑ i, if i ∈ event then r i else -r i) =
      2 * (∑ i ∈ event, r i) - ∑ i, r i := by
  have hp : ∀ i, (if i ∈ event then r i else -r i) =
      2 * (if i ∈ event then r i else 0) - r i := by
    intro i
    split_ifs <;> ring
  simp_rw [hp]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The squared change in any diagonal Born event is at most the squared vector distance.
The constant is one because both states are normalized and the complementary event cancels. -/
theorem born_event_sub_sq_le {n : Nat} (event : Finset (Fin n)) (ψ φ : QState n)
    (hψ : ∑ i, Complex.normSq (ψ i 0) = 1)
    (hφ : ∑ i, Complex.normSq (φ i 0) = 1) :
    ((∑ i ∈ event, Complex.normSq (ψ i 0)) -
      ∑ i ∈ event, Complex.normSq (φ i 0)) ^ 2 ≤
        ∑ i, Complex.normSq (ψ i 0 - φ i 0) := by
  classical
  let f : Fin n → ℂ := fun i ↦ ψ i 0 - φ i 0
  let g : Fin n → ℂ := fun i ↦
    if i ∈ event then ψ i 0 + φ i 0 else -(ψ i 0 + φ i 0)
  have hd := sum_real_dot_sq_le f g
  have hdot : (∑ i, ((f i).re * (g i).re + (f i).im * (g i).im)) =
      2 * ((∑ i ∈ event, Complex.normSq (ψ i 0)) -
        ∑ i ∈ event, Complex.normSq (φ i 0)) := by
    have hp : ∀ i, (f i).re * (g i).re + (f i).im * (g i).im =
        if i ∈ event then Complex.normSq (ψ i 0) - Complex.normSq (φ i 0)
          else -(Complex.normSq (ψ i 0) - Complex.normSq (φ i 0)) := by
      intro i
      dsimp [f, g]
      split_ifs <;> simp only [Complex.add_re, Complex.neg_re,
        Complex.add_im, Complex.neg_im, Complex.normSq_apply] <;> ring
    simp_rw [hp]
    rw [sum_signed_eq]
    simp only [Finset.sum_sub_distrib, hψ, hφ, sub_self, sub_zero]
  have hg : (∑ i, Complex.normSq (g i)) =
      ∑ i, Complex.normSq (ψ i 0 + φ i 0) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [g]
    split_ifs <;> simp only [Complex.normSq_neg]
  have hpar : (∑ i, Complex.normSq (ψ i 0 + φ i 0)) +
      (∑ i, Complex.normSq (f i)) = 4 := by
    rw [← Finset.sum_add_distrib]
    have hp : ∀ i, Complex.normSq (ψ i 0 + φ i 0) + Complex.normSq (f i) =
        2 * Complex.normSq (ψ i 0) + 2 * Complex.normSq (φ i 0) := by
      intro i
      dsimp [f]
      rw [Complex.normSq_add, Complex.normSq_sub]
      ring
    simp_rw [hp]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hψ, hφ]
    norm_num
  have hf0 : 0 ≤ ∑ i, Complex.normSq (f i) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  rw [hdot, hg] at hd
  have hle : (∑ i, Complex.normSq (f i)) *
      (∑ i, Complex.normSq (ψ i 0 + φ i 0)) ≤
        (∑ i, Complex.normSq (f i)) * 4 := by
    exact mul_le_mul_of_nonneg_left (by linarith) hf0
  have hbound := hd.trans hle
  dsimp [f] at hbound
  nlinarith

/-- The diagonal Born-event probability is Lipschitz with constant one in vector distance. -/
theorem born_event_sub_le_sqrt {n : Nat} (event : Finset (Fin n)) (ψ φ : QState n)
    (hψ : ∑ i, Complex.normSq (ψ i 0) = 1)
    (hφ : ∑ i, Complex.normSq (φ i 0) = 1) :
    |(∑ i ∈ event, Complex.normSq (ψ i 0)) -
      ∑ i ∈ event, Complex.normSq (φ i 0)| ≤
        Real.sqrt (∑ i, Complex.normSq (ψ i 0 - φ i 0)) := by
  apply Real.le_sqrt_of_sq_le
  simpa only [sq_abs] using! born_event_sub_sq_le event ψ φ hψ hφ

/-- A squared vector discrepancy of at most `2*δ` fits a conservative `2*sqrt δ` budget. -/
theorem born_event_sub_le_twice_sqrt {n : Nat} (event : Finset (Fin n))
    (ψ φ : QState n) (δ : ℝ) (hδ : 0 ≤ δ)
    (hψ : ∑ i, Complex.normSq (ψ i 0) = 1)
    (hφ : ∑ i, Complex.normSq (φ i 0) = 1)
    (hd : (∑ i, Complex.normSq (ψ i 0 - φ i 0)) ≤ 2 * δ) :
    |(∑ i ∈ event, Complex.normSq (ψ i 0)) -
      ∑ i ∈ event, Complex.normSq (φ i 0)| ≤ 2 * Real.sqrt δ := by
  have hb := (born_event_sub_sq_le event ψ φ hψ hφ).trans hd
  have hs := Real.sq_sqrt hδ
  have hn := Real.sqrt_nonneg δ
  have ha := sq_abs ((∑ i ∈ event, Complex.normSq (ψ i 0)) -
    ∑ i ∈ event, Complex.normSq (φ i 0))
  nlinarith

private theorem inner_self_re {n : Nat} (ψ : Matrix (Fin n) (Fin 1) ℂ) :
    ((ψ.conjTranspose * ψ) 0 0).re = ∑ i, Complex.normSq (ψ i 0) := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-- An existing matrix isometry preserves the squared norm of every column vector. -/
theorem sum_normSq_isometry {m n : Nat} (U : Matrix (Fin m) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (ψ : Matrix (Fin n) (Fin 1) ℂ) :
    (∑ i, Complex.normSq ((U * ψ) i 0)) = ∑ i, Complex.normSq (ψ i 0) := by
  rw [← inner_self_re (U * ψ), ← inner_self_re ψ]
  have hm : (U * ψ).conjTranspose * (U * ψ) = ψ.conjTranspose * ψ := by
    calc
      _ = ψ.conjTranspose * (U.conjTranspose * U) * ψ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]
  rw [hm]

/-- A shared isometry transports the event bound to the vectors before that isometry. -/
theorem born_event_isometry_sub_sq_le {m n : Nat} (event : Finset (Fin m))
    (U : Matrix (Fin m) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (ψ φ : Matrix (Fin n) (Fin 1) ℂ) (hψ : ∑ i, Complex.normSq (ψ i 0) = 1)
    (hφ : ∑ i, Complex.normSq (φ i 0) = 1) :
    ((∑ i ∈ event, Complex.normSq ((U * ψ) i 0)) -
      ∑ i ∈ event, Complex.normSq ((U * φ) i 0)) ^ 2 ≤
        ∑ i, Complex.normSq (ψ i 0 - φ i 0) := by
  have hp : (∑ i, Complex.normSq ((U * ψ) i 0)) = 1 := by
    rw [sum_normSq_isometry U hU, hψ]
  have hq : (∑ i, Complex.normSq ((U * φ) i 0)) = 1 := by
    rw [sum_normSq_isometry U hU, hφ]
  have hb := born_event_sub_sq_le event (U * ψ) (U * φ) hp hq
  have hd : (∑ i, Complex.normSq ((U * ψ) i 0 - (U * φ) i 0)) =
      ∑ i, Complex.normSq (ψ i 0 - φ i 0) := by
    change (∑ i, Complex.normSq ((U * ψ - U * φ) i 0)) =
      ∑ i, Complex.normSq ((ψ - φ) i 0)
    rw [← Matrix.mul_sub, sum_normSq_isometry U hU]
  exact hd ▸ hb

/-- The vector-sum estimate applies to the repository's existing Born probability meaning. -/
theorem probability_of_outcome_event_sub_le_sqrt {n : Nat}
    (event : Finset (Fin n)) (ψ φ : QState n)
    (hψ : FormalRV.Framework.Pure_State_Vector ψ)
    (hφ : FormalRV.Framework.Pure_State_Vector φ) :
    |(∑ i ∈ event, FormalRV.Framework.probability_of_outcome
        (FormalRV.Framework.basis_vector n i.val) ψ) -
      ∑ i ∈ event, FormalRV.Framework.probability_of_outcome
        (FormalRV.Framework.basis_vector n i.val) φ| ≤
          Real.sqrt (∑ i, Complex.normSq (ψ i 0 - φ i 0)) := by
  have hb : ∀ (ξ : QState n) (i : Fin n),
      FormalRV.Framework.probability_of_outcome
        (FormalRV.Framework.basis_vector n i.val) ξ = Complex.normSq (ξ i 0) := by
    intro ξ i
    exact FormalRV.Framework.probability_of_outcome_basis_apply n i.val i.isLt ξ
  simp_rw [hb]
  exact born_event_sub_le_sqrt event ψ φ hψ hφ

#verify_clean born_event_sub_sq_le
#verify_clean born_event_sub_le_sqrt
#verify_clean born_event_sub_le_twice_sqrt
#verify_clean sum_normSq_isometry
#verify_clean born_event_isometry_sub_sq_le
#verify_clean probability_of_outcome_event_sub_le_sqrt

end FormalRV.QParamSpec.BasisPureEventDistance
