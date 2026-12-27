import FormalRV.Shor.MainAlgorithm.QuantumAndContinuedFractions.QuantumPrimitives
import Mathlib.Data.Finset.SymmDiff
import FormalRV.Verifier.ProofGate

/-!
# Support bounds for equal-amplitude states under permutations

This module gives finite support bounds for equal-amplitude states under permutations, using the
existing column-vector state type. Symmetric-difference counts obey a triangle inequality, are preserved
by permutations and accumulate over steps (`card_symmDiff_triangle`, `card_symmDiff_image_perm`,
`card_symmDiff_add_twice_inter`, `card_symmDiff_le_step_sum`); for equal amplitudes they give the exact
squared distance and overlap (`sum_normSq_sub_eq_card_symmDiff`, `inner_eq_card_inter`,
`inner_re_eq_one_sub_discrepancy`, `sum_normSq_sub_le_step_sum`). A circuit application must still
establish its permutation action and the per-step support discrepancy; neither is an assumed output
distribution.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisPermutationOverlap

open scoped BigOperators symmDiff
open FormalRV.SQIRPort (QState)

/-- Symmetric-difference size obeys a triangle inequality without a square-root loss. -/
theorem card_symmDiff_triangle {α : Type*} [DecidableEq α] (s t u : Finset α) :
    (s ∆ u).card ≤ (s ∆ t).card + (t ∆ u).card :=
  (Finset.card_le_card (symmDiff_triangle s t u)).trans (Finset.card_union_le _ _)

/-- Applying the same permutation preserves the number of disagreeing basis labels. -/
theorem card_symmDiff_image_perm {α : Type*} [DecidableEq α]
    (p : Equiv.Perm α) (s t : Finset α) :
    (s.image p ∆ t.image p).card = (s ∆ t).card := by
  rw [← Finset.image_symmDiff s t p.injective]
  exact Finset.card_image_of_injective _ p.injective

/-- The discrepancy and common support partition two finite supports exactly. -/
theorem card_symmDiff_add_twice_inter {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have hs := Finset.card_sdiff_add_card_inter s t
  have ht := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at ht
  rw [symmDiff_def, Finset.sup_eq_union,
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  omega

/-- Per-step discrepancies accumulate as counts of basis labels, before taking any norms. -/
theorem card_symmDiff_le_step_sum {α : Type*} [DecidableEq α]
    (physical ideal : Nat → Finset α) (p : Nat → Equiv.Perm α) (error : Nat → Nat)
    (hzero : physical 0 = ideal 0)
    (hphysical : ∀ k, physical (k + 1) = (physical k).image (p k))
    (hstep : ∀ k, ((ideal k).image (p k) ∆ ideal (k + 1)).card ≤ error k)
    (k : Nat) :
    (physical k ∆ ideal k).card ≤ ∑ i ∈ Finset.range k, error i := by
  induction k with
  | zero => simp [hzero]
  | succ k ih =>
    calc
      (physical (k + 1) ∆ ideal (k + 1)).card ≤
          (physical (k + 1) ∆ (ideal k).image (p k)).card +
            ((ideal k).image (p k) ∆ ideal (k + 1)).card :=
        card_symmDiff_triangle _ _ _
      _ = (physical k ∆ ideal k).card +
          ((ideal k).image (p k) ∆ ideal (k + 1)).card := by
        rw [hphysical, card_symmDiff_image_perm]
      _ ≤ (∑ i ∈ Finset.range k, error i) + error k := Nat.add_le_add ih (hstep k)
      _ = ∑ i ∈ Finset.range (k + 1), error i := (Finset.sum_range_succ _ _).symm

/-- The exact squared vector distance is the support discrepancy times one amplitude's weight. -/
theorem sum_normSq_sub_eq_card_symmDiff {n : Nat} (s t : Finset (Fin n))
    (φ ψ : QState n) (c : ℂ)
    (hφ : ∀ i, φ i 0 = if i ∈ s then c else 0)
    (hψ : ∀ i, ψ i 0 = if i ∈ t then c else 0) :
    (∑ i, Complex.normSq (φ i 0 - ψ i 0)) =
      ((s ∆ t).card : ℝ) * Complex.normSq c := by
  classical
  have hpoint : ∀ i, Complex.normSq (φ i 0 - ψ i 0) =
      if i ∈ s ∆ t then Complex.normSq c else 0 := by
    intro i
    rw [hφ, hψ]
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
      simp [hs, ht, Finset.mem_symmDiff]
  simp_rw [hpoint]
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]

/-- Equal amplitudes make the exact inner product proportional to the support intersection. -/
theorem inner_eq_card_inter {n : Nat} (s t : Finset (Fin n))
    (φ ψ : QState n) (c : ℂ)
    (hφ : ∀ i, φ i 0 = if i ∈ s then c else 0)
    (hψ : ∀ i, ψ i 0 = if i ∈ t then c else 0) :
    (∑ i, starRingEnd ℂ (φ i 0) * ψ i 0) =
      ((s ∩ t).card : ℂ) * (Complex.normSq c : ℂ) := by
  classical
  have hpoint : ∀ i, starRingEnd ℂ (φ i 0) * ψ i 0 =
      if i ∈ s ∩ t then (Complex.normSq c : ℂ) else 0 := by
    intro i
    rw [hφ, hψ]
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
      simp [hs, ht, Complex.mul_conj, mul_comm]
  simp_rw [hpoint]
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]

/-- For normalized equal-amplitude supports, overlap is one minus half the discrepancy fraction. -/
theorem inner_re_eq_one_sub_discrepancy {n L : Nat} (s t : Finset (Fin n))
    (φ ψ : QState n) (c : ℂ) (hL : 0 < L) (hs : s.card = L) (ht : t.card = L)
    (hc : Complex.normSq c = 1 / (L : ℝ))
    (hφ : ∀ i, φ i 0 = if i ∈ s then c else 0)
    (hψ : ∀ i, ψ i 0 = if i ∈ t then c else 0) :
    (∑ i, starRingEnd ℂ (φ i 0) * ψ i 0).re =
      1 - ((s ∆ t).card : ℝ) / (2 * L) := by
  rw [inner_eq_card_inter s t φ ψ c hφ hψ]
  have hcount : ((s ∆ t).card : ℝ) + 2 * (s ∩ t).card = 2 * L := by
    exact_mod_cast (by simpa [hs, ht, two_mul] using! card_symmDiff_add_twice_inter s t)
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
  simp only [Complex.mul_re, Complex.natCast_re, Complex.ofReal_re, Complex.natCast_im,
    Complex.ofReal_im, mul_zero, sub_zero, hc]
  field_simp
  nlinarith

/-- The finite-set estimate yields a squared vector-error bound directly, without summing norms. -/
theorem sum_normSq_sub_le_step_sum {n : Nat}
    (physical ideal : Nat → Finset (Fin n)) (p : Nat → Equiv.Perm (Fin n))
    (error : Nat → Nat) (hzero : physical 0 = ideal 0)
    (hphysical : ∀ k, physical (k + 1) = (physical k).image (p k))
    (hstep : ∀ k, ((ideal k).image (p k) ∆ ideal (k + 1)).card ≤ error k)
    (k : Nat) (φ ψ : QState n) (c : ℂ)
    (hφ : ∀ i, φ i 0 = if i ∈ physical k then c else 0)
    (hψ : ∀ i, ψ i 0 = if i ∈ ideal k then c else 0) :
    (∑ i, Complex.normSq (φ i 0 - ψ i 0)) ≤
      (∑ i ∈ Finset.range k, (error i : ℝ)) * Complex.normSq c := by
  rw [sum_normSq_sub_eq_card_symmDiff _ _ φ ψ c hφ hψ]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg c)
  exact_mod_cast card_symmDiff_le_step_sum physical ideal p error hzero hphysical hstep k

#verify_clean card_symmDiff_triangle
#verify_clean card_symmDiff_image_perm
#verify_clean card_symmDiff_add_twice_inter
#verify_clean card_symmDiff_le_step_sum
#verify_clean sum_normSq_sub_eq_card_symmDiff
#verify_clean inner_eq_card_inter
#verify_clean inner_re_eq_one_sub_discrepancy
#verify_clean sum_normSq_sub_le_step_sum

end FormalRV.QParamSpec.BasisPermutationOverlap
