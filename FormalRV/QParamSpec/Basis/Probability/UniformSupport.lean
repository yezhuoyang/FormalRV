import FormalRV.QParamSpec.Basis.BasisAct

/-!
# Equal-amplitude sums of computational basis vectors

This module studies equal-amplitude finite sums of the existing computational basis vectors.
Injective physical labels give exact support coefficients and normalization (`basis_sum_coeff`,
`family_coeff`, `family_normSq`, `family_normalized`), and a proved physical permutation transports
them (`family_after_permutation`). These are algebraic properties of `f_to_vec`, not an alternative
definition of a quantum state.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisUniformSupport

open scoped BigOperators Classical
open FormalRV.Framework

/-- A finite sum of distinct computational basis vectors has its coefficient
exactly on the selected support. -/
theorem basis_sum_coeff {n : Nat} (S : Finset (Fin n)) (c : ℂ) (i : Fin n) :
    (∑ j ∈ S, c • basis_vector n j.val) i 0 = if i ∈ S then c else 0 := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, basis_vector_apply,
    mul_ite, mul_one, mul_zero, ← Fin.ext_iff]
  simp

/-- An injective family of actual basis assignments has no accidental coherent
collisions; the support entries all carry precisely the common amplitude. -/
theorem family_coeff {α : Type*} (dim : Nat) (S : Finset α) (F : α → Nat → Bool)
    (c : ℂ)
    (hinj : Set.InjOn (fun a ↦ funbool_to_nat dim (F a)) (S : Set α))
    (i : Fin (2 ^ dim)) :
    (∑ a ∈ S, c • f_to_vec dim (F a)) i 0 =
      if i ∈ S.image (fun a ↦
        (⟨funbool_to_nat dim (F a), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) then c else 0 := by
  have hi : Set.InjOn (fun a ↦
      (⟨funbool_to_nat dim (F a), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) (S : Set α) := by
    intro a ha b hb hab
    exact hinj ha hb (congrArg Fin.val hab)
  rw [← basis_sum_coeff]
  rw [Finset.sum_image hi]
  rfl

/-- Summing the squared coefficients counts the injective family exactly. -/
theorem family_normSq {α : Type*} (dim : Nat) (S : Finset α) (F : α → Nat → Bool)
    (c : ℂ) (hinj : Set.InjOn (fun a ↦ funbool_to_nat dim (F a)) (S : Set α)) :
    (∑ i, Complex.normSq ((∑ a ∈ S, c • f_to_vec dim (F a)) i 0)) =
      (S.card : ℝ) * Complex.normSq c := by
  simp_rw [family_coeff dim S F c hinj]
  have hi : Set.InjOn (fun a ↦
      (⟨funbool_to_nat dim (F a), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) (S : Set α) := by
    intro a ha b hb hab
    exact hinj ha hb (congrArg Fin.val hab)
  simp only [apply_ite Complex.normSq, Complex.normSq_zero]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, Finset.card_image_iff.mpr hi]

/-- The usual inverse-cardinality amplitude weight normalizes the actual finite sum. -/
theorem family_normalized {α : Type*} (dim : Nat) (S : Finset α) (F : α → Nat → Bool)
    (c : ℂ) (hS : 0 < S.card)
    (hinj : Set.InjOn (fun a ↦ funbool_to_nat dim (F a)) (S : Set α))
    (hc : Complex.normSq c = 1 / (S.card : ℝ)) :
    (∑ i, Complex.normSq ((∑ a ∈ S, c • f_to_vec dim (F a)) i 0)) = 1 := by
  rw [family_normSq dim S F c hinj, hc]
  have h : (S.card : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
  exact mul_one_div_cancel h

/-- A proved physical permutation transports the support coefficients and preserves
normalization of the explicit finite family. No output-state property is assumed. -/
theorem family_after_permutation {α : Type*} (dim : Nat) (S : Finset α)
    (F G : α → Nat → Bool) (c : ℂ) (p : Equiv.Perm (Fin (2 ^ dim)))
    (hS : 0 < S.card)
    (hinj : Set.InjOn (fun a ↦ funbool_to_nat dim (F a)) (S : Set α))
    (hc : Complex.normSq c = 1 / (S.card : ℝ))
    (hact : ∀ a ∈ S, p ⟨funbool_to_nat dim (F a), funbool_to_nat_lt dim _⟩ =
      ⟨funbool_to_nat dim (G a), funbool_to_nat_lt dim _⟩) :
    (∀ i, (∑ a ∈ S, c • f_to_vec dim (G a)) i 0 =
      if i ∈ (S.image (fun a ↦
        (⟨funbool_to_nat dim (F a), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim)))).image p
      then c else 0) ∧
    (∑ i, Complex.normSq ((∑ a ∈ S, c • f_to_vec dim (G a)) i 0)) = 1 := by
  have hi : Set.InjOn (fun a ↦ funbool_to_nat dim (G a)) (S : Set α) := by
    intro a ha b hb hab
    apply hinj ha hb
    have h := p.injective ((hact a ha).trans ((Fin.ext hab).trans (hact b hb).symm))
    exact congrArg Fin.val h
  have hs : S.image (fun a ↦
      (⟨funbool_to_nat dim (G a), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) =
      (S.image (fun a ↦
        (⟨funbool_to_nat dim (F a), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim)))).image p := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    exact (hact a ha).symm
  constructor
  · intro i
    rw [family_coeff dim S G c hi, hs]
  · exact family_normalized dim S G c hS hi hc

#verify_clean basis_sum_coeff
#verify_clean family_coeff
#verify_clean family_normSq
#verify_clean family_normalized
#verify_clean family_after_permutation

end FormalRV.QParamSpec.BasisUniformSupport
