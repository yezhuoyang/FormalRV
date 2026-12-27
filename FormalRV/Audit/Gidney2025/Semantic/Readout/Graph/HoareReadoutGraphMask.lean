import FormalRV.QParamSpec.Basis.Rail

/-!
# Algebra of the readout mask

This module gives the algebra of the mask authored in the coherent readout row: `mask` is `1` on labels
clean on the data and record bands (`Clean`) and `0` elsewhere (`mask_eq`, `mask_nonzero_iff`), so a masked
sum is the sum over the clean members (`masked_sum`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphMask

open scoped BigOperators Classical

def Clean (W base stride cb : Nat) (f : Nat → Bool) : Prop :=
  ∀ k < W, f (base + stride * k) = false ∧ f (cb + k) = false

noncomputable def mask (W base stride cb : Nat) (f : Nat → Bool) : ℂ :=
  ∏ k ∈ Finset.range W,
    (1 - (if f (base + stride * k) then 1 else 0)) *
      (1 - (if f (cb + k) then 1 else 0))

theorem mask_eq (W base stride cb : Nat) (f : Nat → Bool) :
    mask W base stride cb f = if Clean W base stride cb f then 1 else 0 := by
  by_cases h : Clean W base stride cb f
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro k hk
    have hh := h k (Finset.mem_range.mp hk)
    simp only [hh.1, hh.2, Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one]
  · rw [ite_eq_right h]
    unfold Clean at h
    push_neg at h
    obtain ⟨k, hk, hh⟩ := h
    apply Finset.prod_eq_zero_iff.mpr
    refine ⟨k, Finset.mem_range.mpr hk, ?_⟩
    cases hd : f (base + stride * k) <;> cases hr : f (cb + k) <;> simp_all

theorem mask_nonzero_iff (W base stride cb : Nat) (f : Nat → Bool) :
    mask W base stride cb f ≠ 0 ↔ Clean W base stride cb f := by
  rw [mask_eq]
  split_ifs <;> simp_all

theorem masked_sum {I M : Type*} [AddCommMonoid M] [Module ℂ M]
    (W base stride cb : Nat) (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (v : I → M) :
    ∑ z ∈ S, (a z * mask W base stride cb (f z)) • v z =
      ∑ z ∈ S.filter (fun z ↦ Clean W base stride cb (f z)), a z • v z := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  rw [mask_eq]
  split_ifs <;> simp

#verify_clean mask_eq
#verify_clean mask_nonzero_iff
#verify_clean masked_sum

end ReadoutGraphMask

end FormalRV.Audit.Gidney2025
