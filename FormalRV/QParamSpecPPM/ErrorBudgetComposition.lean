import FormalRV.QParamSpecPPM.ApproximateRegionComposition

/-!
Conservative closed budgets for the existing compilation recurrences. A common ceiling on
the locally certified amplification factors turns `errorFoldL` into a power times a sum of
local errors. `ampFoldL` gives the matching continuity bound. Loop lengths and all local
functions remain symbolic; repeated indices and reverse iteration orders are permitted.

The ceiling hypotheses are real proof obligations. This module does not infer them from
synthesis request counts or change what an emitted synthesis-resource bound means.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ErrorBudgetComposition

open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateRegionComposition (ampFoldL)

/-- Include a previously executed prefix. Both the local amplifications and the prefix
error/amplification are nonnegative, as supplied by compilation capsules. -/
theorem errorFoldL_le (ε L K : Nat → ℝ) (xs : List Nat) (A : ℝ) (hA : 1 ≤ A)
    (hε : ∀ k ∈ xs, 0 ≤ ε k)
    (hL : ∀ k ∈ xs, 0 ≤ L k ∧ L k ≤ A)
    (hK : ∀ k ∈ xs, 0 ≤ K k ∧ K k ≤ A)
    (e M : ℝ) (he : 0 ≤ e) (hM : 0 ≤ M) :
    errorFoldL ε L K xs e M ≤ A ^ xs.length * (e + M * (xs.map ε).sum) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  induction xs generalizing e M with
  | nil => simp [errorFoldL]
  | cons k ks ih =>
    have hkε := hε k List.mem_cons_self
    have hkL := hL k List.mem_cons_self
    have hkK := hK k List.mem_cons_self
    have hsε : ∀ j ∈ ks, 0 ≤ ε j := fun j hj ↦ hε j (List.mem_cons_of_mem k hj)
    have hsL : ∀ j ∈ ks, 0 ≤ L j ∧ L j ≤ A :=
      fun j hj ↦ hL j (List.mem_cons_of_mem k hj)
    have hsK : ∀ j ∈ ks, 0 ≤ K j ∧ K j ≤ A :=
      fun j hj ↦ hK j (List.mem_cons_of_mem k hj)
    have hsum : 0 ≤ (ks.map ε).sum := List.sum_nonneg (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact hsε j hj)
    have hstep : L k * e + ε k * M + (K k * M) * (ks.map ε).sum ≤
        A * (e + M * (ε k + (ks.map ε).sum)) := by
      have h₁ := mul_le_mul_of_nonneg_right hkL.2 he
      have h₂ := mul_le_mul_of_nonneg_right hA (mul_nonneg hkε hM)
      have h₃ := mul_le_mul_of_nonneg_right hkK.2 (mul_nonneg hM hsum)
      nlinarith only [h₁, h₂, h₃]
    calc
      errorFoldL ε L K (k :: ks) e M ≤
          A ^ ks.length * (L k * e + ε k * M + (K k * M) * (ks.map ε).sum) :=
        ih hsε hsL hsK _ _
          (add_nonneg (mul_nonneg hkL.1 he) (mul_nonneg hkε hM)) (mul_nonneg hkK.1 hM)
      _ ≤ A ^ ks.length * (A * (e + M * (ε k + (ks.map ε).sum))) :=
        mul_le_mul_of_nonneg_left hstep (pow_nonneg hA0 _)
      _ = A ^ (k :: ks).length * (e + M * ((k :: ks).map ε).sum) := by
        simp only [List.length_cons, List.map_cons, List.sum_cons, pow_succ]
        ring

/-- Standard whole-run budget: the certified ceiling raised to the number of local steps,
multiplied by their total error. No source or target channel equation is an extra premise. -/
theorem errorFoldL_zero_le (ε L K : Nat → ℝ) (xs : List Nat) (A : ℝ) (hA : 1 ≤ A)
    (hε : ∀ k ∈ xs, 0 ≤ ε k)
    (hL : ∀ k ∈ xs, 0 ≤ L k ∧ L k ≤ A)
    (hK : ∀ k ∈ xs, 0 ≤ K k ∧ K k ≤ A) :
    errorFoldL ε L K xs 0 1 ≤ A ^ xs.length * (xs.map ε).sum := by
  simpa only [one_mul, zero_add] using
    errorFoldL_le ε L K xs A hA hε hL hK 0 1 (le_refl 0) zero_le_one

/-- Local written budgets may exceed the actual certificate errors. Their pointwise
domination, together with certified amplification ceilings, is enough for the total budget. -/
theorem errorFoldL_le_budgets (ε δ L K : Nat → ℝ) (xs : List Nat) (A : ℝ) (hA : 1 ≤ A)
    (hε : ∀ k ∈ xs, 0 ≤ ε k) (hδ : ∀ k ∈ xs, ε k ≤ δ k)
    (hL : ∀ k ∈ xs, 0 ≤ L k ∧ L k ≤ A)
    (hK : ∀ k ∈ xs, 0 ≤ K k ∧ K k ≤ A) :
    errorFoldL ε L K xs 0 1 ≤ A ^ xs.length * (xs.map δ).sum :=
  (errorFoldL_zero_le ε L K xs A hA hε hL hK).trans
    (mul_le_mul_of_nonneg_left (List.sum_le_sum hδ) (pow_nonneg (zero_le_one.trans hA) _))

/-- A uniform local error budget gives a compact expression with an explicit step count. -/
theorem errorFoldL_le_uniform (ε L K : Nat → ℝ) (xs : List Nat) (A δ : ℝ) (hA : 1 ≤ A)
    (hε : ∀ k ∈ xs, 0 ≤ ε k ∧ ε k ≤ δ)
    (hL : ∀ k ∈ xs, 0 ≤ L k ∧ L k ≤ A)
    (hK : ∀ k ∈ xs, 0 ≤ K k ∧ K k ≤ A) :
    errorFoldL ε L K xs 0 1 ≤ A ^ xs.length * (xs.length * δ) := by
  have hsum : (xs.map ε).sum ≤ xs.length * δ := by
    simpa only [List.length_map, nsmul_eq_mul] using
      List.sum_le_card_nsmul (xs.map ε) δ (by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact (hε k hk).2)
  exact (errorFoldL_zero_le ε L K xs A hA (fun k hk ↦ (hε k hk).1) hL hK).trans
    (mul_le_mul_of_nonneg_left hsum (pow_nonneg (zero_le_one.trans hA) _))

/-- The existing amplification fold obeys the matching power bound. This applies to the
resource-map continuity fold as well as source/target channel amplification folds. -/
theorem ampFoldL_le (B : Nat → ℝ) (xs : List Nat) (A : ℝ) (hA : 0 ≤ A)
    (hB : ∀ k ∈ xs, 0 ≤ B k ∧ B k ≤ A) (seed : ℝ) (hseed : 0 ≤ seed) :
    ampFoldL B xs seed ≤ A ^ xs.length * seed := by
  induction xs generalizing seed with
  | nil => simp [ampFoldL]
  | cons k ks ih =>
    have hk := hB k List.mem_cons_self
    have ht : ∀ j ∈ ks, 0 ≤ B j ∧ B j ≤ A :=
      fun j hj ↦ hB j (List.mem_cons_of_mem k hj)
    calc
      ampFoldL B (k :: ks) seed ≤ A ^ ks.length * (B k * seed) :=
        ih ht _ (mul_nonneg hk.1 hseed)
      _ ≤ A ^ ks.length * (A * seed) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk.2 hseed) (pow_nonneg hA _)
      _ = A ^ (k :: ks).length * seed := by rw [List.length_cons, pow_succ, mul_assoc]

theorem ampFoldL_one_le (B : Nat → ℝ) (xs : List Nat) (A : ℝ) (hA : 0 ≤ A)
    (hB : ∀ k ∈ xs, 0 ≤ B k ∧ B k ≤ A) :
    ampFoldL B xs 1 ≤ A ^ xs.length := by
  simpa only [mul_one] using ampFoldL_le B xs A hA hB 1 zero_le_one

/-- Direct symbolic-loop form; all local facts are checked at each ordinal `k < n`. -/
theorem range_bounds (ε L K B : Nat → ℝ) (n : Nat) (A : ℝ) (hA : 1 ≤ A)
    (hε : ∀ k < n, 0 ≤ ε k)
    (hL : ∀ k < n, 0 ≤ L k ∧ L k ≤ A)
    (hK : ∀ k < n, 0 ≤ K k ∧ K k ≤ A)
    (hB : ∀ k < n, 0 ≤ B k ∧ B k ≤ A) :
    errorFoldL ε L K (List.range n) 0 1 ≤ A ^ n * ((List.range n).map ε).sum ∧
      ampFoldL B (List.range n) 1 ≤ A ^ n := by
  constructor
  · simpa only [List.length_range] using errorFoldL_zero_le ε L K (List.range n) A hA
      (fun k hk ↦ hε k (List.mem_range.mp hk))
      (fun k hk ↦ hL k (List.mem_range.mp hk)) (fun k hk ↦ hK k (List.mem_range.mp hk))
  · simpa only [List.length_range] using ampFoldL_one_le B (List.range n) A
      (zero_le_one.trans hA) (fun k hk ↦ hB k (List.mem_range.mp hk))

/-- An additive error sum is justified when every local amplification is at most one. -/
theorem errorFoldL_le_sum (ε L K : Nat → ℝ) (xs : List Nat)
    (hε : ∀ k ∈ xs, 0 ≤ ε k)
    (hL : ∀ k ∈ xs, 0 ≤ L k ∧ L k ≤ 1)
    (hK : ∀ k ∈ xs, 0 ≤ K k ∧ K k ≤ 1) :
    errorFoldL ε L K xs 0 1 ≤ (xs.map ε).sum := by
  simpa only [one_pow, one_mul] using errorFoldL_zero_le ε L K xs 1 (le_refl 1) hε hL hK

/-- Two amplifying steps already refute an unqualified sum of local errors. -/
theorem bare_sum_rejected :
    ¬ errorFoldL (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 2) [0, 1] 0 1 ≤
      ([0, 1].map (fun _ ↦ (1 : ℝ))).sum := by
  norm_num [errorFoldL]

#verify_clean errorFoldL_le
#verify_clean errorFoldL_zero_le
#verify_clean errorFoldL_le_budgets
#verify_clean errorFoldL_le_uniform
#verify_clean ampFoldL_le
#verify_clean ampFoldL_one_le
#verify_clean range_bounds
#verify_clean errorFoldL_le_sum
#verify_clean bare_sum_rejected

end FormalRV.QParamSpecPPM.ErrorBudgetComposition
