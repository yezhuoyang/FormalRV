import FormalRV.QParamSpec.Basis.Phase.PhaseTable
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
# Packed algebraic-normal-form coefficients of the phase table

The source phase table packs algebraic-normal-form coefficients into natural-number words. This module
connects that representation to the existing finite-set inversion theorem: `mem_bitIndices_iff_testBit`,
`bitIndices_subset_range_iff`, `sum_range_bitsets` and `bitIndices_subset_iff` relate bit indices to
subsets, `range_coefficient_eq_anf` and `range_anf_evaluation` recover the truth bits from the subset
coefficients, and `packed_testBit_iff` shows that packing bit coefficients introduces no carries. It
introduces no circuit or probability semantics.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisPhaseTable

open Finset

theorem mem_bitIndices_iff_testBit (n j : Nat) :
    j ∈ equivBitIndices n ↔ n.testBit j = true := by
  change j ∈ n.bitIndices.toFinset ↔ _
  simp only [List.mem_toFinset]
  induction n using Nat.binaryRec generalizing j with
  | zero => simp
  | bit b n ih =>
    cases b <;> cases j with
    | zero => simp [Nat.bitIndices_bit_false, Nat.bitIndices_bit_true]
    | succ j =>
      simpa only [Nat.bitIndices_bit_false, Nat.bitIndices_bit_true, List.mem_cons,
        List.mem_map, Nat.testBit_bit_succ, Nat.succ_ne_zero, false_or,
        Nat.add_one_inj, exists_eq_right] using! ih j

theorem bitIndices_subset_range_iff (n w : Nat) :
    equivBitIndices n ⊆ range w ↔ n < 2 ^ w := by
  constructor
  · intro h
    rw [← twoPowSum_toFinset_bitIndices n]
    exact Nat.geomSum_lt (by decide) (fun i hi ↦ mem_range.mp (h hi))
  · intro hn i hi
    have hi' : i ∈ n.bitIndices := List.mem_toFinset.mp hi
    have hp := (Nat.two_pow_le_of_mem_bitIndices hi').trans_lt hn
    exact mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide)).mp hp)

theorem sum_range_bitsets {M : Type*} [AddCommMonoid M] (w : Nat)
    (f : Finset Nat → M) :
    (∑ n ∈ range (2 ^ w), f (equivBitIndices n)) =
      ∑ s ∈ (range w).powerset, f s := by
  refine sum_bij (fun n _ ↦ equivBitIndices n) ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_powerset.mpr ((bitIndices_subset_range_iff n w).mpr (mem_range.mp hn))
  · intro a _ b _ h
    exact equivBitIndices.injective h
  · intro s hs
    refine ⟨equivBitIndices.symm s, ?_, by simp⟩
    apply mem_range.mpr
    apply (bitIndices_subset_range_iff _ w).mp
    simpa using! mem_powerset.mp hs
  · intros
    rfl

theorem bitIndices_subset_iff (a s : Nat) :
    equivBitIndices s ⊆ equivBitIndices a ↔
      ∀ j, s.testBit j = true → a.testBit j = true := by
  simp only [Finset.subset_iff, mem_bitIndices_iff_testBit]

theorem range_coefficient_eq_anf (w : Nat) (truth : Nat → ZMod 2) (s : Nat)
    (hs : s < 2 ^ w) :
    (∑ a ∈ range (2 ^ w),
      if equivBitIndices a ⊆ equivBitIndices s then truth a else 0) =
      anf (fun t ↦ truth (equivBitIndices.symm t)) (equivBitIndices s) := by
  have hsum := sum_range_bitsets w (fun t ↦
    if t ⊆ equivBitIndices s then truth (equivBitIndices.symm t) else 0)
  simp only [Equiv.symm_apply_apply] at hsum
  rw [hsum, ← sum_filter]
  have hf : (range w).powerset.filter (fun t ↦ t ⊆ equivBitIndices s) =
      (equivBitIndices s).powerset := by
    ext t
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨h.trans ((bitIndices_subset_range_iff s w).mpr hs), h⟩⟩
  rw [hf]
  rfl

/-- Natural-number selectors recover the truth bit using the same subset coefficients as
the finite-set ANF theorem. The direction of the two subset tests is intentional. -/
theorem range_anf_evaluation (w : Nat) (truth : Nat → ZMod 2) (address : Nat)
    (ha : address < 2 ^ w) :
    (∑ s ∈ range (2 ^ w), if equivBitIndices s ⊆ equivBitIndices address then
      (∑ a ∈ range (2 ^ w),
        if equivBitIndices a ⊆ equivBitIndices s then truth a else 0) else 0) =
      truth address := by
  have h := anf_evaluation (fun t ↦ truth (equivBitIndices.symm t)) (range w)
    (equivBitIndices address) ((bitIndices_subset_range_iff address w).mpr ha)
  rw [← sum_range_bitsets] at h
  simp only [Equiv.symm_apply_apply] at h
  rw [← h]
  apply sum_congr rfl
  intro s hs
  rw [range_coefficient_eq_anf w truth s (mem_range.mp hs)]

/-- Packing coefficients that are bits introduces no carries between the coefficients. -/
theorem packed_testBit_iff (m : Nat) (c : Nat → Nat)
    (hc : ∀ i, i < m → c i < 2) (j : Nat) :
    (∑ i ∈ range m, c i * 2 ^ i).testBit j = true ↔ j < m ∧ c j = 1 := by
  have he : (∑ i ∈ range m, c i * 2 ^ i) =
      equivBitIndices.symm ((range m).filter (fun i ↦ c i = 1)) := by
    change _ = ∑ i ∈ (range m).filter (fun i ↦ c i = 1), 2 ^ i
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    have hb := hc i (mem_range.mp hi)
    have he : c i = 0 ∨ c i = 1 := by omega
    rcases he with he | he <;> simp [he]
  rw [← mem_bitIndices_iff_testBit, he, Equiv.apply_symm_apply]
  simp

#verify_clean mem_bitIndices_iff_testBit
#verify_clean bitIndices_subset_range_iff
#verify_clean sum_range_bitsets
#verify_clean bitIndices_subset_iff
#verify_clean range_coefficient_eq_anf
#verify_clean range_anf_evaluation
#verify_clean packed_testBit_iff

end FormalRV.QParamSpec.BasisPhaseTable
