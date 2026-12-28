import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PowerProduct
import FormalRV.QParamSpec.Basis.Phase.PhaseTablePacking

/-!
# Packed phase-table words and their parity

This module connects the GE source's natural-number phase coefficients and packed words to the
power-product predicate and finite-set ANF inversion (`ppUpto_iff`, `ppUpto_iff_subset`). The
coefficient `phaseCoeffN` is `gePhaseCoeff` as natural arithmetic, and its monomials evaluate to the
original lookup bit (`phaseCoeffN_evaluation`); `phaseWordN` is the word layout of `gePhaseWord`, and
`packed_grid_parity` gives the exact parity of the masked-phase grid on the two power-product registers.
The arithmetic does not assume phase cancellation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.GidneyEkera2021.HoarePhaseTablePacking

open Finset
open FormalRV.QParamSpec.BasisPhaseTable
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.SemanticProof

theorem ppUpto_iff (a s w : Nat) :
    ppUpto a s w = true ↔ ∀ j, j < w → s.testBit j = true → a.testBit j = true := by
  induction w with
  | zero => simp [ppUpto]
  | succ w ih =>
    have hb : ((!s.testBit w || a.testBit w) = true) ↔
        (s.testBit w = true → a.testBit w = true) := by
      cases s.testBit w <;> cases a.testBit w <;> decide
    simp only [ppUpto, Bool.and_eq_true, ih, hb]
    constructor
    · intro h j hj
      by_cases he : j = w
      · subst j; exact h.2
      · exact h.1 j (by omega)
    · intro h
      exact ⟨fun j hj ↦ h j (by omega), h w (by omega)⟩

theorem ppUpto_iff_subset (a s w : Nat) (hs : s < 2 ^ w) :
    ppUpto a s w = true ↔ equivBitIndices s ⊆ equivBitIndices a := by
  rw [ppUpto_iff, bitIndices_subset_iff]
  constructor
  · intro h j hj
    by_cases hw : j < w
    · exact h j hw hj
    · have hz := Nat.testBit_eq_false_of_lt
        (hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega : w ≤ j)))
      rw [hz] at hj
      contradiction
  · intro h j _; exact h j

/-- The coefficient expression authored by `gePhaseCoeff`, as natural arithmetic. -/
def phaseCoeffN (w : Nat) (truth : Nat → Nat) (s : Nat) : Nat :=
  (∑ a ∈ range (2 ^ w), truth a * ppProd s a w) % 2

theorem phaseCoeffN_lt (w : Nat) (truth : Nat → Nat) (s : Nat) :
    phaseCoeffN w truth s < 2 := Nat.mod_lt _ (by decide)

theorem phaseCoeffN_cast (w : Nat) (truth : Nat → Nat) (s : Nat) :
    (phaseCoeffN w truth s : ZMod 2) =
      ∑ a ∈ range (2 ^ w),
        if equivBitIndices a ⊆ equivBitIndices s then (truth a : ZMod 2) else 0 := by
  unfold phaseCoeffN
  rw [ZMod.natCast_mod, Nat.cast_sum]
  simp only [Nat.cast_mul]
  apply sum_congr rfl
  intro a ha
  rw [ppProd_eq]
  have hp := ppUpto_iff_subset s a w (mem_range.mp ha)
  by_cases hb : ppUpto s a w = true
  · rw [ite_eq_left hb, ite_eq_left (hp.mp hb)]
    simp only [Nat.cast_one, mul_one]
  · rw [ite_eq_right hb, ite_eq_right (fun hs ↦ hb (hp.mpr hs))]
    simp only [Nat.cast_zero, mul_zero]

/-- The source monomials evaluate its parity coefficients to the original lookup bit. -/
theorem phaseCoeffN_evaluation (w : Nat) (truth : Nat → Nat) (address : Nat)
    (ha : address < 2 ^ w) (htruth : truth address < 2) :
    (∑ s ∈ range (2 ^ w), phaseCoeffN w truth s * ppProd address s w) % 2 =
      truth address := by
  have h := range_anf_evaluation w (fun a ↦ (truth a : ZMod 2)) address ha
  beta_reduce at h
  have he : ((∑ s ∈ range (2 ^ w),
      phaseCoeffN w truth s * ppProd address s w : Nat) : ZMod 2) =
        (truth address : ZMod 2) := by
    rw [Nat.cast_sum]
    rw [← h]
    apply sum_congr rfl
    intro s hs
    rw [Nat.cast_mul, phaseCoeffN_cast, ppProd_eq]
    have hp := ppUpto_iff_subset address s w (mem_range.mp hs)
    by_cases hb : ppUpto address s w = true
    · rw [ite_eq_left hb, ite_eq_left (hp.mp hb)]
      simp only [Nat.cast_one, mul_one]
    · rw [ite_eq_right hb, ite_eq_right (fun hs ↦ hb (hp.mpr hs))]
      simp only [Nat.cast_zero, mul_zero]
  have hv := congrArg ZMod.val he
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt htruth] using! hv

theorem ppUpto_split (a lo hi kL kH : Nat) (hlo : lo < 2 ^ kL) :
    ppUpto a (lo + 2 ^ kL * hi) (kL + kH) =
      (ppUpto a lo kL && ppUpto (a / 2 ^ kL) hi kH) := by
  have hb (j : Nat) : (lo + 2 ^ kL * hi).testBit j =
      if j < kL then lo.testBit j else hi.testBit (j - kL) := by
    simpa only [Nat.add_comm] using! Nat.testBit_two_pow_mul_add hi hlo j
  suffices he : (ppUpto a (lo + 2 ^ kL * hi) (kL + kH) = true) ↔
      ((ppUpto a lo kL && ppUpto (a / 2 ^ kL) hi kH) = true) by
    cases h1 : ppUpto a (lo + 2 ^ kL * hi) (kL + kH) <;>
      cases h2 : ppUpto a lo kL <;> cases h3 : ppUpto (a / 2 ^ kL) hi kH <;> simp_all
  simp only [Bool.and_eq_true, ppUpto_iff]
  constructor
  · intro h
    constructor
    · intro j hj hs
      apply h j (by omega)
      simpa only [hb, ite_eq_left hj] using! hs
    · intro j hj hs
      rw [Nat.testBit_div_two_pow]
      apply h (j + kL) (by omega)
      simpa only [hb, ite_eq_right (by omega : ¬ j + kL < kL), Nat.add_sub_cancel_right] using! hs
  · intro h j hj hs
    by_cases hl : j < kL
    · apply h.1 j hl
      simpa only [hb, ite_eq_left hl] using! hs
    · have hv := h.2 (j - kL) (by omega)
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)] at hv
      apply hv
      simpa only [hb, ite_eq_right hl] using! hs

private theorem sum_range_packed {M : Type*} [AddCommMonoid M]
    (L H : Nat) (hL : 0 < L) (f : Nat → M) :
    (∑ lo ∈ range L, ∑ hi ∈ range H, f (lo + L * hi)) =
      ∑ s ∈ range (L * H), f s := by
  rw [← sum_product (range L) (range H) (fun p : Nat × Nat ↦ f (p.1 + L * p.2))]
  refine sum_bij (fun p _ ↦ p.1 + L * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    have hp := mem_product.mp hp
    have hlo := mem_range.mp hp.1
    have hhi := mem_range.mp hp.2
    apply mem_range.mpr
    nlinarith
  · intro p hp q hq he
    have hp := mem_product.mp hp
    have hq := mem_product.mp hq
    have hpl := mem_range.mp hp.1
    have hql := mem_range.mp hq.1
    have hm := congrArg (fun n ↦ n % L) he
    simp only [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero,
      Nat.mod_eq_of_lt hpl, Nat.mod_eq_of_lt hql] at hm
    apply Prod.ext hm
    nlinarith
  · intro s hs
    refine ⟨(s % L, s / L), mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt s hL),
      mem_range.mpr ?_⟩, Nat.mod_add_div s L⟩
    exact (Nat.div_lt_iff_lt_mul hL).mpr (by simpa [Nat.mul_comm] using! mem_range.mp hs)

/-- The word layout used by `gePhaseWord`, with low selectors in the table address. -/
def phaseWordN (kL kH : Nat) (truth : Nat → Nat) (lo : Nat) : Nat :=
  ∑ hi ∈ range (2 ^ kH), phaseCoeffN (kL + kH) truth (lo + 2 ^ kL * hi) * 2 ^ hi

theorem phaseWordN_testBit (kL kH : Nat) (truth : Nat → Nat) (lo hi : Nat)
    (hhi : hi < 2 ^ kH) :
    (if (phaseWordN kL kH truth lo).testBit hi then 1 else 0) =
      phaseCoeffN (kL + kH) truth (lo + 2 ^ kL * hi) := by
  have h := packed_testBit_iff (2 ^ kH)
    (fun h ↦ phaseCoeffN (kL + kH) truth (lo + 2 ^ kL * h))
    (fun _ _ ↦ phaseCoeffN_lt _ _ _) hi
  have hc := phaseCoeffN_lt (kL + kH) truth (lo + 2 ^ kL * hi)
  change ((phaseWordN kL kH truth lo).testBit hi = true ↔ _) at h
  by_cases hb : (phaseWordN kL kH truth lo).testBit hi = true
  · simpa only [hb, ↓reduceIte] using! (h.mp hb).2.symm
  · rw [ite_eq_right hb]
    have hn : phaseCoeffN (kL + kH) truth (lo + 2 ^ kL * hi) ≠ 1 :=
      fun he ↦ hb (h.mpr ⟨hhi, he⟩)
    omega

/-- Exact parity of the existing masked-phase grid on the two power-product registers. -/
theorem packed_grid_parity (kL kH : Nat) (truth : Nat → Nat) (address : Nat)
    (ha : address < 2 ^ (kL + kH)) (htruth : truth address < 2) :
    (∑ lo ∈ range (2 ^ kL), ∑ hi ∈ range (2 ^ kH),
      if (phaseWordN kL kH truth lo).testBit hi && ppUpto address lo kL &&
        ppUpto (address / 2 ^ kL) hi kH then 1 else 0) % 2 = truth address := by
  have he : (∑ lo ∈ range (2 ^ kL), ∑ hi ∈ range (2 ^ kH),
      if (phaseWordN kL kH truth lo).testBit hi && ppUpto address lo kL &&
        ppUpto (address / 2 ^ kL) hi kH then 1 else 0) =
      ∑ lo ∈ range (2 ^ kL), ∑ hi ∈ range (2 ^ kH),
        phaseCoeffN (kL + kH) truth (lo + 2 ^ kL * hi) *
          ppProd address (lo + 2 ^ kL * hi) (kL + kH) := by
    apply sum_congr rfl
    intro lo hlo
    apply sum_congr rfl
    intro hi hhi
    rw [← phaseWordN_testBit kL kH truth lo hi (mem_range.mp hhi), ppProd_eq,
      ppUpto_split address lo hi kL kH (mem_range.mp hlo)]
    cases (phaseWordN kL kH truth lo).testBit hi <;>
      cases ppUpto address lo kL <;> cases ppUpto (address / 2 ^ kL) hi kH <;> decide
  rw [he, sum_range_packed (2 ^ kL) (2 ^ kH) (by positivity)
    (fun s ↦ phaseCoeffN (kL + kH) truth s * ppProd address s (kL + kH)), ← Nat.pow_add]
  exact phaseCoeffN_evaluation (kL + kH) truth address ha htruth

#verify_clean ppUpto_iff
#verify_clean ppUpto_iff_subset
#verify_clean phaseCoeffN_lt
#verify_clean phaseCoeffN_cast
#verify_clean phaseCoeffN_evaluation
#verify_clean ppUpto_split
#verify_clean phaseWordN_testBit
#verify_clean packed_grid_parity

end FormalRV.Audit.GidneyEkera2021.HoarePhaseTablePacking
