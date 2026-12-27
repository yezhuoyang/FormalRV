import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2ExactFrame

/-!
# Zero local scratch of the A2 channel's output

This module proves `scratch_zero`: the representative family returned by the channel has zero local
scratch. This concerns its representative after marginalization, not measured branch values.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2OutputScratch

open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.QParamSpec.BasisRail
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Lowering (backBase)
open HoareLoop3A2Channel (output)
open HoareLoop3CoherentCopies (copied copied_off uncopied_off)
open HoareLoop3A2ExactFrame (retained_off)
open HoareLoop3State (recordCount)

theorem scratch_zero (v : String → Nat) (aenv : ArrEnv) (h : StepLayout v)
    (f : Nat → Bool)
    (hc : ∀ i < v "ell" + 1, f (v "helpBase" + (3 * i + 2)) = false)
    (fresh : ∀ q, v "cb" ≤ q → q < v "cb" + recordCount v → f q = false)
    (ad b m q : Nat) (hlo : v "cb" ≤ q) (hhi : q < v "cb" + recordCount v) :
    output v aenv f ad b m q = false := by
  have hh := h.helper_address
  have ha := h.address_product
  have hp := h.product_records
  have hpc : v "ppBase" ≤ v "cb" := Nat.le_trans (Nat.le_add_right _ _) hp
  have hs := h.arithmetic.scratch_before_slot
  have he := HoareLoop3State.record_end v
  rw [HoareLoop3A2Parameters.old_back_base] at hs he
  have hfit := h.arithmetic.slot_fit
  have hqfit : q < v "dim" := by omega
  have hr : q ≠ v "rslot" := by omega
  have hrail : ¬(v "helpBase" ≤ q ∧ q < v "helpBase" + 3 * (v "ell" + 1)) := by omega
  have hflag : q ≠ v "helpBase" + ModAddBackRow.flagW (v "ell") := by
    unfold ModAddBackRow.flagW
    omega
  unfold output
  rw [uncopied_off v _ q (by right; omega), HoareLoop3A2OutputFrame.core_eq]
  simp only [HoareModAddBackFamily.label, HoareLoop3A2Parameters.persistent v h,
    ite_eq_right hr, HoareConstAddCoherent.labIn, ite_eq_right hrail, true_and, ite_eq_right hflag,
    Nat.add_sub_cancel]
  by_cases hb : backBase v ≤ q ∧ q < backBase v + v "ell"
  · rw [ite_eq_left hb]
  · rw [ite_eq_right hb, testBit_bitWord _ _ _ hqfit]
    rw [retained_off _ _ _ _ _ _ _ _ (by have := h.window_pos; omega)
      (by have := h.arithmetic.pair.width; omega) hh ha
      (by
        intro i hi
        rw [copied_off v f _ (by left; omega)]
        exact hc i hi)
      q (by right; omega) (by right; omega), copied_off v f q (by right; omega)]
    exact fresh q hlo hhi

#verify_clean scratch_zero

end FormalRV.Audit.Gidney2025.HoareLoop3A2OutputScratch
