import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2OutputFrame

/-!
# Address restored by the A2 step's final cascades

This module shows that the corrected middle of the A2 step keeps the copied address and both control
windows (`control_before_helper`), so the two final source cascades restore the original address word
(`address`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2AddressRestore

open FormalRV.Shor.Program.GateLang (ArrEnv)
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3CopyContract (values)
open HoareLoop3A2Lowering (backBase)
open HoareLoop3A2Channel (output)
open HoareLoop3A2OutputFrame (middleLabel output_eq middle_off)
open HoareLoop3CoherentCopies (copied_off)

theorem control_before_helper (v : String → Nat) (h : StepLayout v) (high : Bool)
    (i : Nat) (hi : i < v "w3") :
    values v high "cBase" + 3 * i < v "helpBase" := by
  have hd := h.dlog_residue
  have hr := h.residue_helper
  simp only [Nat.add_mul, Nat.one_mul] at hd hr
  cases high <;> simp [values] <;> omega

theorem address (v : String → Nat) (aenv : ArrEnv) (h : StepLayout v)
    (f : Nat → Bool) (hc : ∀ i < v "ell" + 1, f (v "helpBase" + (3 * i + 2)) = false)
    (ad b m : Nat) :
    ∀ i < 2 * v "w3", output v aenv f ad b m (v "addrBase" + i) =
      f (v "addrBase" + i) := by
  have hh := h.helper_address
  have ha := h.address_product
  have hp := h.product_records
  have hpc : v "ppBase" ≤ v "cb" := Nat.le_trans (Nat.le_add_right _ _) hp
  have hb := (HoareLoop3A2Parameters.back_layout v h).persistent_after
  have hs := h.arithmetic.slot_fit
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hcb : v "cb" ≤ backBase v := by unfold backBase; omega
  have hslot : backBase v ≤ v "rslot" := by
    have := h.arithmetic.scratch_before_slot
    rw [HoareLoop3A2Parameters.old_back_base] at this
    omega
  have ht (high : Bool) (i : Nat) (hi : i < v "w3") :
      v "addrBase" ≤ values v high "tBase" + i ∧
        values v high "tBase" + i < v "addrBase" + 2 * v "w3" := by
    cases high <;> simp [values] <;> omega
  rw [output_eq]
  apply HoareLoop3RetainedAddress.restores v h f (middleLabel v aenv f ad b m)
  · intro high i hi
    have ht' := ht high i hi
    exact middle_off v aenv h f hc ad b m _ (by omega) (by right; omega)
      (by left; omega) (by left; omega) (by omega)
  · intro high i hi
    have hc' := control_before_helper v h high i hi
    rw [middle_off v aenv h f hc ad b m _ (by omega) (by left; omega)
      (by left; omega) (by left; omega) (by omega),
      copied_off v f _ (by left; omega)]

#verify_clean control_before_helper
#verify_clean address

end FormalRV.Audit.Gidney2025.HoareLoop3A2AddressRestore
