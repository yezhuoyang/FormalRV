import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Locality.HoareLoop3BodyOutputFrame

/-!
# Cleared ANF product wires in the third-step output

Every ANF product wire is cleared before the selected third-step output. `retained_products` proves
this for a generic placement of the product block, and `output_products` instantiates it at the step
layout `StepLayout`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3BodyOutputProducts

open FormalRV.QParam.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.Ex1W (bandOverW_off)
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3BodyLowering (values backBase)
open HoareLoop3BodyChannel (output)
open HoareLoop3CoherentCopies (copied copied_off uncopied_off)
open HoareLoop3RetainedAddress (retained)
open HoareLoop3BodyOutputFrame (core_eq)

theorem retained_products (k bits off ab pp tOff ad : Nat) (tanf : Nat → Nat)
    (f : Nat → Bool) (hk : 0 < k) (hw : 1 ≤ bits)
    (hd : off + 3 * (bits + 2) ≤ ab) (ha : ab + k ≤ pp)
    (hc : ∀ i < bits + 1, f (off + (3 * i + 2)) = false)
    (hp : ∀ i < 2 ^ k, f (pp + i) = false)
    (had : ∀ i < k, f (ab + i) = ad.testBit i) :
    ∀ i < 2 ^ k, retained k bits off ab pp tOff tanf f (pp + i) = false := by
  intro i hi
  unfold retained
  apply SharedGadgets.LookupPP.relAct_clears_pp k ab pp ad i hk ha _ hi
  · intro j hj
    rw [bandOverW_off _ _ _ _ _ (fun t ht ↦ by omega)]
    exact HoareAnfLoadedCore.add_tree k bits off ab pp tOff tanf f hk hw hd ha hc ad hp had j hj
  · intro j hj
    rw [bandOverW_off _ _ _ _ _ (fun t ht ↦ by omega)]
    exact HoareAnfLoadedCore.add_address k bits off ab pp tOff tanf f hk hw hd ha hc ad had j hj

theorem output_products (v : String → Nat) (aenv : ArrEnv) (h : StepLayout v)
    (f : Nat → Bool) (ad b m : Nat)
    (hc : ∀ i < v "ell" + 1, f (v "helpBase" + (3 * i + 2)) = false)
    (hp : ∀ i < 2 ^ (2 * v "w3"), f (v "ppBase" + i) = false)
    (had : ∀ i < 2 * v "w3", copied v f (v "addrBase" + i) = ad.testBit i) :
    ∀ i < 2 ^ (2 * v "w3"), output v aenv f ad b m (v "ppBase" + i) = false := by
  intro i hi
  have hd := h.helper_address
  have ha := h.address_product
  have hr := h.product_records
  have hback := HoareLoop3BodyParameters.back_layout v h
  have hs := h.arithmetic.scratch_before_slot
  rw [HoareLoop3BodyParameters.handoff_backBase_eq] at hs
  have hf := h.arithmetic.slot_fit
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hcb : v "cb" ≤ backBase v := by unfold backBase; omega
  unfold output
  rw [uncopied_off v _ _ (by right; omega)]
  simp only [HoareModAddBackFamily.label, HoareLoop3BodyParameters.persistent v h,
    HoareConstAddCoherent.labIn, true_and, Nat.add_sub_cancel]
  simp only [show v "ppBase" + i ≠ v "rslot" by omega, ite_false]
  rw [ite_eq_right (by omega), ite_eq_right (by unfold ModAddBackRow.flagW; omega),
    ite_eq_right (by omega)]
  rw [testBit_bitWord _ _ _ (by omega), core_eq]
  apply retained_products (2 * v "w3") (v "ell") (v "helpBase") (v "addrBase")
    (v "ppBase") (v "tOff") ad (arrAt aenv "Tanf") (copied v f)
    (by have := h.window_pos; omega) (by have := h.arithmetic.pair.width; omega)
    hd ha ?_ ?_ had i hi
  · intro j hj
    rw [copied_off v f _ (by left; omega)]
    exact hc j hj
  · intro j hj
    rw [copied_off v f _ (by right; omega)]
    exact hp j hj

#verify_clean retained_products
#verify_clean output_products

end FormalRV.Audit.Gidney2025.HoareLoop3BodyOutputProducts
