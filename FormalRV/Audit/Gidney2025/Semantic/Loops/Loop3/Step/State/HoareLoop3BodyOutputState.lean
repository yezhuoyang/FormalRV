import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Locality.HoareLoop3BodyAddressRestore
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.State.HoareLoop3BodyOutputWork
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.State.HoareLoop3BodyOutputProducts

/-!
# Declared data cells of the step's selected channel output

The selected channel output meets every declared data cell of the third step. The single theorem
`state_cells` states this at the step layout, from clean helper and product cells and the copied
address.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3BodyOutputState

open FormalRV.QParam.GateLang (ArrEnv)
open FormalRV.QParamSpec.Hoare
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3BodyLowering (values backBase)
open HoareLoop3BodyChannel (output)
open HoareLoop3CoherentCopies (copied)
open HoareLoop3State
open HoareLoop1CopyCells (wordCells)
open HoareModAddBackChain (result)

theorem state_cells (v : String → Nat) (aenv : ArrEnv) (h : StepLayout v)
    (f : Nat → Bool) (x y addr ad b m : Nat)
    (hc : ∀ i < v "ell" + 1, f (v "helpBase" + (3 * i + 2)) = false)
    (hp : ∀ i < 2 ^ (2 * v "w3"), f (v "ppBase" + i) = false)
    (had : ∀ i < 2 * v "w3", copied v f (v "addrBase" + i) = ad.testBit i)
    (ha0 : ∀ i < 2 * v "w3", f (v "addrBase" + i) = addr.testBit i)
    (hctl : ∀ high i, i < v "w3" →
      f (HoareLoop3CopyContract.values v high "cBase" + 3 * i) =
        (if high then x else y).testBit i) :
    ∀ p ∈ state v false x y addr
        (result (v "ell") (v "modulus") (HoareAnfMiddleConsume.word (values v) 0 aenv ad b)),
      output v aenv f ad b m p.1 = p.2 := by
  have hh := h.helper_address
  have ha := h.address_product
  have hpr := h.product_records
  have hpc : v "ppBase" ≤ v "cb" := Nat.le_trans (Nat.le_add_right _ _) hpr
  have hs := h.arithmetic.scratch_before_slot
  rw [HoareLoop3BodyParameters.handoff_backBase_eq] at hs
  have hf := h.arithmetic.slot_fit
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hcb : v "cb" ≤ backBase v := by unfold backBase; omega
  have control_keep (high : Bool) (i : Nat) (hi : i < v "w3") :
      output v aenv f ad b m (HoareLoop3CopyContract.values v high "cBase" + 3 * i) =
        (if high then x else y).testBit i := by
    have hq := HoareLoop3BodyAddressRestore.control_before_helper v h high i hi
    rw [HoareLoop3BodyOutputFrame.output_off v aenv h f hc ad b m _
      (by omega) (by left; omega) (by left; omega) (by left; omega) (by omega)
      (by left; omega)]
    exact hctl high i hi
  intro p hp'
  change p ∈ data v _ ++ (rider v x y addr ++ []) at hp'
  rcases List.mem_append.mp hp' with hp' | hp'
  · exact HoareLoop3BodyOutputWork.output_data v aenv h f ad b m p hp'
  rw [List.append_nil] at hp'
  rcases List.mem_append.mp hp' with hp' | hp'
  · rcases List.mem_append.mp hp' with hp' | hp'
    · simp only [controls, wordCells, List.mem_append, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact control_keep true i hi
      · exact control_keep false i hi
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp'
      rw [List.mem_range] at hi
      simp only [Nat.one_mul]
      exact (HoareLoop3BodyAddressRestore.address v aenv h f hc ad b m i hi).trans (ha0 i hi)
  · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp'
    exact HoareLoop3BodyOutputProducts.output_products v aenv h f ad b m hc hp had i hi

#verify_clean state_cells

end FormalRV.Audit.Gidney2025.HoareLoop3BodyOutputState
