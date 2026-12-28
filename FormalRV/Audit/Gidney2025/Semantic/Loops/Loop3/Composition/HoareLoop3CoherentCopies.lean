import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeFamily
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3Address
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeConditionalConsume

/-!
# Third step's two address copies on coherent spectator families

This module runs the third step's two address copies on coherent spectator families. The source
cascade rows supply the channels; the copied address is the exact packed XOR used by the parent
source, including an arbitrary initial address. `act`, `copied` and `uncopied` are the cascade
actions, `copied_address` and `copies` the copy results, and `uncopies_selected` the uncopy on the
selected family.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3CoherentCopies

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCascade
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop3CopyContract (values geometry)
open HoareLoop3LookupContract (StepLayout)
open HoareCascadeContract (context command)
open SemanticProof (gDefs gCxCascReq)

def act (v : String → Nat) (high : Bool) (f : Nat → Bool) : Nat → Bool :=
  cascActS (values v high "cBase") 3 (values v high "tBase") 1 (v "w3") f

def copied (v : String → Nat) (f : Nat → Bool) := act v false (act v true f)
def uncopied (v : String → Nat) (f : Nat → Bool) := act v true (act v false f)

theorem act_off (v : String → Nat) (high : Bool) (f : Nat → Bool) (q : Nat)
    (hq : q < v "addrBase" ∨ v "addrBase" + 2 * v "w3" ≤ q) :
    act v high f q = f q := by
  apply cascActS_off
  cases high <;> simp [values] <;> intro i hi <;> omega

theorem copied_off (v : String → Nat) (f : Nat → Bool) (q : Nat)
    (hq : q < v "addrBase" ∨ v "addrBase" + 2 * v "w3" ≤ q) :
    copied v f q = f q := by
  rw [copied, act_off v false _ q hq, act_off v true f q hq]

theorem uncopied_off (v : String → Nat) (f : Nat → Bool) (q : Nat)
    (hq : q < v "addrBase" ∨ v "addrBase" + 2 * v "w3" ≤ q) :
    uncopied v f q = f q := by
  rw [uncopied, act_off v true _ q hq, act_off v false f q hq]

theorem act_at (v : String → Nat) (h : StepLayout v) (high : Bool)
    (f : Nat → Bool) (i : Nat) (hi : i < v "w3") :
    act v high f (values v high "tBase" + i) =
      (f (values v high "tBase" + i) ^^ f (values v high "cBase" + 3 * i)) := by
  simpa only [Nat.one_mul] using! cascActS_at (values v high "cBase") 3
    (values v high "tBase") 1 f (v "w3") i hi
    (geometry v h high).separated (fun j k hj hk hne ↦ by omega)

theorem opposite_at (v : String → Nat) (high : Bool) (f : Nat → Bool)
    (i : Nat) (hi : i < v "w3") :
    act v high f (values v (!high) "tBase" + i) =
      f (values v (!high) "tBase" + i) := by
  apply cascActS_off
  cases high <;> simp [values] <;>
    intro j hj <;> omega

theorem control_before (v : String → Nat) (h : StepLayout v) (high : Bool)
    (i : Nat) (hi : i < v "w3") :
    values v high "cBase" + 3 * i < v "addrBase" := by
  have hd := h.dlog_residue
  have hr := h.residue_helper
  have hh := h.helper_address
  simp only [Nat.add_mul, Nat.one_mul] at hd hr
  cases high <;> simp [values] <;> omega

theorem copied_at (v : String → Nat) (h : StepLayout v) (high : Bool)
    (f : Nat → Bool) (i : Nat) (hi : i < v "w3") :
    copied v f (values v high "tBase" + i) =
      (f (values v high "tBase" + i) ^^ f (values v high "cBase" + 3 * i)) := by
  cases high with
  | false =>
      have ho := opposite_at v true f i hi
      change act v true f (values v false "tBase" + i) =
        f (values v false "tBase" + i) at ho
      rw [copied, act_at v h false _ i hi, ho,
        act_off v true f _ (Or.inl (control_before v h false i hi))]
  | true =>
      have ho := opposite_at v false (act v true f) i hi
      change act v false (act v true f) (values v true "tBase" + i) =
        act v true f (values v true "tBase" + i) at ho
      rw [copied, ho, act_at v h true f i hi]

theorem copied_address (v : String → Nat) (h : StepLayout v) (f : Nat → Bool)
    (a x y : Nat) (hy : y < 2 ^ v "w3")
    (ha : ∀ i < 2 * v "w3", f (v "addrBase" + i) = a.testBit i)
    (hx : ∀ i < v "w3", f (values v true "cBase" + 3 * i) = x.testBit i)
    (hy' : ∀ i < v "w3", f (values v false "cBase" + 3 * i) = y.testBit i) :
    ∀ i < 2 * v "w3", copied v f (v "addrBase" + i) =
      (HoareLoop3Address.copied v x y a).testBit i := by
  intro i hi
  rw [HoareLoop3Address.copied, testBit_xorNN _ _ _ _ hi,
    HoareCascadeFamily.packed, Nat.add_comm y, Nat.testBit_two_pow_mul_add x hy i]
  by_cases hlo : i < v "w3"
  · have hc := copied_at v h false f i hlo
    change copied v f (v "addrBase" + i) =
      (f (v "addrBase" + i) ^^ f (values v false "cBase" + 3 * i)) at hc
    rw [hc, ha i hi, hy' i hlo, ite_eq_left hlo]
  · have hj : i - v "w3" < v "w3" := by omega
    have he : values v true "tBase" + (i - v "w3") = v "addrBase" + i := by
      simp [values]; omega
    have hc := copied_at v h true f (i - v "w3") hj
    rw [he, ha i hi, hx _ hj] at hc
    rw [hc, ite_eq_right hlo]

theorem copies (F : Nat) (c : Ctx) (v : String → Nat)
    (h : ∀ high, HoareCascadeContract.Geometry (values v high))
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (rows : ∀ high, Block gCxCascReq gDefs (F + (v "w3" + 1))
      (context c (values v high)) (v "dim") (command (values v high))) :
    c_eval (.useq (command (values v true)) (command (values v false)))
        (superOf (v "dim") S a f) = superOf (v "dim") S a (fun x ↦ copied v (f x)) := by
  have hh := HoareCascadeConsume.row_on_superposition F c (values v true)
    (h true) S a f _ (rows true)
  change c_eval (command (values v true)) (superOf (v "dim") S a f) =
    superOf (v "dim") S a (fun x ↦ act v true (f x)) at hh
  refine (congrArg (c_eval (command (values v false))) hh).trans ?_
  exact HoareCascadeConsume.row_on_superposition F c (values v false)
    (h false) S a _ _ (rows false)

theorem record_avoids (v : String → Nat) (h : StepLayout v) (high : Bool)
    (q : Nat) (hq : v "cb" ≤ q) : ComAvoids q (command (values v high)) := by
  have ha := h.address_product
  have hp := h.product_records
  have hpc : v "ppBase" ≤ v "cb" := Nat.le_trans (Nat.le_add_right _ _) hp
  apply HoareCascadeContract.command_avoids
  · intro i hi
    have := control_before v h high i hi
    change q ≠ values v high "cBase" + 3 * i
    omega
  · cases high <;> simp [values] <;> intro i hi <;> omega

theorem uncopies_selected (F : Nat) (c : Ctx) (v : String → Nat) (h : StepLayout v)
    (slot : Nat) (hs : v "cb" ≤ slot) (rs : List Nat) (hr : ∀ q ∈ rs, v "cb" ≤ q)
    (rows : ∀ high, Block gCxCascReq gDefs (F + (v "w3" + 1))
      (context c (values v high)) (v "dim") (command (values v high)))
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool) (weight : ℂ)
    (rho : DensityMat (v "dim")) (hc : RecordPartition.ClassicalOn (v "dim") slot 1 rho)
    (m : Fin (2 ^ 1))
    (he : forgetRest (v "dim") rs (RecordPartition.branch (v "dim") slot 1 m rho) =
      forgetRest (v "dim") rs (weight • superOf (v "dim") S a f)) :
    let out := c_eval (.useq (command (values v false)) (command (values v true))) rho
    RecordPartition.ClassicalOn (v "dim") slot 1 out ∧
      forgetRest (v "dim") rs (RecordPartition.branch (v "dim") slot 1 m out) =
        forgetRest (v "dim") rs (weight • superOf (v "dim") S a
          (fun x ↦ uncopied v (f x))) := by
  have hslot (high : Bool) : ∀ q ∈ strideWires slot 1 1,
      ComAvoids q (command (values v high)) := by
    intro q hq
    have hq' : q = slot := by simpa [strideWires] using! hq
    subst q
    exact record_avoids v h high slot hs
  have low := HoareCascadeConditionalConsume.row_on_selected F c (values v false)
    (geometry v h false) slot 1 rs _ (hslot false)
    (fun q hq ↦ record_avoids v h false q (hr q hq)) (rows false)
    S a f weight rho hc m he
  have high := HoareCascadeConditionalConsume.row_on_selected F c (values v true)
    (geometry v h true) slot 1 rs _ (hslot true)
    (fun q hq ↦ record_avoids v h true q (hr q hq)) (rows true)
    S a _ weight _ low.1 m low.2
  exact high

#verify_clean act_off
#verify_clean copied_off
#verify_clean uncopied_off
#verify_clean act_at
#verify_clean opposite_at
#verify_clean control_before
#verify_clean copied_at
#verify_clean copied_address
#verify_clean copies
#verify_clean record_avoids
#verify_clean uncopies_selected

end FormalRV.Audit.Gidney2025.HoareLoop3CoherentCopies
