import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3Arguments
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.ModAddSub.HoareModAddSubPlacement
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackSourceCells
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupCells
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3RecordGuard

/-!
# Third-step placement and source-guard geometry

This module gives the third step's placement and source-guard geometry, separated from body-position pins.
`HoareLoop3AdderReadout.layout_of_requires` derives the adder width, shifted data separation and both record
bands from the parent; `HoareLoop3AddBackHandoff` places the add-back call (`back_base_value`, `future_fit`,
`future_outside`); and `HoareLoop3LookupContract.StepLayout` is the shared physical geometry for lookup and
both copy windows, with `step_layout` and `lookup_layout`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.SeqBasisWriter
open ResourceProof (gDefs gGadgets)
open HoareLoop3RecordGuard (stepRow)

namespace HoareLoop3AdderReadout

def recordBase (v : String → Nat) : Nat := v "cb"+2^(2*v "w3")-2*v "w3"-1

structure Layout (v : String → Nat) : Prop where
  width : 2 ≤ v "ell"
  separation : v "helpBase"+3*(v "ell"+1) ≤ recordBase v
  records_fit : recordBase v+v "ell"+(v "ell"+1) ≤ v "dim"

/-- The parent supplies the adder width, shifted data separation and both record bands. -/
theorem layout_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c stepRow.requires) : Layout v := by
  have he : SProp'.holds gDefs F c (.cmp .le (.lit 2) (.var "ell")) := by
    unfold stepRow at hr; exact hr.1
  have hh : SProp'.holds gDefs F c (.cmp .le
      (.add (.var "helpBase") (.mul (.lit 3) (.add (.var "ell") (.lit 2))))
      (.var "addrBase")) := by
    unfold stepRow at hr
    repeat' first | exact hr.1 | exact hr | obtain ⟨_, hr⟩ := hr
  have ha : SProp'.holds gDefs F c (.cmp .le
      (.add (.var "addrBase") (.mul (.lit 2) (.var "w3"))) (.var "ppBase")) := by
    unfold stepRow at hr
    repeat' first | exact hr.1 | exact hr | obtain ⟨_, hr⟩ := hr
  have hf : SProp'.holds gDefs F c (.cmp .le
      (.add (.sub (.add (.var "cb") (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))))
        (.mul (.lit 2) (.var "w3"))) (.mul (.lit 3) (.var "ell"))) (.var "recTop")) := by
    unfold stepRow at hr
    repeat' first | exact hr.1 | exact hr | obtain ⟨_, hr⟩ := hr
  have hd : SProp'.holds gDefs F c (.cmp .le (.var "recTop") (.var "dim")) := by
    unfold stepRow at hr
    repeat' first | exact hr.1 | exact hr | obtain ⟨_, hr⟩ := hr
  have val (s : String) := valN_var gDefs F c s (v s) (hv s)
  have he' := le_of_holds _ _ _ _ _ 2 (v "ell") (evalF_lit_any _ _ _ _) (val "ell") he
  have hh' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (val "helpBase")
      (evalF_mul_nat _ _ _ _ _ 3 (v "ell"+2) (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ _ _ (val "ell") (evalF_lit_any _ _ _ _)))) (val "addrBase") hh
  have ha' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (val "addrBase")
      (evalF_mul_nat _ _ _ _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (val "w3"))) (val "ppBase") ha
  have hpow : 2*v "w3" < 2^(2*v "w3") := Nat.lt_two_pow_self
  have htw := evalF_mul_nat gDefs F c _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (val "w3")
  have hpv := valN_pow gDefs F c _ _ 2 (2*v "w3") (evalF_lit_any _ _ _ _) htw
  have hf' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (val "cb") hpv) htw (by omega))
      (evalF_mul_nat _ _ _ _ _ 3 (v "ell") (evalF_lit_any _ _ _ _) (val "ell"))) (val "recTop") hf
  have hd' := le_of_holds _ _ _ _ _ _ _ (val "recTop") (val "dim") hd
  have hp := HoareLoop3RecordGuard.physical_separation F (v "ppBase") (v "w3")
    (v "cb") c (hv _) (hv _) (hv _) hr
  refine ⟨he', ?_, ?_⟩ <;> unfold recordBase <;> omega

#verify_clean layout_of_requires

end HoareLoop3AdderReadout

namespace HoareLoop3AddBackHandoff

open HoareLoop3AdderReadout (recordBase)

def backBase (v : String → Nat) : Nat := recordBase v+v "ell"+(v "ell"+1)
def backOffset (v : String → Nat) : Nat := v "rslot"-backBase v
def flag (v : String → Nat) : Nat := v "helpBase"+ModAddBackRow.flagW (v "ell")
def future (v : String → Nat) : List (Nat × Bool) :=
  (flag v,false)::(zeroBandCells (backBase v) (v "ell") ++ [(v "rslot",false)])

structure Layout (v : String → Nat) : Prop where
  pair : HoareLoop3AdderReadout.Layout v
  workspace_before : v "helpBase"+3*(v "ell"+2) ≤ recordBase v
  scratch_before_slot : backBase v+v "ell" ≤ v "rslot"
  slot_fit : v "rslot" < v "dim"

/-- The next call's record base is exactly the end of the preceding pair's allocation. -/
theorem back_base_value (v : String → Nat) :
    backBase v = v "cb"+2^(2*v "w3")-2*v "w3"+2*v "ell" := by
  have hp : 2*v "w3" < 2^(2*v "w3") := Nat.lt_two_pow_self
  unfold backBase recordBase
  omega

/-- All frame geometry follows from the current parent source guard. -/
theorem layout_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c stepRow.requires) : Layout v := by
  have hh : SProp'.holds gDefs F c (.cmp .le
      (.add (.var "helpBase") (.mul (.lit 3) (.add (.var "ell") (.lit 2))))
      (.var "addrBase")) := by
    unfold stepRow at hr
    repeat' first | exact hr.1 | exact hr | obtain ⟨_, hr⟩ := hr
  have ha : SProp'.holds gDefs F c (.cmp .le
      (.add (.var "addrBase") (.mul (.lit 2) (.var "w3"))) (.var "ppBase")) := by
    unfold stepRow at hr
    repeat' first | exact hr.1 | exact hr | obtain ⟨_, hr⟩ := hr
  have hs : SProp'.holds gDefs F c (.cmp .le
      (.add (.sub (.add (.var "cb") (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))))
        (.mul (.lit 2) (.var "w3"))) (.mul (.lit 3) (.var "ell"))) (.var "rslot")) := by
    unfold stepRow at hr
    repeat' first | exact hr.1 | exact hr | obtain ⟨_, hr⟩ := hr
  have ht : SProp'.holds gDefs F c (.cmp .lt (.var "rslot") (.var "recTop")) := by
    unfold stepRow at hr
    repeat' first | exact hr.1 | exact hr | obtain ⟨_, hr⟩ := hr
  have hd : SProp'.holds gDefs F c (.cmp .le (.var "recTop") (.var "dim")) := by
    unfold stepRow at hr
    repeat' first | exact hr.1 | exact hr | obtain ⟨_, hr⟩ := hr
  have val (s : String) := valN_var gDefs F c s (v s) (hv s)
  have hh' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (val "helpBase")
      (evalF_mul_nat _ _ _ _ _ 3 (v "ell"+2) (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ _ _ (val "ell") (evalF_lit_any _ _ _ _)))) (val "addrBase") hh
  have ha' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (val "addrBase")
      (evalF_mul_nat _ _ _ _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (val "w3"))) (val "ppBase") ha
  have hp : 2*v "w3" < 2^(2*v "w3") := Nat.lt_two_pow_self
  have tw := evalF_mul_nat gDefs F c _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (val "w3")
  have pv := valN_pow gDefs F c _ _ 2 (2*v "w3") (evalF_lit_any _ _ _ _) tw
  have hs' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (val "cb") pv) tw (by omega))
      (evalF_mul_nat _ _ _ _ _ 3 (v "ell") (evalF_lit_any _ _ _ _) (val "ell"))) (val "rslot") hs
  have ht' := lt_of_holds _ _ _ _ _ _ _ (val "rslot") (val "recTop") ht
  have hd' := le_of_holds _ _ _ _ _ _ _ (val "recTop") (val "dim") hd
  have hsep := HoareLoop3RecordGuard.physical_separation F (v "ppBase") (v "w3")
    (v "cb") c (hv _) (hv _) (hv _) hr
  refine ⟨HoareLoop3AdderReadout.layout_of_requires F c v hv hr, ?_, ?_, by omega⟩
  · unfold recordBase; omega
  · rw [back_base_value]; omega

theorem future_fit (v : String → Nat) (h : Layout v) :
    ∀ p ∈ future v, p.1 < v "dim" := by
  have hw := h.workspace_before
  have hs := h.scratch_before_slot
  have hf := h.slot_fit
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · unfold flag ModAddBackRow.flagW; dsimp; unfold backBase at hs; omega
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp; omega
  · have hp' : p = (v "rslot",false) := by simpa using! hp
    subst p; exact hf

theorem future_outside (v : String → Nat) (h : Layout v) :
    ∀ p ∈ future v, v "helpBase"+3*(v "ell"+1) ≤ p.1 ∧
      (p.1 < recordBase v ∨ backBase v ≤ p.1) := by
  have hw := h.workspace_before
  have hs := h.scratch_before_slot
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · unfold flag ModAddBackRow.flagW; dsimp; omega
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
    dsimp; unfold backBase; omega
  · have hp' : p = (v "rslot",false) := by simpa using! hp
    subst p; dsimp; unfold backBase at *; omega

#verify_clean back_base_value
#verify_clean layout_of_requires
#verify_clean future_fit
#verify_clean future_outside

end HoareLoop3AddBackHandoff

namespace HoareLoop3LookupContract

open HoareLookupWriters LookupPP
open HoareLoop3AdderReadout (recordBase)

def values (v : String → Nat) : String → Nat
  | "a" => 2 * v "w3"
  | "W" => v "ell" + 1
  | "posBase" => v "helpBase"
  | "posStride" => 3
  | s => v s

/-- Shared physical geometry for lookup and both copy windows. -/
structure StepLayout (v : String → Nat) : Prop where
  arithmetic : HoareLoop3AddBackHandoff.Layout v
  window_pos : 0 < v "w3"
  helper_address : v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase"
  address_product : v "addrBase" + 2 * v "w3" ≤ v "ppBase"
  product_records : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "cb"
  dlog_residue : v "dlogBase" + 3 * ((v "j" + 1) * v "w3") ≤ v "resBase"
  residue_helper : v "resBase" + 3 * ((v "k" + 1) * v "w3") ≤ v "helpBase"

theorem step_layout (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c stepRow.requires) : StepLayout v := by
  have ha := HoareLoop3AddBackHandoff.layout_of_requires F c v hv hr
  have hp : 2 * v "w3" ≤ v "cb" + 2 ^ (2 * v "w3") := by
    have := Nat.lt_two_pow_self (n := 2 * v "w3"); omega
  have vp := valN_pow gDefs F c (.lit 2) (.mul (.lit 2) (.var "w3")) 2 (2 * v "w3")
    (evalF_lit_any _ _ _ _) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hv _)))
  unfold stepRow at hr
  simp only [SProp'.holds, CmpOp.rel, evalF_add_any, evalF_mul_any, evalF_sub_any,
    vp, evalF_var_any, evalF_lit_any, hv, ← Nat.cast_mul, ← Nat.cast_add,
    ← Nat.cast_sub hp, toI_natCast] at hr
  obtain ⟨_, hw, _, _, _, _, _, _, hh, hap, _, hpc, _, _, _, hdr, hrh, _⟩ := hr
  exact ⟨ha, by exact_mod_cast hw, by exact_mod_cast hh, by exact_mod_cast hap,
    by exact_mod_cast hpc, by exact_mod_cast hdr, by exact_mod_cast hrh⟩

theorem lookup_layout (v : String → Nat) (h : StepLayout v) : Layout (values v) := by
  have hw := h.window_pos
  have hh := h.helper_address
  have hs := h.arithmetic.pair.records_fit
  have hp := Nat.lt_two_pow_self (n := 2 * v "w3")
  refine ⟨by change 0 < 2 * v "w3"; omega, by change 0 < v "ell" + 1; omega,
    by change 0 < 3; decide, ?_, h.address_product, h.product_records, ?_⟩
  · change v "helpBase" + 3 * (v "ell" + 1) ≤ v "addrBase"; omega
  · change v "cb" + (2 ^ (2 * v "w3") - 2 * v "w3" - 1) ≤ v "dim"
    unfold recordBase at hs; omega

#verify_clean step_layout
#verify_clean lookup_layout

end HoareLoop3LookupContract

end FormalRV.Audit.Gidney2025
