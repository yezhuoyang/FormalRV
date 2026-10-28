import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Parameters
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareAnfPhysical

/-!
# Physical layout of the A2 candidate command

This module shows that every wire of the candidate command lies in its source-declared physical layout:
`bounds` collects the layout inequalities, and `copy_comOK`, `readout_comOK`, `vent_comOK` and
`command_comOK` show the copies, the readout, the vent and the whole command well-formed (`ComOK`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Physical

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open HoareLoop3A2Lowering
open HoareLoop3CopyContract (copyC)
open HoareLoop3LookupContract (StepLayout)
open HoareModAddBackPhysical (gate_comOK addNoCarry_comOK)

section
variable (v : String → Nat) (h : StepLayout v)
include h

theorem copy_comOK (high : Bool) : ComOK (copyC v high) := by
  have hh := HoareLoop3CopyContract.geometry v h high
  apply gate_comOK
  apply FormalRV.QParamSpec.BasisCascade.cascGateS_ascGate_wellTyped
  · change 0 < v "dim"
    have := h.arithmetic.slot_fit
    omega
  · exact hh.control_fit
  · exact hh.target_fit
  · exact fun i hi ↦ hh.separated i i hi hi

theorem bounds : v "helpBase" + 3 * (v "ell" + 2) ≤ v "cb" ∧
    v "ppBase" + 2 ^ (2 * v "w3") ≤ v "dim" ∧
    v "cb" + 2 * v "ell" + 1 ≤ backBase v ∧
    backBase v + v "ell" ≤ v "rslot" := by
  have hd := h.helper_address
  have ha := h.address_product
  have hp := h.product_records
  have hs := h.arithmetic.scratch_before_slot
  have hf := h.arithmetic.slot_fit
  have hx := Nat.lt_two_pow_self (n := 2 * v "w3")
  rw [HoareLoop3A2Parameters.old_back_base] at hs
  dsimp [backBase] at *
  omega

theorem readout_comOK : ComOK (readoutC v) := by
  let rv : String → Nat := fun s ↦
    if s = "W" then v "ell" + 1 else if s = "base" then v "helpBase" else
    if s = "stride" then 3 else if s = "cb" then v "cb" + v "ell" else v s
  have hb := bounds v h
  have hf := h.arithmetic.slot_fit
  apply HoareReadoutContracts.mx_comOK rv
  refine ⟨by change 0 < 3; decide, ?_, ?_, ?_⟩
  · change ∀ k < v "ell" + 1, v "helpBase" + 3 * k < v "dim"
    intros
    omega
  · change v "cb" + v "ell" + (v "ell" + 1) ≤ v "dim"
    omega
  · change ∀ i j, i < v "ell" + 1 → j < v "ell" + 1 →
      v "helpBase" + 3 * i ≠ v "cb" + v "ell" + j
    intros
    omega

theorem vent_comOK (aenv : ArrEnv) : ComOK (ventC v aenv) := by
  have hb := bounds v h
  have hf := h.arithmetic.slot_fit
  unfold ventC HoareLoop1Lowering.ventCommand
  refine comOK_foldl _ _ _ .cskip ?_
  intro b hb'
  change b ∈ List.range (v "ell" + 1) at hb'
  rw [List.mem_range] at hb'
  refine .meas ?_ (comOK_foldl _ _ _ .cskip ?_) .cskip
  · rw [HoareLoop3A2Parameters.read_base]
    omega
  · intro s hs
    change s ∈ List.range (2 ^ (2 * v "w3")) at hs
    rw [List.mem_range] at hs
    split
    · exact .embedU (.app1 (by change v "ppBase" + s < v "dim"; omega))
    · exact .cskip

theorem command_comOK (aenv : ArrEnv) : ComOK (command v aenv) := by
  have hb := bounds v h
  have hf := h.arithmetic.slot_fit
  have hh := h.helper_address
  have ha := h.address_product
  have hp := h.product_records
  have hx := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hprod : ComOK (productC v) := HoareAnfPhysical.product_comOK _ _ _ _
    (by have := h.window_pos; omega) ha hb.2.1
  have htable : ComOK (tableC v aenv) := HoareAnfPhysical.table_comOK _ _ _ _ _ _ _ _
    hb.2.1 (by intros; omega)
  have hsub : ComOK (subtractC v) := addNoCarry_comOK _ _ _ _ (by omega) (by omega)
  have hrel : ComOK (releaseC v) := HoareAnfPhysical.release_comOK _ _ _ _ _ _ ha hb.2.1
    (by dsimp [backBase] at hb; omega)
  have hback : ComOK (backC v) := HoareModAddBackPhysical.command_comOK _ _ _ _ _ _
    (HoareLoop3A2Parameters.back_layout v h)
  exact .useq (copy_comOK v h true) (.useq (copy_comOK v h false) (.useq hprod
    (.useq htable (.useq hsub (.useq (readout_comOK v h) (.useq (vent_comOK v h aenv)
      (.useq hrel (.useq hback (.useq (copy_comOK v h false) (copy_comOK v h true))))))))))

end

#verify_clean copy_comOK
#verify_clean bounds
#verify_clean readout_comOK
#verify_clean vent_comOK
#verify_clean command_comOK

end FormalRV.Audit.Gidney2025.HoareLoop3A2Physical
