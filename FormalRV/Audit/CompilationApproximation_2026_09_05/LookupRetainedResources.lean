import FormalRV.Audit.CompilationApproximation_2026_09_05.RecursiveQromClients
import FormalRV.QParamSpecPPM.BinaryResourceRows

/-! Actual Lookup wrappers and programs reuse the certified recursive callee. The sole
top-level overhead is one frame update, which remains part of the operation count. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LookupRetainedResources

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open ResourceUsage ResourceExpressions BinaryRetainedResources RetainedResourceExecution
open RecursiveQromClients

qppm_operation_gadget_def wrapper from "FormalRV/Examples/Lookup/Lookup.qppm"
  for "unaryQROMCoh"
qppm_operation_gadget_def exampleWrapper from "FormalRV/Examples/Lookup/LookupLegacy.qppm"
  for "unaryQROMCoh"
qppm_operation_contract_def program from "FormalRV/Examples/Lookup/Lookup.qppm"
  for "program"
qppm_operation_contract_def exampleProgram from "FormalRV/Examples/Lookup/LookupLegacy.qppm"
  for "program"

theorem wrapper_found : wrapper.file.gadgets.find?
    (fun g ↦ g.name == wrapper.gadget.name) = some wrapper.gadget := rfl

theorem exampleWrapper_found : exampleWrapper.file.gadgets.find?
    (fun g ↦ g.name == exampleWrapper.gadget.name) = some exampleWrapper.gadget := rfl

theorem wrapper_budget (env : VarEnv) (ae : ArrEnv) :
    Budget wrapper.file.gadgets ae env wrapper.body
      (lookupCapsule.bound ((.var "d" : GExpr).eval env ae)
        ((.var "W" : GExpr).eval env ae)) := by
  apply Budget.call lookup_found
  exact lookupCapsule.budget _ lookup_found _ _ _ ae rfl rfl

theorem exampleWrapper_budget (env : VarEnv) (ae : ArrEnv) :
    Budget exampleWrapper.file.gadgets ae env exampleWrapper.body
      (exampleCapsule.bound ((.var "d" : GExpr).eval env ae)
        ((.var "W" : GExpr).eval env ae)) := by
  apply Budget.call example_found
  exact exampleCapsule.budget _ example_found _ _ _ ae rfl rfl

theorem wrapper_exists (env : VarEnv) (ae : ArrEnv) :
    ∃ cost, Run wrapper.file.gadgets ae env wrapper.body cost := by
  obtain ⟨cost, h⟩ := lookupCapsule.exists_run _ lookup_found _
    (bind lookup.gadget [ .var "d", .var "W", .var "addrBase", .var "ancBase",
      .var "posBase", .var "posStride", .var "W", .lit 0, .var "ctlW",
      .var "base", .var "tOff", .var "cb"] env ae) ae rfl
  exact ⟨cost, .call lookup_found rfl h⟩

theorem exampleWrapper_exists (env : VarEnv) (ae : ArrEnv) :
    ∃ cost, Run exampleWrapper.file.gadgets ae env exampleWrapper.body cost := by
  obtain ⟨cost, h⟩ := exampleCapsule.exists_run _ example_found _
    (bind exampleLookup.gadget [ .var "d", .var "W", .var "addrBase", .var "ancBase",
      .var "posBase", .var "posStride", .var "W", .lit 0, .var "ctrl",
      .var "base", .var "tOff", .var "cb"] env ae) ae rfl
  exact ⟨cost, .call example_found rfl h⟩

def frameCounts : Counts := { frame := .lit 1 }

theorem frame_value (de : DefEnv) (fuel : Nat) (c : Ctx) :
    frameCounts.Value de fuel c ⟨0, 1, 0⟩ := by
  simp [Counts.Value, frameCounts, evalF_lit_any]

theorem program_budget (env : VarEnv) (ae : ArrEnv) :
    Budget program.file.gadgets ae env program.body
      ((⟨0, 1, 0⟩ : Cost).add (lookupCapsule.bound
        ((.var "d" : GExpr).eval env ae) ((.var "W" : GExpr).eval env ae))) := by
  apply Budget.app
  · exact Budget.resolved _ _ _ _ rfl
  · apply Budget.call wrapper_found
    exact wrapper_budget _ ae

theorem exampleProgram_budget (env : VarEnv) (ae : ArrEnv) :
    Budget exampleProgram.file.gadgets ae env exampleProgram.body
      ((⟨0, 1, 0⟩ : Cost).add (exampleCapsule.bound
        ((.var "d" : GExpr).eval env ae) ((.var "W" : GExpr).eval env ae))) := by
  apply Budget.app
  · exact Budget.resolved _ _ _ _ rfl
  · apply Budget.call exampleWrapper_found
    exact exampleWrapper_budget _ ae

theorem program_exists (env : VarEnv) (ae : ArrEnv) :
    ∃ cost, Run program.file.gadgets ae env program.body cost := by
  apply Run.sequence_exists
  constructor
  · rfl
  · obtain ⟨cost, h⟩ := wrapper_exists
      (bind wrapper.gadget [ .var "d", .var "W", .var "addrBase", .var "ancBase",
        .var "posBase", .var "posStride", .var "ctlW", .lit 0, .lit 0,
        .add (.var "ctlW") (.lit 1)] env ae) ae
    exact ⟨cost, .call wrapper_found rfl h⟩

theorem exampleProgram_exists (env : VarEnv) (ae : ArrEnv) :
    ∃ cost, Run exampleProgram.file.gadgets ae env exampleProgram.body cost := by
  apply Run.sequence_exists
  constructor
  · rfl
  · obtain ⟨cost, h⟩ := exampleWrapper_exists
      (bind exampleWrapper.gadget [ .var "d", .var "W", .var "addrBase", .var "ancBase",
        .var "posBase", .var "posStride", .var "ctrl", .lit 0, .lit 0,
        .add (.var "ctrl") (.lit 1)] env ae) ae
    exact ⟨cost, .call exampleWrapper_found rfl h⟩

#verify_clean wrapper_found
#verify_clean exampleWrapper_found
#verify_clean wrapper_budget
#verify_clean exampleWrapper_budget
#verify_clean wrapper_exists
#verify_clean exampleWrapper_exists
#verify_clean frame_value
#verify_clean program_budget
#verify_clean exampleProgram_budget
#verify_clean program_exists
#verify_clean exampleProgram_exists

end FormalRV.Audit.CompilationApproximation_2026_09_05.LookupRetainedResources
