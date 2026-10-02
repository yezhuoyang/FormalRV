import FormalRV.Examples.GE2021PreparationShared.RetainedPreparation

/-! Human-visible returning-gadget control. Its body is checked against the exact
compiler prefix, while both maintenance loops and all child calls remain intact. -/
namespace FormalRV.Examples.GE2021PreparationShared.RetainedInput
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

sys_contract_text resource_source_text from
  "FormalRV/Examples/GE2021PreparationShared/retained.sysprog"
sys_def_shared program from "FormalRV/Examples/GE2021PreparationShared/retained.sysprog"
sys_public_resource_expressions expressions from
  "FormalRV/Examples/GE2021PreparationShared/retained.sysprog"
sys_gadget_interfaces interfaces from
  "FormalRV/Examples/GE2021PreparationShared/retained.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/GE2021PreparationShared/retained.sysprog"

def gadget := (program.gadgets.find? (fun g ↦ g.name == "prepareYReturn")).get (by rfl)
def declaration := (interfaces.find? (fun item ↦ item.1 == "prepareYReturn")).get (by rfl) |>.2
def fields := ParametricResourceSpec.evaluate EncoderInput.env expressions

theorem exact_body : gadget.body = RetainedPreparation.body := by rfl
theorem same_machine : machineFields = Input.machineFields := by rfl
theorem declared_budget : AuthoredResourceSpec.readBudget fields "prepareYReturn_" =
    some (⟨1358, 11396320⟩ : AuthoredResourceSpec.Budget) := by rfl
theorem declared_returns : CallLifetimeContract.returnCount fields "prepareYReturn" = some 729 := by rfl
theorem declared_lower :
    AuthoredResourceSpec.required fields "prepareYReturn_peak_qubits_min" = some 729 ∧
    AuthoredResourceSpec.required fields "prepareYReturn_runtime_ns_min" = some 9743500 := by
  exact ⟨rfl, rfl⟩

#verify_clean exact_body
#verify_clean same_machine
#verify_clean declared_budget
#verify_clean declared_returns
#verify_clean declared_lower
end FormalRV.Examples.GE2021PreparationShared.RetainedInput
