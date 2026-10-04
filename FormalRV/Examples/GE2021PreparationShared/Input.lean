import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Commands.GadgetInterfaceSpec

/-! Read the shared distance-27 preparation with its public machine and gadget contracts.
Only the primitive extraction body is cached. Preparation loops and call sites stay intact. -/
namespace FormalRV.Examples.GE2021PreparationShared.Input
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

sys_contract_text resource_source_text from
  "FormalRV/Examples/GE2021PreparationShared/input.sysprog"
sys_def_shared program from "FormalRV/Examples/GE2021PreparationShared/input.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/GE2021PreparationShared/input.sysprog"
sys_public_resource_expressions specExpressions from
  "FormalRV/Examples/GE2021PreparationShared/input.sysprog"
sys_gadget_interfaces interfaces from "FormalRV/Examples/GE2021PreparationShared/input.sysprog"

def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def ancilla := (program.gadgets.find? (fun g ↦ g.name == "surfaceRoundLogicalAncilla")).get
  (by rfl)
sys_trace operations := Lifetimes.flatten ancilla.body

theorem source_flat : Lifetimes.flatten ancilla.body = some operations := by rfl

theorem machine_bound :
    AuthoredResourceSpec.machineBinds machineFields program timing supply = true := by
  decide +kernel

theorem operation_count : operations.length = 6084 := by decide +kernel

#verify_clean source_flat
#verify_clean machine_bound
#verify_clean operation_count
end FormalRV.Examples.GE2021PreparationShared.Input
