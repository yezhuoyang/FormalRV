import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Load the complete compiled GE2021 readout without materializing its loops. Keep resource
clauses as expressions: a future caller proof must evaluate each gadget clause in its actual
argument scope. These input bindings are not a resource-admission certificate. -/
namespace FormalRV.Examples.GE2021Readout.Input
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

sys_contract_text resource_source_text from "FormalRV/Examples/GE2021Readout/readout.sysprog"
#sys_roundtrip "FormalRV/Examples/GE2021Readout/readout.sysprog"
sys_def_shared program from "FormalRV/Examples/GE2021Readout/readout.sysprog"
sys_contract_fields machineFields "machine" from "FormalRV/Examples/GE2021Readout/readout.sysprog"
sys_resource_expressions specExpressions from "FormalRV/Examples/GE2021Readout/readout.sysprog"

def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def programFields := ParametricResourceSpec.evaluate program.env specExpressions
def budget := (AuthoredResourceSpec.readBudget programFields).get (by decide +kernel)
def readout := (program.gadgets.find? (fun gadget ↦ gadget.name == "readout")).get (by rfl)
def extraction := (program.gadgets.find? (fun gadget ↦ gadget.name == "surfaceRound")).get (by rfl)

theorem machine_bound :
    AuthoredResourceSpec.machineBinds machineFields program timing supply = true := by
  decide +kernel

theorem written_program_bounds : budget.qubits = 2916 ∧ budget.runtimeNs = 721740000 ∧
    AuthoredResourceSpec.required programFields "peak_qubits_min" = some 2187 ∧
    AuthoredResourceSpec.required programFields "runtime_ns_min" = some 12700 := by
  decide +kernel

theorem loop_preserved : ∃ binder lo hi period body,
    readout.body = .forRange binder lo hi period body := by
  exact ⟨_, _, _, _, _, rfl⟩

#verify_clean machine_bound
#verify_clean written_program_bounds
#verify_clean loop_preserved
end FormalRV.Examples.GE2021Readout.Input
