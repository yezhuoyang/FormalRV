import FormalRV.QParamSpecSys.Certificate.TextResourceAudit
import FormalRV.QParamSpecSys.SourceChecks.SourceCompletion

/-! Join source return bounds to the existing canonical physical resource certificates. -/
namespace FormalRV.QParamSpecSys.ProgramCompletion
open FormalRV.QParamSys.Parser

/-- The same file, timing, specification fields, and runtime budget bind both proof components. -/
theorem upper_bounds {machineFields specFields : List (String × Nat)} {file : SysFile}
    (resources : ProgramResourceBounds.Certificate machineFields specFields file)
    (returns : SourceCompletion.Certificate resources.timing specFields file
      resources.budget.runtimeNs) :
    resources.execution.region.ledger.peak ≤ resources.budget.qubits ∧
      resources.execution.region.ledger.peak ≤ resources.supply.qubits ∧
      ∀ finish, SourceCompletion.Event resources.timing file.gadgets file.witness [] 0
        file.body finish → finish ≤ resources.budget.runtimeNs := by
  refine ⟨(ProgramResourceBounds.upper_bounds resources).1, ?_, ?_⟩
  · exact MachineContract.check_qubit_bound _ _ _ _ _ resources.execution.region.capacity
  · intro finish event
    exact returns.all_events_finish event

/-- Chronologically reordered execution retains the same source call-return obligations. -/
theorem scheduled_upper_bounds {machineFields specFields : List (String × Nat)} {file : SysFile}
    (resources : TextResourceAudit.ScheduledCertificate machineFields specFields file)
    (returns : SourceCompletion.Certificate resources.timing specFields file
      resources.budget.runtimeNs) :
    resources.execution.region.ledger.peak ≤ resources.budget.qubits ∧
      resources.execution.region.ledger.peak ≤ resources.supply.qubits ∧
      ∀ finish, SourceCompletion.Event resources.timing file.gadgets file.witness [] 0
        file.body finish → finish ≤ resources.budget.runtimeNs := by
  refine ⟨(resources.budget.sound resources.execution.region resources.accepted).1, ?_, ?_⟩
  · exact MachineContract.check_qubit_bound _ _ _ _ _ resources.execution.region.capacity
  · intro finish event
    exact returns.all_events_finish event

#verify_clean upper_bounds
#verify_clean scheduled_upper_bounds
end FormalRV.QParamSpecSys.ProgramCompletion
