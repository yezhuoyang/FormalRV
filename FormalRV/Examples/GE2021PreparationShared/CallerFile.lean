import FormalRV.Examples.GE2021PreparationShared.CallerExecution
import FormalRV.Examples.GE2021PreparationShared.CallerRegisters
import FormalRV.QParamSpecSys.Materialize.MaterializeCompleteness
import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! Bind the composed execution to the exact parsed file, its virtual register
widths, machine and written upper/lower budgets. Source-service and completion
certificates are reused; canonical SourceOwnership remains a separate obligation. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerFile
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option Elab.async false

theorem executable : ∃ fuel, Materialize.materialize fuel RelocationInput.program.witness
    RelocationInput.program.gadgets RelocationInput.program.body = some CallerTrace.operations :=
  MaterializeCompleteness.executable CallerTrace.source CallerAdmission.certificate.declarations

noncomputable def file : StructuredResources.FileCertificate Input.timing Input.supply []
    RelocationInput.program where
  totals := CallerRegisters.totals
  declared := by rfl
  parameterPoint := by rfl
  widthsClosed := by rfl
  timingDeclared := by decide +kernel
  fuel := executable.choose
  ops := CallerTrace.operations
  materialized := executable.choose_spec
  region := CallerExecution.actual
  bounds := CallerRegisters.actual

noncomputable def physical : ProgramResourceBounds.Certificate RelocationInput.machineFields
    RelocationInput.fields RelocationInput.program where
  timing := Input.timing
  supply := Input.supply
  factories := []
  budget := ⟨1358, 22792727⟩
  machine := CallerExecution.machine_binding
  factorySpecs := by intro item member; cases member
  budgetSpec := RelocationInput.program_budget
  execution := file
  accepted := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true CallerExecution.upper.1, ?_⟩
    apply List.all_eq_true.mpr
    intro window member
    exact decide_eq_true ((TextResourceAudit.completion_le_iff _ _ _ _).mp
      CallerExecution.upper.2 window member)

theorem written_lower : DeclaredLowerBounds.readLower RelocationInput.fields =
    some (⟨729, 19487000⟩ : AuthoredResourceSpec.Budget) := by rfl

/-- The schedule inhabits the exact class used by the universal lower theorem. -/
theorem realized_bounds :
    729 ≤ physical.execution.region.ledger.peak ∧
    max physical.execution.region.ledger.peak CallerAdmission.certificate.memory.final.peak ≤
      1358 ∧
    19487000 ≤ TextResourceAudit.completionNs Input.timing RelocationInput.program.env
      physical.execution.ops ∧
    TextResourceAudit.completionNs Input.timing RelocationInput.program.env
      physical.execution.ops ≤ 22792727 :=
  ⟨CallerExecution.lower.1, CallerExecution.peak, CallerExecution.lower.2,
    CallerExecution.upper.2⟩

theorem every_schedule {width : Nat} {body : SysProg}
    (candidate : VerifiedResources.Certificate Input.timing RelocationInput.program.env
      Input.supply [] width body)
    (same : ProgramResourceBounds.SameInstructions physical.execution.ops candidate.ops) :
    729 ≤ candidate.ledger.peak ∧
      19487000 ≤ TextResourceAudit.completionNs Input.timing RelocationInput.program.env
        candidate.ops := CallerLowerBounds.every_schedule candidate same

theorem all_machine_services (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight Input.timing RelocationInput.program.env axis
      (extra := VerifiedResources.factoryDemand []))
      (MachineContract.traceWindows Input.timing RelocationInput.program.env
        physical.execution.ops) time ≤ MachineContract.capacity Input.supply axis :=
  ProgramResourceBounds.all_machine_services physical axis time

theorem all_call_reservations (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load CallerAdmission.certificate.block.groups axis time ≤
      MachineContract.capacity Input.supply axis :=
  CallerAdmission.certificate.services_fit axis time

#verify_clean executable
#verify_clean file
#verify_clean physical
#verify_clean written_lower
#verify_clean realized_bounds
#verify_clean every_schedule
#verify_clean all_machine_services
#verify_clean all_call_reservations
end FormalRV.Examples.GE2021PreparationShared.CallerFile
