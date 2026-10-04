import FormalRV.Examples.GE2021Readout.ReadoutDeclarations
import FormalRV.QParamSpecSys.Materialize.MaterializeCompleteness
import FormalRV.QParamSpecSys.Closed.ClosedEnvironmentResources

/-! Bind the composed execution to the canonical file certificate and its printed budget.
Materialization follows from source correspondence; no expanded program is evaluated here.
Source ownership and opaque reservation memory remain the separate VMResources obligations. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutFile
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem materialized : ∃ fuel, Materialize.materialize fuel Input.program.witness
    Input.program.gadgets Input.program.body = some ReadoutAssembly.rootOps :=
  MaterializeCompleteness.executable ReadoutAssembly.root_source (by decide +kernel)

noncomputable def physical := ClosedEnvironmentResources.certificate program.env Input.program.env
  ReadoutResources.baseline ReadoutAssembly.root_closed

noncomputable def execution : StructuredResources.FileCertificate Input.timing Input.supply []
    Input.program where
  totals := ReadoutDeclarations.writtenTotals
  declared := by rfl
  parameterPoint := by decide +kernel
  widthsClosed := by decide +kernel
  timingDeclared := by decide +kernel
  fuel := materialized.choose
  ops := ReadoutAssembly.rootOps
  materialized := materialized.choose_spec
  region := physical
  bounds := ReadoutDeclarations.written

/-- The canonical whole-file physical resource theorem, including the authored budget. -/
noncomputable def certificate : ProgramResourceBounds.Certificate Input.machineFields
    Input.programFields Input.program where
  timing := Input.timing
  supply := Input.supply
  factories := []
  budget := Input.budget
  machine := Input.machine_bound
  factorySpecs := by simp
  budgetSpec := by decide +kernel
  execution := execution
  accepted := by
    change Input.budget.check physical = true
    rw [physical, ClosedEnvironmentResources.budget]
    exact ReadoutResources.bounds.2.2.1

theorem upper : certificate.execution.region.ledger.peak ≤ certificate.budget.qubits ∧
    ∀ window ∈ MachineContract.traceWindows certificate.timing Input.program.env
      certificate.execution.region.ops, window.2.1 ≤ certificate.budget.runtimeNs :=
  ProgramResourceBounds.upper_bounds certificate

theorem services (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight certificate.timing Input.program.env axis
      (extra := VerifiedResources.factoryDemand certificate.factories))
      (MachineContract.traceWindows certificate.timing Input.program.env
        certificate.execution.ops) time ≤ MachineContract.capacity certificate.supply axis :=
  ProgramResourceBounds.all_machine_services certificate axis time

theorem physical_bounds : 2187 ≤ physical.ledger.peak ∧ physical.ledger.peak ≤ 2871 ∧
    TextResourceAudit.completionNs Input.timing Input.program.env execution.ops ≤ 107127345 := by
  refine ⟨ProgramResourceBounds.data_qubit_floor physical, ReadoutResources.bounds.2.2.2.2.1, ?_⟩
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  change ∀ window ∈ MachineContract.traceWindows Input.timing Input.program.env
    ReadoutAssembly.rootOps, window.2.1 ≤ 107127345
  rw [ClosedEnvironmentResources.windows program.env Input.program.env _ _
    ReadoutAssembly.root_closed]
  exact (TextResourceAudit.completion_le_iff _ _ _ _).mp ReadoutCompletion.root_completion

/-- Every alternative legal execution needs the resident data, regardless of its schedule. -/
theorem qubit_floor {machine : MachineContract.Supply} {candidate : SysProg}
    (accepted : VerifiedResources.Certificate Input.timing Input.program.env machine []
      2187 candidate) :
    2187 ≤ accepted.ledger.peak := ProgramResourceBounds.data_qubit_floor accepted

theorem time_floor (candidate : List SysOp) (peak : Nat)
    (same : ProgramResourceBounds.SameInstructions execution.ops candidate)
    (accepted : MachineContract.check Input.timing Input.program.env Input.supply peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    85536000 ≤ TextResourceAudit.completionNs Input.timing Input.program.env candidate := by
  have work := ServiceWorkTransport.image
    (ClosedOperationEnvironment.images program.env Input.program.env ReadoutAssembly.rootOps
      ReadoutAssembly.root_closed) (timing := Input.timing) (factories := []) .routing
  have lower := ServiceWorkReuse.every_machine_schedule same accepted .routing
  change ProgramResourceBounds.work Input.timing Input.program.env [] .routing
    ReadoutAssembly.rootOps ≤ _ at lower
  rw [work, ReadoutRoutingWork.root_work] at lower
  change 1026432000 ≤ 12 * _ at lower
  omega

#verify_clean materialized
#verify_clean physical
#verify_clean execution
#verify_clean certificate
#verify_clean upper
#verify_clean services
#verify_clean physical_bounds
#verify_clean qubit_floor
#verify_clean time_floor
end FormalRV.Examples.GE2021Readout.ReadoutFile
