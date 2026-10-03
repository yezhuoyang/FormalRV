import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Admission.Surface25Protocol
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Admission.Surface25PhysicalChecks
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25Materialized
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25SourceObligations
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Certificates.Surface25LowerBounds

/-! Full resource admission of the fixed 5209-operation engineering component, using the
compiler's actual printed times. Physical lifetime/protocol/SSA and all service capacities
are combined with the opaque source obligations. This is not a paper-machine conclusion or
a proof of the upstream QEC compiler's quantum correctness. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25ResourceCertificate
open FormalRV.System.SysProg FormalRV.QParamSpecSys Surface25Completion Surface25ServiceBounds
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

theorem returned : VerifiedResources.closed Surface25Memory.memory.final.outside = true := by
  apply List.all_eq_true.mpr
  intro lease member
  have key : lease.key ∈ Surface25Memory.inputs := by
    rw [← Surface25Memory.exact_returns]
    exact List.mem_map.mpr ⟨lease, member, rfl⟩
  obtain ⟨i, _, same⟩ := List.mem_map.mp key
  exact beq_iff_eq.mpr (congrArg Prod.fst same.symm)

def region : VerifiedResources.Certificate timing program.env supply factories 625
    (Materialize.asProgram Surface25Trace.ops) where
  ops := Surface25Trace.ops
  exactTrace := Materialize.flatten_asProgram _
  supportedTrace := Surface25PhysicalChecks.supported
  factoryContracts := Surface25PhysicalChecks.factories
  ledger := Surface25Memory.memory.final.outside
  lifetime := Surface25LocalMemory.full_lifetime
  protocol := by rw [Surface25Protocol.checked]; rfl
  returned := returned
  capacity := by
    rw [← PrimitiveCallMemory.peak_eq Surface25Memory.memory]
    exact canonical

theorem physical_peak : region.ledger.peak = 1133 :=
  (PrimitiveCallMemory.peak_eq Surface25Memory.memory).symm.trans Surface25Memory.exact_peak

theorem physical_finish : TextResourceAudit.completionNs timing program.env
    Surface25Trace.ops = 212175 := by decide +kernel

noncomputable def execution : StructuredResources.FileCertificate timing supply factories program where
  totals := Surface25PhysicalChecks.totals
  declared := by decide +kernel
  parameterPoint := by decide +kernel
  widthsClosed := by decide +kernel
  timingDeclared := by decide +kernel
  fuel := Surface25Materialized.traversalFuel
  ops := Surface25Trace.ops
  materialized := Surface25Materialized.exact
  region := region
  bounds := Surface25PhysicalChecks.bounds

theorem budget_accepted : budget.check region = true := by
  simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  constructor
  · rw [physical_peak]
    decide +kernel
  · exact (TextResourceAudit.completion_le_iff timing program.env Surface25Trace.ops
      budget.runtimeNs).mp (by rw [physical_finish]; exact Nat.le_refl _)

noncomputable def physical : ProgramResourceBounds.Certificate machineFields fields program where
  timing := timing
  supply := supply
  factories := factories
  budget := budget
  machine := Surface25SourceObligations.machine_binds
  factorySpecs := by decide +kernel
  budgetSpec := budget_declared
  execution := execution
  accepted := budget_accepted

noncomputable def certificate : VMResources.Certificate machineFields fields program :=
  ⟨physical, Surface25SourceObligations.source⟩

theorem exact_resources : TextResourceAudit.Matches physical 1133 212175 :=
  ⟨physical_peak, physical_finish⟩

theorem all_machine_services (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env region.ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 625 body)
    (same : ProgramResourceBounds.SameInstructions Surface25Trace.ops candidate.ops) :
    625 ≤ candidate.ledger.peak ∧
      189000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  Surface25LowerBounds.every_full_schedule candidate same

/-- A fully admitted physical candidate witnesses the domain quantified by the lower bound. -/
theorem lower_domain_nonempty :
    625 ≤ region.ledger.peak ∧ 189000 ≤ TextResourceAudit.completionNs timing program.env region.ops :=
  every_schedule region (List.Perm.refl _)

#verify_clean returned
#verify_clean region
#verify_clean physical_peak
#verify_clean physical_finish
#verify_clean execution
#verify_clean budget_accepted
#verify_clean physical
#verify_clean certificate
#verify_clean exact_resources
#verify_clean all_machine_services
#verify_clean every_schedule
#verify_clean lower_domain_nonempty
end FormalRV.Audit.SystemPaperInputs.Surface25ResourceCertificate
