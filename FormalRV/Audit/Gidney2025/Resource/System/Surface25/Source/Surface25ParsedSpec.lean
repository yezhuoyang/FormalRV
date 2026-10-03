import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25ParsedFile

/-! Both printed program resource bounds and the actual machine are attached to the
109389-operation parsed source. This is physical/source resource admission; the separate
opaque-call ownership/service/completion certificate still has to be composed. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25ParsedSpec
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25ServiceBounds
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

sys_contract_fields machine "machine" from
  "FormalRV/Audit/Resource/PaperInputs/components/Gidney2025Surface25Fast/repeat21.sysprog"
sys_contract_fields fields "spec" from
  "FormalRV/Audit/Resource/PaperInputs/components/Gidney2025Surface25Fast/repeat21.sysprog"

def upper : AuthoredResourceSpec.Budget := ⟨1352, 4455675⟩
def lower : AuthoredResourceSpec.Budget := ⟨625, 3969000⟩

theorem machine_declared : AuthoredResourceSpec.machineBinds machine Surface25RepeatedSource.file
    timing supply = true := by decide +kernel

theorem upper_declared : AuthoredResourceSpec.readBudget fields = some upper := by decide +kernel
theorem lower_declared : DeclaredLowerBounds.readLower fields = some lower := by decide +kernel

theorem upper_accepted : upper.check Surface25ParsedFile.certificate.region = true := by
  simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  constructor
  · rw [Surface25ParsedFile.exact_peak]
    decide +kernel
  · exact (TextResourceAudit.completion_le_iff timing program.env
      Surface25ParsedFile.certificate.ops upper.runtimeNs).mp Surface25ParsedFile.time_bounds.2

noncomputable def physical : ProgramResourceBounds.Certificate machine fields
    Surface25RepeatedSource.file where
  timing := timing
  supply := supply
  factories := factories
  budget := upper
  machine := machine_declared
  factorySpecs := by decide +kernel
  budgetSpec := upper_declared
  execution := Surface25ParsedFile.certificate
  accepted := upper_accepted

def lower_certificate : DeclaredLowerBounds.ServiceCertificate fields timing program.env supply
    factories (Surface25RepeatedSource.ops 21) 625 where
  lower := lower
  declared := lower_declared
  initialQubits := Nat.le_refl _
  axis := .routing
  work := by
    rw [Surface25ParsedResources.all_work, Surface25LowerBounds.routing_work]
    decide +kernel

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 625 body)
    (same : ProgramResourceBounds.SameInstructions (Surface25RepeatedSource.ops 21) candidate.ops) :
    lower.qubits ≤ candidate.ledger.peak ∧
      lower.runtimeNs ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

theorem actual_satisfies_both :
    lower.qubits ≤ physical.execution.region.ledger.peak ∧
    physical.execution.region.ledger.peak ≤ upper.qubits ∧
    lower.runtimeNs ≤ TextResourceAudit.completionNs timing program.env physical.execution.ops ∧
    TextResourceAudit.completionNs timing program.env physical.execution.ops ≤ upper.runtimeNs :=
  ⟨(Surface25ParsedResources.lower_domain_nonempty 21).1,
    (ProgramResourceBounds.upper_bounds physical).1,
    Surface25ParsedFile.time_bounds⟩

#verify_clean machine_declared
#verify_clean upper_declared
#verify_clean lower_declared
#verify_clean upper_accepted
#verify_clean physical
#verify_clean lower_certificate
#verify_clean every_schedule
#verify_clean actual_satisfies_both
end FormalRV.Audit.SystemPaperInputs.Surface25ParsedSpec
