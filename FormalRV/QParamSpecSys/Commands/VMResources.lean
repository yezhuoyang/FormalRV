import FormalRV.QParamSpecSys.Certificate.TextResourceAudit
import FormalRV.QParamSpecSys.SourceChecks.SourceOwnership
import FormalRV.QParamSpecSys.SourceAssembly.SourceServices
import FormalRV.QParamSpecSys.Materialize.MaterializeDeterminism

/-!
# VM resource certificates with source obligations

This module defines the final VM resource certificates, `Certificate` and `ScheduledCertificate`, which
keep the `SourceObligations` that disappear when calls are expanded (`SourceObligations.certify`). All
execution, ownership, service and lifetime proofs reuse the canonical checkers; the results include
`Certificate.same_source`, `Certificate.qubits`, `Certificate.machine_qubits`,
`SourceObligations.reserved_budget`, `SourceObligations.reserved_services`,
`SourceObligations.call_returns` and `SourceObligations.quantum_exclusion`. A physical trace certificate
alone does not establish opaque-call admission.
-/
namespace FormalRV.QParamSpecSys.VMResources
open FormalRV.System.SysProg FormalRV.QParamSys.Parser
set_option autoImplicit false

structure SourceObligations (timing : SysParams) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (fields : List (String × Nat))
    (file : SysFile) (deadline : Nat) where
  ownership : SourceOwnership.Certificate timing file
  services : SourceServices.Certificate timing (VerifiedResources.factoryDemand factories)
    fields supply file
  completion : SourceCompletion.Certificate timing fields file deadline

/-- Fail closed unless all three source-level obligations are admitted together. -/
def SourceObligations.certify (fuel : Nat) (timing : SysParams)
    (supply : MachineContract.Supply) (factories : List VerifiedResources.FactoryFootprint)
    (fields : List (String × Nat)) (file : SysFile) (deadline : Nat) :
    Option (SourceObligations timing supply factories fields file deadline) := do
  let ownership ← SourceOwnership.certify fuel timing file
  let services ← SourceServices.certify fuel timing (VerifiedResources.factoryDemand factories)
    fields supply file
  if accepted : SourceCompletion.check timing file.gadgets file.witness fields fuel
      [] [] 0 file.body deadline = true then
    return ⟨ownership, services, ⟨fuel, accepted⟩⟩
  else none

/-- Full admission for a retained chronological source trace. -/
structure Certificate (machineFields specFields : List (String × Nat)) (file : SysFile) where
  physical : ProgramResourceBounds.Certificate machineFields specFields file
  source : SourceObligations physical.timing physical.supply physical.factories specFields file
    physical.budget.runtimeNs

/-- Full admission for the existing indexed schedule of the same source file. -/
structure ScheduledCertificate (machineFields specFields : List (String × Nat))
    (file : SysFile) where
  physical : TextResourceAudit.ScheduledCertificate machineFields specFields file
  source : SourceObligations physical.timing physical.supply physical.factories specFields file
    physical.budget.runtimeNs

variable {machineFields specFields : List (String × Nat)} {file : SysFile}

theorem Certificate.same_source (certificate : Certificate machineFields specFields file) :
    certificate.source.services.block.groups.flatMap GadgetServices.CertifiedGroup.ops =
      certificate.physical.execution.ops :=
  Materialize.expands_unique certificate.source.services.source
    (StructuredResources.source_expanded certificate.physical.execution)

theorem ScheduledCertificate.same_source
    (certificate : ScheduledCertificate machineFields specFields file) :
    certificate.source.services.block.groups.flatMap GadgetServices.CertifiedGroup.ops =
      certificate.physical.execution.raw :=
  Materialize.expands_unique certificate.source.services.source
    (Materialize.materialize_sound certificate.physical.execution.materialized).2

theorem SourceObligations.reserved_budget {timing : SysParams}
    {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {deadline : Nat} (source : SourceObligations timing supply factories specFields file deadline)
    (budget : AuthoredResourceSpec.Budget)
    (named : AuthoredResourceSpec.readBudget specFields = some budget) :
    source.services.memory.final.peak ≤ budget.qubits ∧
      source.services.memory.final.peak ≤ supply.qubits := by
  have same := Option.some.inj (source.services.budgetBound.symm.trans named)
  exact ⟨same ▸ source.services.memoryBudget, source.services.memoryCapacity⟩

/-- Both physical allocation and complete opaque frames obey the authored qubit limit. -/
theorem Certificate.qubits (certificate : Certificate machineFields specFields file) :
    max certificate.physical.execution.region.ledger.peak
      certificate.source.services.memory.final.peak ≤ certificate.physical.budget.qubits :=
  max_le (ProgramResourceBounds.upper_bounds certificate.physical).1
    (certificate.source.reserved_budget _ certificate.physical.budgetSpec).1

theorem ScheduledCertificate.qubits
    (certificate : ScheduledCertificate machineFields specFields file) :
    max certificate.physical.execution.region.ledger.peak
      certificate.source.services.memory.final.peak ≤ certificate.physical.budget.qubits :=
  max_le (certificate.physical.budget.sound certificate.physical.execution.region
      certificate.physical.accepted).1
    (certificate.source.reserved_budget _ certificate.physical.budgetSpec).1

/-- Every reserved service axis, including each bandwidth, is bounded at every time. -/
theorem SourceObligations.reserved_services {timing : SysParams}
    {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {deadline : Nat} (source : SourceObligations timing supply factories specFields file deadline)
    (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load source.services.block.groups axis time ≤
      MachineContract.capacity supply axis := source.services.services_fit axis time

theorem SourceObligations.call_returns {timing : SysParams}
    {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {deadline finish : Nat}
    (source : SourceObligations timing supply factories specFields file deadline)
    (event : SourceCompletion.Event timing file.gadgets file.witness [] 0 file.body finish) :
    finish ≤ deadline := source.completion.all_events_finish event

theorem SourceObligations.quantum_exclusion {timing : SysParams}
    {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {deadline : Nat} (source : SourceObligations timing supply factories specFields file deadline) :
    source.ownership.regions.Pairwise (fun a b ↦ SourceOwnership.interferes a b = true →
      List.Disjoint a.footprint b.footprint) := source.ownership.pairwise_disjoint

theorem Certificate.machine_qubits (certificate : Certificate machineFields specFields file) :
    max certificate.physical.execution.region.ledger.peak
      certificate.source.services.memory.final.peak ≤ certificate.physical.supply.qubits :=
  max_le (MachineContract.check_qubit_bound _ _ _ _ _
    certificate.physical.execution.region.capacity) certificate.source.services.memoryCapacity

theorem ScheduledCertificate.machine_qubits
    (certificate : ScheduledCertificate machineFields specFields file) :
    max certificate.physical.execution.region.ledger.peak
      certificate.source.services.memory.final.peak ≤ certificate.physical.supply.qubits :=
  max_le (MachineContract.check_qubit_bound _ _ _ _ _
    certificate.physical.execution.region.capacity) certificate.source.services.memoryCapacity

#verify_clean Certificate.same_source
#verify_clean SourceObligations.certify
#verify_clean ScheduledCertificate.same_source
#verify_clean SourceObligations.reserved_budget
#verify_clean Certificate.qubits
#verify_clean ScheduledCertificate.qubits
#verify_clean SourceObligations.reserved_services
#verify_clean SourceObligations.call_returns
#verify_clean SourceObligations.quantum_exclusion
#verify_clean Certificate.machine_qubits
#verify_clean ScheduledCertificate.machine_qubits
end FormalRV.QParamSpecSys.VMResources
