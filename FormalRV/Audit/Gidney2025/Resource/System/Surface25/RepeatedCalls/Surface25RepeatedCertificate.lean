import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedAdmission
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedOwnership
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedCompletion
import FormalRV.QParamSpecSys.VMResources

/-! Full canonical resource admission of the parsed repeated engineering component.
Physical protocol/SSA execution and opaque call boundaries refer to the same source.
Both authored bounds are retained; this is not a full paper workload or an upstream
QEC compiler quantum-correctness theorem. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedCertificate
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25ServiceBounds
open Surface25RepeatedSource (file ops decodeOp)
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

noncomputable def source : VMResources.SourceObligations timing supply factories
    Surface25ParsedSpec.fields file 4455675 :=
  ⟨Surface25RepeatedOwnership.certificate, Surface25RepeatedAdmission.admission,
    Surface25RepeatedCompletion.certificate⟩

noncomputable def certificate : VMResources.Certificate Surface25ParsedSpec.machine
    Surface25ParsedSpec.fields file := ⟨Surface25ParsedSpec.physical, source⟩

theorem same_source : certificate.source.services.block.groups.flatMap
    GadgetServices.CertifiedGroup.ops = certificate.physical.execution.ops :=
  certificate.same_source

theorem physical_peak : certificate.physical.execution.region.ledger.peak = 1133 :=
  Surface25ParsedFile.exact_peak

theorem reserved_peak : certificate.source.services.memory.final.peak = 1133 :=
  Surface25RepeatedAdmission.exact_peak

theorem no_private_returns : certificate.source.services.memory.final.outside.live.map
    Lifetimes.Lease.key = Surface25Memory.inputs := Surface25RepeatedAdmission.no_private_returns

theorem physical_finish : TextResourceAudit.completionNs timing program.env (ops 21) = 4455675 := by
  apply Nat.le_antisymm Surface25ParsedFile.time_bounds.2
  have present : decodeOp 20 ∈ ops 21 := List.mem_flatMap.mpr
    ⟨20, by decide, List.mem_append_right _ (by simp)⟩
  have bound := (TextResourceAudit.completion_le_iff timing program.env (ops 21) _).mp
    (Nat.le_refl _) _ (List.mem_map.mpr ⟨decodeOp 20, present, rfl⟩)
  exact bound

theorem exact_resources : TextResourceAudit.Matches certificate.physical 1133 4455675 :=
  ⟨physical_peak, physical_finish⟩

theorem all_reserved_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load source.services.block.groups axis time ≤ MachineContract.capacity supply axis :=
  source.reserved_services axis time

theorem all_physical_services (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env certificate.physical.execution.ops) time ≤
        MachineContract.capacity supply axis :=
  VerifiedResources.services_fit certificate.physical.execution.region axis time

theorem all_returns {finish : Nat}
    (event : SourceCompletion.Event timing file.gadgets file.witness [] 0 file.body finish) :
    finish ≤ 4455675 := source.call_returns event

theorem whole_call_exclusion : source.ownership.regions.Pairwise (fun a b ↦
    SourceOwnership.interferes a b = true → List.Disjoint a.footprint b.footprint) :=
  source.quantum_exclusion

theorem machine_qubits : max certificate.physical.execution.region.ledger.peak
    certificate.source.services.memory.final.peak ≤ supply.qubits := certificate.machine_qubits

theorem authored_upper : max certificate.physical.execution.region.ledger.peak
    certificate.source.services.memory.final.peak ≤ Surface25ParsedSpec.upper.qubits ∧
    TextResourceAudit.completionNs timing program.env (ops 21) ≤
      Surface25ParsedSpec.upper.runtimeNs :=
  ⟨certificate.qubits, Surface25ParsedFile.time_bounds.2⟩

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 625 body)
    (same : ProgramResourceBounds.SameInstructions (ops 21) candidate.ops) :
    Surface25ParsedSpec.lower.qubits ≤ candidate.ledger.peak ∧
      Surface25ParsedSpec.lower.runtimeNs ≤ TextResourceAudit.completionNs timing program.env
        candidate.ops := Surface25ParsedSpec.every_schedule candidate same

theorem lower_domain_nonempty :
    Surface25ParsedSpec.lower.qubits ≤ certificate.physical.execution.region.ledger.peak ∧
    Surface25ParsedSpec.lower.runtimeNs ≤ TextResourceAudit.completionNs timing program.env
      certificate.physical.execution.ops :=
  every_schedule certificate.physical.execution.region (List.Perm.refl _)

#verify_clean source
#verify_clean certificate
#verify_clean same_source
#verify_clean physical_peak
#verify_clean reserved_peak
#verify_clean no_private_returns
#verify_clean physical_finish
#verify_clean exact_resources
#verify_clean all_reserved_services
#verify_clean all_physical_services
#verify_clean all_returns
#verify_clean whole_call_exclusion
#verify_clean machine_qubits
#verify_clean authored_upper
#verify_clean every_schedule
#verify_clean lower_domain_nonempty
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedCertificate
