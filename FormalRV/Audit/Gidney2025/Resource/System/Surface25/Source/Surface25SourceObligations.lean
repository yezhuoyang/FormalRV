import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Certificates.Surface25Caller
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25Ownership
import FormalRV.QParamSpecSys.VMResources

/-! All canonical source obligations for the engineering component: full-window ownership,
opaque memory, services and source completion. This is the source half of a VM certificate;
complete physical protocol/SSA admission and upstream quantum correctness remain separate. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25SourceObligations
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def source : VMResources.SourceObligations timing Surface25ServiceBounds.supply
    Surface25ServiceBounds.factories fields program 212175 :=
  ⟨Surface25Ownership.ownership, Surface25Caller.admission, completion⟩

theorem machine_binds : AuthoredResourceSpec.machineBinds Surface25ServiceBounds.machineFields
    program timing Surface25ServiceBounds.supply = true := Surface25Ownership.machine_declared

theorem reserved_qubits : source.services.memory.final.peak ≤ 1352 ∧
    source.services.memory.final.peak ≤ Surface25ServiceBounds.supply.qubits :=
  source.reserved_budget budget budget_declared

theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load source.services.block.groups axis time ≤
      MachineContract.capacity Surface25ServiceBounds.supply axis :=
  source.reserved_services axis time

theorem every_completion {finish : Nat}
    (event : SourceCompletion.Event timing program.gadgets program.witness [] 0 program.body finish) :
    finish ≤ 212175 := source.call_returns event

theorem whole_call_exclusion : source.ownership.regions.Pairwise (fun a b ↦
    SourceOwnership.interferes a b = true → List.Disjoint a.footprint b.footprint) :=
  source.quantum_exclusion

#verify_clean source
#verify_clean machine_binds
#verify_clean reserved_qubits
#verify_clean every_service
#verify_clean every_completion
#verify_clean whole_call_exclusion
end FormalRV.Audit.SystemPaperInputs.Surface25SourceObligations
