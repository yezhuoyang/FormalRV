import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveLocalAssembly
import FormalRV.QParamSpecSys.Commands.DeclaredOperationLowerBounds

/-! One local execution supplies storage and memory, including release of both private ancillas.
The original whole-program checker also admits this source with its authored upper and lower
bounds. Local primitive readiness and the opaque caller's return boundary remain distinct. -/
namespace FormalRV.Examples.ScalableResourceBounds.PrimitiveLocalParts
open FormalRV.System.SysProg FormalRV.QParamSpecSys CallContractAssembly
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_certify_operation_bounded_resources from
  "FormalRV/Examples/ScalableResourceBounds/primitive_local.sysprog"

def localProof : LocalProof timing program.env specFields "preparePulse" 0 1600 raw
    (raw.map CallMemory.Action.primitive) := by primitive_local_by_parts

def declaration : SysGadget := program.gadgets[0]'(by decide +kernel)

theorem local_source : Materialize.Expands program.gadgets program.witness
    [("q", 0), ("base", 0)] ["preparePulse"] 0 declaration.body raw :=
  Materialize.expand_sound (fuel := 64) (by decide +kernel)

theorem local_peak_and_returns : localProof.storage.ledger.peak = 3 ∧
    localProof.storage.ledger.live.map Lifetimes.Lease.key = [(Reg.data, 0)] := by
  decide +kernel

theorem original_local_checker :
    (CallLifetimeContract.certify timing program.env specFields "preparePulse" 0 1600 raw).bind
      (fun storage ↦ LocalProof.certify storage (raw.map CallMemory.Action.primitive)) =
        some localProof := by
  rw [CallLifetimeContract.certify_eq localProof.storage]
  exact LocalProof.certify_eq localProof

theorem primitive_and_opaque_readiness :
    localProof.memory.final.outside.live.map Lifetimes.Lease.busyUntil = [137] ∧
      source_services.memory.final.outside.live.map Lifetimes.Lease.busyUntil = [1600] := by
  decide +kernel

theorem observed_physical : TextResourceAudit.ScheduledMatches certificate 3 1575 := by
  decide +kernel

theorem all_call_returns {finish : Nat}
    (event : SourceCompletion.Event timing program.gadgets program.witness [] 0
      program.body finish) : finish ≤ 1600 :=
  vm_certificate.source.call_returns event

theorem reserved_qubits :
    max certificate.execution.region.ledger.peak source_services.memory.final.peak ≤ 3 :=
  vm_certificate.qubits

theorem all_reserved_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load source_services.block.groups axis time ≤ MachineContract.capacity supply axis :=
  vm_certificate.source.reserved_services axis time

theorem declared_lower : lower_certificate.lower.qubits = 1 ∧
    lower_certificate.lower.runtimeNs = 1301 := by decide +kernel

theorem every_admitted_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 1 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    1 ≤ candidate.ledger.peak ∧
      1301 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

theorem early_return_rejected :
    LocalProof.certifyMemory specFields "preparePulse" 0 1574 localProof.memory = none := by
  decide +kernel

def tightFields := specFields.map fun (name, value) ↦
  (name, if name == "preparePulse_peak_qubits_max" then 2 else value)

theorem low_budget_rejected :
    LocalProof.certifyMemory tightFields "preparePulse" 0 1600 localProof.memory = none := by
  decide +kernel

def unreleased := raw.filter fun op ↦ match op.kind with
  | .releaseAncilla _ => false
  | _ => true

def leakMemory : CallMemory.Certificate timing program.env
    (unreleased.map CallMemory.Action.primitive) (SourceServices.localInputs program.env unreleased) :=
  by call_memory_by_parts

theorem leak_rejected :
    LocalProof.certifyMemory specFields "preparePulse" 0 1600 leakMemory = none := by
  decide +kernel

def slowerPreparation : SysParams := { timing with resetNs := 1302 }

theorem slower_preparation_rejected : CallMemory.certify slowerPreparation program.env
    (raw.map CallMemory.Action.primitive) (SourceServices.localInputs program.env raw) = none := by
  decide +kernel

theorem faster_preparation_changes_latency_evidence :
    ¬ 1301 ≤ TextResourceAudit.durationFloor { timing with resetNs := 1300 } program.env raw := by
  decide +kernel

#verify_clean localProof
#verify_clean local_source
#verify_clean local_peak_and_returns
#verify_clean original_local_checker
#verify_clean primitive_and_opaque_readiness
#verify_clean observed_physical
#verify_clean all_call_returns
#verify_clean reserved_qubits
#verify_clean all_reserved_services
#verify_clean declared_lower
#verify_clean every_admitted_schedule
#verify_clean early_return_rejected
#verify_clean low_budget_rejected
#verify_clean leakMemory
#verify_clean leak_rejected
#verify_clean slower_preparation_rejected
#verify_clean faster_preparation_changes_latency_evidence
end FormalRV.Examples.ScalableResourceBounds.PrimitiveLocalParts
