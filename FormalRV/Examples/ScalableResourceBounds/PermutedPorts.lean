import FormalRV.QParamSpecSys.CallLeases.PermutedPrimitiveStorage
import FormalRV.QParamSpecSys.Commands.DeclaredOperationLowerBounds

/-! A complete parsed source with reversed borrowed-port order and released private workspace.
The new assembler reuses a register-order execution; the canonical checker and VM independently
check the actual source. The printed lower bound is the conservative decoder-duration floor. -/
namespace FormalRV.Examples.ScalableResourceBounds.PermutedPorts
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_certify_operation_bounded_resources from
  "FormalRV/Examples/ScalableResourceBounds/permuted_ports.sysprog"

def inputs : List Lifetimes.Key := [(.data, 0), (.data, 1)]
def reference := certificate.execution.region.ledger

theorem executed : Lifetimes.run timing program.env raw (Lifetimes.initial inputs) =
    some reference := by decide +kernel

theorem events : CallMemory.events program.env (raw.map CallMemory.Action.primitive) =
    raw.map CallMemory.Event.primitive := by decide +kernel

theorem ports : (SourceServices.localInputs program.env raw).Perm inputs := by decide +kernel
theorem actual_port_order : SourceServices.localInputs program.env raw =
    [(Reg.data, 1), (.data, 0)] := by decide +kernel

def storage := PermutedPrimitiveStorage.ofRun (fields := specFields)
  (name := "prepareSense") (start := 0) (finish := 2587) executed events ports
  ⟨3, 2587⟩ (by decide +kernel) 0 (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

def localProof := CallContractAssembly.LocalProof.ofStorage storage

theorem canonical_storage : CallLifetimeContract.certify timing program.env specFields
    "prepareSense" 0 2587 raw = some storage := CallLifetimeContract.certify_eq storage

theorem exact_peak : localProof.memory.final.peak = 3 := by decide +kernel
theorem returns : localProof.storage.ledger.live.map Lifetimes.Lease.key =
    [(Reg.data, 1), (.data, 0)] := by decide +kernel

theorem physical_result : TextResourceAudit.ScheduledMatches certificate 3 2587 := by
  decide +kernel

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load source_services.block.groups axis time ≤ MachineContract.capacity supply axis :=
  vm_certificate.source.reserved_services axis time

theorem every_admitted_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 2 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    2 ≤ candidate.ledger.peak ∧
      1700 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

#verify_clean executed
#verify_clean events
#verify_clean ports
#verify_clean actual_port_order
#verify_clean storage
#verify_clean localProof
#verify_clean canonical_storage
#verify_clean exact_peak
#verify_clean returns
#verify_clean physical_result
#verify_clean all_services
#verify_clean every_admitted_schedule
end FormalRV.Examples.ScalableResourceBounds.PermutedPorts
