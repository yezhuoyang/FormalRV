import FormalRV.QParamSpecSys.CallMemory.CallMemoryClosedCalls
import FormalRV.QParamSpecSys.Commands.DeclaredOperationLowerBounds

/-! A varied-machine control for closed private blocks. The parsed four-call witness receives
the existing full VM resource certificate and an every-schedule latency lower bound. Its opaque
actions and final ledger are tied exactly to the quantified repeated-call memory theorem. -/
namespace FormalRV.Examples.GuardedInstrument.ClosedPrivateCalls
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_certify_operation_bounded_resources from
  "FormalRV/Examples/GuardedInstrument/closed_private_calls.sysprog"

def privateKeys (i : Nat) : List Lifetimes.Key := [(.anc, 2 * i), (.anc, 2 * i + 1)]

def family (n : Nat) : CallMemory.Certificate timing program.env
    (CallMemoryIterations.actions
      (CallMemoryClosedCalls.body (.data, 0) privateKeys 2 17 1800) n) [(.data, 0)] :=
  CallMemoryClosedCalls.certificate timing program.env (.data, 0) privateKeys 2 17 1800 n
    (by decide +kernel) (fun i ↦ by simp [privateKeys, Lifetimes.unique])
    (fun i ↦ by simp [privateKeys])

theorem every_count_peak (n : Nat) : (family n).final.peak = if n = 0 then 1 else 3 := by
  cases n <;> rfl

theorem actual_call_actions : source_services.block.actions =
    CallMemoryIterations.actions (CallMemoryClosedCalls.body (.data, 0) privateKeys 2 17 1800) 4 := by
  decide +kernel

theorem actual_final_memory : source_services.memory.final = (family 4).final := by
  decide +kernel

theorem observed_physical : TextResourceAudit.ScheduledMatches certificate 3 6554 := by
  decide +kernel

theorem reserved_qubits :
    max certificate.execution.region.ledger.peak source_services.memory.final.peak ≤ 3 :=
  vm_certificate.qubits

theorem all_call_returns {finish : Nat}
    (event : SourceCompletion.Event timing program.gadgets program.witness [] 0
      program.body finish) : finish ≤ 7217 :=
  vm_certificate.source.call_returns event

theorem all_reserved_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load source_services.block.groups axis time ≤
      MachineContract.capacity supply axis :=
  vm_certificate.source.reserved_services axis time

theorem every_admitted_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 1 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    1 ≤ candidate.ledger.peak ∧
      900 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

#verify_clean family
#verify_clean every_count_peak
#verify_clean actual_call_actions
#verify_clean actual_final_memory
#verify_clean observed_physical
#verify_clean reserved_qubits
#verify_clean all_call_returns
#verify_clean all_reserved_services
#verify_clean every_admitted_schedule
end FormalRV.Examples.GuardedInstrument.ClosedPrivateCalls
