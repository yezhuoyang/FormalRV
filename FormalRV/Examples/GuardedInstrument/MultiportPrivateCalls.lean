import FormalRV.QParamSpecSys.CallMemory.CallMemoryClosedFamily
import FormalRV.QParamSpecSys.Commands.DeclaredOperationLowerBounds

/-! A parsed source with changing borrowed pairs, untouched caller ports and variable private
blocks. The full four-call certificate is separate from the memory theorem for every loop count.
The latter uses the canonical family rule without interpreting each loop occurrence again. -/
namespace FormalRV.Examples.GuardedInstrument.MultiportPrivateCalls
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_certify_operation_bounded_resources from
  "FormalRV/Examples/GuardedInstrument/multiport_private_calls.sysprog"

def inputs : List Lifetimes.Key := [(.data, 0), (.data, 1), (.data, 2), (.data, 3)]

def privateKeys (i : Nat) : List Lifetimes.Key :=
  (List.range (1 + i % 3)).map fun j ↦ (.anc, 3 * i + j)

def summaries (i : Nat) : CallMemory.Summary :=
  ⟨17 + i * 2000, 17 + (i + 1) * 2000,
    [(.data, i % 3), (.data, i % 3 + 1)], privateKeys i, 1 + i % 3, []⟩

theorem scopes (i : Nat) : CallMemoryClosedFamily.Scope inputs (summaries i) := by
  have residue : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases residue with h | h | h <;> constructor <;>
    simp [summaries, privateKeys, inputs, h, CallMemory.Summary.valid,
      Lifetimes.unique, List.range_succ, Nat.add_mul]

theorem positive (i : Nat) : (summaries i).start < (summaries i).finish := by
  simp [summaries, Nat.add_mul]

theorem separated (i j : Nat) (less : i < j) :
    (summaries i).finish ≤ (summaries j).start := by
  simp only [summaries]
  omega

theorem room (i : Nat) : inputs.length + (summaries i).privateSlots ≤ 7 := by
  simp only [inputs, List.length_cons, List.length_nil, summaries]
  omega

def family (n : Nat) : CallMemory.Certificate timing program.env
    (CallMemoryIterations.actions (CallMemoryClosedFamily.body summaries) n) inputs :=
  CallMemoryClosedFamily.certificate timing program.env inputs summaries 7 n
    (by decide +kernel) (by decide +kernel) scopes positive separated room

theorem every_count_peak (n : Nat) : (family n).final.peak ≤ 7 :=
  CallMemoryClosedFamily.peak_bound timing program.env inputs summaries 7 n
    (by decide +kernel) (by decide +kernel) scopes positive separated room

theorem every_count_returns (n : Nat) :
    (family n).final.outside.live.map Lifetimes.Lease.key = inputs :=
  CallMemoryClosedFamily.returned_keys timing program.env inputs summaries 7 n
    (by decide +kernel) (by decide +kernel) scopes positive separated room

theorem actual_call_actions : source_services.block.actions =
    CallMemoryIterations.actions (CallMemoryClosedFamily.body summaries) 4 := by
  decide +kernel

theorem actual_final_memory : source_services.memory.final = (family 4).final := by
  decide +kernel

theorem observed_physical : TextResourceAudit.ScheduledMatches certificate 7 7328 := by
  decide +kernel

theorem actual_peak : (family 4).final.peak = 7 := by decide +kernel

theorem reserved_qubits :
    max certificate.execution.region.ledger.peak source_services.memory.final.peak ≤ 7 :=
  vm_certificate.qubits

theorem all_call_returns {finish : Nat}
    (event : SourceCompletion.Event timing program.gadgets program.witness [] 0
      program.body finish) : finish ≤ 8017 :=
  vm_certificate.source.call_returns event

theorem all_reserved_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load source_services.block.groups axis time ≤
      MachineContract.capacity supply axis :=
  vm_certificate.source.reserved_services axis time

theorem every_admitted_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 4 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    4 ≤ candidate.ledger.peak ∧
      1100 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

#verify_clean scopes
#verify_clean positive
#verify_clean separated
#verify_clean room
#verify_clean family
#verify_clean every_count_peak
#verify_clean every_count_returns
#verify_clean actual_call_actions
#verify_clean actual_final_memory
#verify_clean observed_physical
#verify_clean actual_peak
#verify_clean reserved_qubits
#verify_clean all_call_returns
#verify_clean all_reserved_services
#verify_clean every_admitted_schedule
end FormalRV.Examples.GuardedInstrument.MultiportPrivateCalls
