import FormalRV.Examples.GuardedInstrument.BranchResources

/-! Independent small path certificates and counterexamples to merging branch capabilities.
These are hand-authored resource regressions, not quantum proofs of conditional preparation. -/
namespace FormalRV.Examples.GuardedInstrument.BranchReturnSafety
open FormalRV.System.SysProg FormalRV.QParamSpecSys

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Allocated
sys_certify_scheduled_resources from
  "FormalRV/Examples/GuardedInstrument/guard_allocate_taken.sysprog"
end Allocated

namespace Unallocated
sys_certify_scheduled_resources from
  "FormalRV/Examples/GuardedInstrument/guard_allocate_skipped.sysprog"
end Unallocated

theorem allocation_hand_bounds :
    TextResourceAudit.ScheduledMatches Allocated.certificate 3 5600 ∧
    TextResourceAudit.ScheduledMatches Unallocated.certificate 2 4500 := by decide +kernel

theorem missing_branch_allocation_refused :
    Lifetimes.run Allocated.timing Allocated.program.env
      (Unallocated.ops ++ Allocated.ops.drop 5)
      (Lifetimes.initial (VerifiedResources.dataInputs 2)) = none := by decide +kernel

theorem retained_branch_allocation_refused :
    (VerifiedResources.certify Allocated.timing Allocated.program.env Allocated.supply [] 2
      (Materialize.asProgram (Allocated.ops.take 6))).isSome = false := by decide +kernel

theorem ancilla_bandwidth_refused :
    MachineContract.check Allocated.timing Allocated.program.env
      { Allocated.supply with ancillaQubitsPerUs := 0 } 3 Allocated.ops = false := by decide +kernel

def callerFrame : SysOp :=
  { GuardRead.selector with startAt := ⟨.lit 6500, .ns⟩, reads := [⟨.lit 1, .lit 1, .c⟩] }

theorem decoded_branch_can_continue :
    (Protocol.run GuardRead.Taken.timing GuardRead.Taken.program.env
      (GuardRead.Taken.ops ++ [callerFrame]) (Protocol.initial [])).isSome = true := by
  decide +kernel

theorem skipped_decode_cannot_continue :
    Protocol.run GuardRead.Skipped.timing GuardRead.Skipped.program.env
      (GuardRead.Skipped.ops ++ [callerFrame]) (Protocol.initial []) = none := by decide +kernel

def branchWrite : SysOp :=
  { GuardRead.Taken.ops.get ⟨1, by decide +kernel⟩ with
    startAt := ⟨.lit 4500, .ns⟩, writes := [⟨.lit 2, .lit 2, .c⟩] }

def callerWrite : SysOp := { branchWrite with startAt := ⟨.lit 5500, .ns⟩ }

theorem skipped_write_is_still_fresh :
    (Protocol.run GuardRead.Taken.timing GuardRead.Taken.program.env
      (GuardRead.Skipped.ops ++ [callerWrite]) (Protocol.initial [])).isSome = true := by
  decide +kernel

theorem taken_write_history_cannot_be_erased :
    Protocol.run GuardRead.Taken.timing GuardRead.Taken.program.env
      (GuardRead.Skipped.ops ++ [branchWrite, callerWrite]) (Protocol.initial []) = none := by
  decide +kernel

#verify_clean allocation_hand_bounds
#verify_clean missing_branch_allocation_refused
#verify_clean retained_branch_allocation_refused
#verify_clean ancilla_bandwidth_refused
#verify_clean decoded_branch_can_continue
#verify_clean skipped_decode_cannot_continue
#verify_clean skipped_write_is_still_fresh
#verify_clean taken_write_history_cannot_be_erased
end FormalRV.Examples.GuardedInstrument.BranchReturnSafety
