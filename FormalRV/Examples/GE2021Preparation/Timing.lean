import FormalRV.Examples.GE2021Preparation.Trace
import FormalRV.Examples.GE2021Preparation.WorkCandidates
import FormalRV.QParamSpecSys.LowerBounds.OperationListFold

/-! Exact completion and legal primitive service durations of the emitted preparation.
This is a schedule observation, not admission: simultaneous services, lifetimes and protocol
still need certificates before this completion can witness a feasible program upper bound. -/
namespace FormalRV.Examples.GE2021Preparation.Timing
open FormalRV.System.SysProg FormalRV.QParamSpecSys LinkedInput TraceData OperationListFold
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 64000000
set_option Elab.async false
set_option sys.operationChecks.progressFile
  "compiler/_scratch/resource-review/ge2021-duration-stage.txt"
set_option sys.operationFold.progressFile "compiler/_scratch/resource-review/ge2021-time-stage.txt"

theorem timed : ops.all (MachineContract.timed timing program.env) = true :=
  by sys_check_operations

theorem completion : TextResourceAudit.completionNs timing program.env ops = 9813580 := by
  sys_fold_operations using completionRule timing program.env candidates WorkCandidates.completion

theorem within_authored_time : ∀ window ∈ MachineContract.traceWindows timing program.env ops,
    window.2.1 ≤ budget.runtimeNs := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mp
  rw [completion, program_budget.2]

#verify_clean timed
#verify_clean completion
#verify_clean within_authored_time
end FormalRV.Examples.GE2021Preparation.Timing
