import FormalRV.Examples.GE2021Preparation.LowerBounds
import FormalRV.Examples.GE2021Preparation.Timing

/-! Compare the recorded completion with the universal routing-work floor. The comparison
does not certify feasibility of the recorded schedule: its lifetime and protocol certificates
remain separate obligations. Once admission is proved, it gives a 0.72 percent runtime gap. -/
namespace FormalRV.Examples.GE2021Preparation.SchedulingGap
open FormalRV.System.SysProg FormalRV.QParamSpecSys LinkedInput TraceData
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem completion_gap :
    TextResourceAudit.completionNs timing program.env ops = 9743500 + 70080 := Timing.completion

theorem relative_to_every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 0 body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    10000 * TextResourceAudit.completionNs timing program.env ops ≤
      10072 * TextResourceAudit.completionNs timing program.env candidate.ops := by
  have lower := (LowerBounds.every_schedule candidate same).2
  rw [Timing.completion]
  omega

#verify_clean completion_gap
#verify_clean relative_to_every_schedule
end FormalRV.Examples.GE2021Preparation.SchedulingGap
