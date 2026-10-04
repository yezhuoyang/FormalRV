import FormalRV.Examples.MixedFrameOrdering.Certificate
import FormalRV.QParamSpecSys.LowerBounds.ProtocolCausalBounds

/-! A schedule-independent measurement/decoder lower bound. It uses the source record
dependency and machine durations, not any printed timestamp or the chosen H-loop period. -/
namespace FormalRV.Examples.MixedFrameOrdering.Bounds

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
set_option autoImplicit false

def timing (faster : Bool) := if faster then Fast.timing else Slow.timing
def measured (faster : Bool) : Fin (raw faster).length :=
  ⟨0, by cases faster <;> decide +kernel⟩
def decoded (faster : Bool) : Fin (raw faster).length :=
  ⟨1, by cases faster <;> decide +kernel⟩

/-- Every protocol-admitted retiming pays for both required services. This is a valid lower
bound, not a claim of optimality: the concrete upper bound also includes the final frame. -/
theorem every_schedule_lower (faster : Bool)
    (schedule : SourceScheduleBounds.Retiming env (raw faster)) (before after : Protocol.State)
    (legal : Protocol.run (timing faster) env schedule.ops before = some after) :
    (if faster then 1000 else 1800) ≤
      TextResourceAudit.completionNs (timing faster) env schedule.ops := by
  have bound := ProtocolCausalBounds.source_lower schedule legal
    (a := measured faster) (b := decoded faster) (basis := 1) (rounds := .lit 1)
    (key := (.c, 0)) (by cases faster <;> decide +kernel)
    (by cases faster <;> decide +kernel) (by cases faster <;> decide +kernel)
    (by cases faster <;> decide +kernel) (by cases faster <;> decide +kernel)
  have cost : opHoldNsAt (timing faster) env ((raw faster).get (measured faster)).kind +
      opHoldNsAt (timing faster) env ((raw faster).get (decoded faster)).kind =
        (if faster then 1000 else 1800) := by cases faster <;> decide +kernel
  rwa [cost] at bound

#verify_clean every_schedule_lower

end FormalRV.Examples.MixedFrameOrdering.Bounds
