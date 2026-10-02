import FormalRV.Examples.GadgetServices.QuantifiedNested

/-! Removing the arbitrary launch delay attains the instruction-work time floor. -/
namespace FormalRV.Examples.GadgetServices.QuantifiedNestedZero
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

sys_certify_scheduled_resources from
  "FormalRV/Examples/GadgetServices/quantified_nested_zero.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 5000 := by
  decide +kernel

theorem same_instructions :
    ProgramResourceBounds.SameInstructions QuantifiedNested.raw raw := by
  unfold ProgramResourceBounds.SameInstructions
  decide +kernel

theorem every_schedule_lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 1 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    5000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have floor := ProgramResourceBounds.every_schedule_work_floor raw candidate same .ancilla _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have work : ProgramResourceBounds.work timing program.env [] .ancilla raw = 5000 := by
    decide +kernel
  rw [work] at floor
  change 5000 ≤ 1 * _ at floor
  simpa using floor

theorem every_schedule_qubits {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 1 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    2 ≤ candidate.ledger.peak := by
  have floor := PersistentFootprint.every_schedule_floor (VerifiedResources.dataInputs 1)
    candidate same (List.Subset.refl _) (by decide +kernel)
    (raw.get ⟨0, by decide +kernel⟩) (by decide +kernel) (by decide +kernel)
  exact floor

#verify_clean hand_observation
#verify_clean same_instructions
#verify_clean every_schedule_lower
#verify_clean every_schedule_qubits
end FormalRV.Examples.GadgetServices.QuantifiedNestedZero
