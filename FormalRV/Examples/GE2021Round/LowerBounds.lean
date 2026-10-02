import FormalRV.Examples.GE2021Round.Trace

/-! Mandatory work of the actual fixed instruction multiset. The final Resource module
supplies an admitted schedule, establishing that this lower-bound class is inhabited. -/
namespace FormalRV.Examples.GE2021Round.Resource
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 729 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    729 ≤ candidate.ledger.peak ∧
      351000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_work_floor raw candidate same .routing _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env [] .routing raw = 4212000 := by
    decide +kernel
  rw [amount] at bound
  change 4212000 ≤ 12 * TextResourceAudit.completionNs timing program.env candidate.ops at bound
  omega

#verify_clean lower
end FormalRV.Examples.GE2021Round.Resource
