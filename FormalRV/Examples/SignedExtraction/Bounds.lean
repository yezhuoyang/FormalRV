import FormalRV.Examples.SignedExtraction.five
import FormalRV.Examples.SignedExtraction.five_negative
import FormalRV.Examples.SignedExtraction.yy
import FormalRV.Examples.SignedExtraction.yy_negative
import FormalRV.QParamSpecSys.Certificate.ProgramResourceBounds

/-! Preparation-work lower bounds hold for every admitted retiming/permutation.
They are coarse lower bounds, not claims that the emitted schedules are globally optimal.
-/
namespace FormalRV.Examples.SignedExtraction.Bounds
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem five_lower {p : SysProg}
    (candidate : VerifiedResources.Certificate five.timing five.program.env
      five.supply [] 5 p)
    (same : ProgramResourceBounds.SameInstructions five.raw candidate.ops) :
    3200 ≤ TextResourceAudit.completionNs five.timing five.program.env candidate.ops := by
  have floor := ProgramResourceBounds.every_schedule_work_floor five.raw candidate same
    .ancilla _ ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have work : ProgramResourceBounds.work five.timing five.program.env [] .ancilla
      five.raw = 6400 := by decide +kernel
  rw [work] at floor
  change 6400 ≤ 2 * _ at floor
  omega

#verify_clean five_lower

theorem five_negative_lower {p : SysProg}
    (candidate : VerifiedResources.Certificate five_negative.timing five_negative.program.env
      five_negative.supply [] 5 p)
    (same : ProgramResourceBounds.SameInstructions five_negative.raw candidate.ops) :
    6400 ≤ TextResourceAudit.completionNs five_negative.timing five_negative.program.env
      candidate.ops := by
  have floor := ProgramResourceBounds.every_schedule_work_floor five_negative.raw candidate same
    .ancilla _ ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have work : ProgramResourceBounds.work five_negative.timing five_negative.program.env [] .ancilla
      five_negative.raw = 12800 := by decide +kernel
  rw [work] at floor
  change 12800 ≤ 2 * _ at floor
  omega

#verify_clean five_negative_lower

theorem yy_lower {p : SysProg}
    (candidate : VerifiedResources.Certificate yy.timing yy.program.env
      yy.supply [] 2 p)
    (same : ProgramResourceBounds.SameInstructions yy.raw candidate.ops) :
    800 ≤ TextResourceAudit.completionNs yy.timing yy.program.env candidate.ops := by
  have floor := ProgramResourceBounds.every_schedule_work_floor yy.raw candidate same
    .ancilla _ ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have work : ProgramResourceBounds.work yy.timing yy.program.env [] .ancilla
      yy.raw = 1600 := by decide +kernel
  rw [work] at floor
  change 1600 ≤ 2 * _ at floor
  omega

#verify_clean yy_lower

theorem yy_negative_lower {p : SysProg}
    (candidate : VerifiedResources.Certificate yy_negative.timing yy_negative.program.env
      yy_negative.supply [] 2 p)
    (same : ProgramResourceBounds.SameInstructions yy_negative.raw candidate.ops) :
    1650 ≤ TextResourceAudit.completionNs yy_negative.timing yy_negative.program.env
      candidate.ops := by
  have floor := ProgramResourceBounds.every_schedule_work_floor yy_negative.raw candidate same
    .ancilla _ ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have work : ProgramResourceBounds.work yy_negative.timing yy_negative.program.env [] .ancilla
      yy_negative.raw = 3300 := by decide +kernel
  rw [work] at floor
  change 3300 ≤ 2 * _ at floor
  omega

#verify_clean yy_negative_lower

end FormalRV.Examples.SignedExtraction.Bounds
