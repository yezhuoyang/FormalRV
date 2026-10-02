import FormalRV.Examples.DeclarationLoops.Bounds
import FormalRV.Examples.DeclarationLoops.Resources

/-! The compiler's inferred ceilings are checked once and hold for every parameter valuation.
The resource examples separately certify actual optimized text under two machine profiles. -/

namespace FormalRV.Examples.DeclarationLoops

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QEC.Parametric (IdxExpr)

theorem accepted (entry : IdxExpr × IdxExpr × IdxExpr × IdxExpr) (member : entry ∈ cases) :
    DeclarationCeiling.generate "i" "rv_declaration_bound0" entry.1 entry.2.1 entry.2.2.1 =
      some entry.2.2.2 := by
  have all : cases.all (fun e ↦
      DeclarationCeiling.generate "i" "rv_declaration_bound0" e.1 e.2.1 e.2.2.1 ==
        some e.2.2.2) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp all entry member)

theorem all_valuations (entry : IdxExpr × IdxExpr × IdxExpr × IdxExpr)
    (member : entry ∈ cases) (env : String → Nat) (arrays : IdxExpr.IdxArrEnv) (i : Nat)
    (lo : entry.1.eval env arrays ≤ i) (hi : i < entry.2.1.eval env arrays) :
    entry.2.2.1.eval (IndexScope.bind env "i" i) arrays ≤ entry.2.2.2.eval env arrays :=
  DeclarationCeiling.sound _ _ _ _ _ _ (accepted entry member) env arrays i lo hi

theorem last_trip_understates_decreasing_address :
    let e : IdxExpr := .add (.sub (.lit 10) (.var "i")) (.lit 1)
    ¬ e.eval (fun (_ : String) ↦ 0) ≤ e.eval (fun (_ : String) ↦ 3) := by decide +kernel

theorem last_trip_misses_interior_remainder_peak :
    let e : IdxExpr := .add (.mod (.var "i") (.lit 3)) (.lit 1)
    ¬ e.eval (fun (_ : String) ↦ 2) ≤ e.eval (fun (_ : String) ↦ 3) := by decide +kernel

theorem temporary_capture_refused :
    DeclarationCeiling.generate "i" "i" (.lit 0) (.lit 4) (.var "i") = none := by
  decide +kernel

theorem decreasing_fast_exact :
    TextResourceAudit.ScheduledMatches DecreasingFast.certificate 11 200 := by decide +kernel

theorem decreasing_slow_exact :
    TextResourceAudit.ScheduledMatches DecreasingSlow.certificate 11 1000 := by decide +kernel

theorem remainder_fast_exact :
    TextResourceAudit.ScheduledMatches RemainderFast.certificate 3 200 := by decide +kernel

theorem remainder_slow_exact :
    TextResourceAudit.ScheduledMatches RemainderSlow.certificate 3 1000 := by decide +kernel

/-- The compiler's fast schedule cannot be beaten by retiming the mandatory gate work. -/
theorem fast_time_floor {dataWidth : Nat} {program : SysProg}
    (candidate : VerifiedResources.Certificate RemainderFast.timing RemainderFast.program.env
      RemainderFast.supply RemainderFast.factories dataWidth program)
    (same : ProgramResourceBounds.SameInstructions RemainderFast.raw candidate.ops) :
    200 ≤ TextResourceAudit.completionNs RemainderFast.timing
      RemainderFast.program.env candidate.ops := by
  have work := ProgramResourceBounds.every_schedule_work_floor _ candidate same
    MachineContract.Axis.gates _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have value : ProgramResourceBounds.work RemainderFast.timing RemainderFast.program.env
      RemainderFast.factories .gates RemainderFast.raw = 400 := by decide +kernel
  rw [value] at work
  change 400 ≤ 2 * _ at work
  omega

/-- Changing both gate latency and gate capacity changes the schedule-independent lower bound. -/
theorem slow_time_floor {dataWidth : Nat} {program : SysProg}
    (candidate : VerifiedResources.Certificate RemainderSlow.timing RemainderSlow.program.env
      RemainderSlow.supply RemainderSlow.factories dataWidth program)
    (same : ProgramResourceBounds.SameInstructions RemainderSlow.raw candidate.ops) :
    1000 ≤ TextResourceAudit.completionNs RemainderSlow.timing
      RemainderSlow.program.env candidate.ops := by
  have work := ProgramResourceBounds.every_schedule_work_floor _ candidate same
    MachineContract.Axis.gates _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have value : ProgramResourceBounds.work RemainderSlow.timing RemainderSlow.program.env
      RemainderSlow.factories .gates RemainderSlow.raw = 1000 := by decide +kernel
  rw [value] at work
  change 1000 ≤ 1 * _ at work
  simpa using work

#verify_clean accepted
#verify_clean all_valuations
#verify_clean last_trip_understates_decreasing_address
#verify_clean last_trip_misses_interior_remainder_peak
#verify_clean temporary_capture_refused
#verify_clean decreasing_fast_exact
#verify_clean decreasing_slow_exact
#verify_clean remainder_fast_exact
#verify_clean remainder_slow_exact
#verify_clean fast_time_floor
#verify_clean slow_time_floor

end FormalRV.Examples.DeclarationLoops
