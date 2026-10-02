import FormalRV.Examples.PhysicalRanges.Resources

/-! Exact measurements and schedule-independent lower bounds for the production artifacts.
Lower bounds quantify over retimings of the mandatory instruction multiset, not over the
compiler's chosen timestamps. They do not cover transformations that remove or split requests. -/

namespace FormalRV.Examples.PhysicalRanges

open FormalRV.QParamSpecSys FormalRV.System.SysProg

theorem empty_exact : TextResourceAudit.ScheduledMatches Empty.certificate 0 0 := by
  decide +kernel

theorem single_exact : TextResourceAudit.ScheduledMatches Single.certificate 1 1000 := by
  decide +kernel

theorem fast_exact : TextResourceAudit.ScheduledMatches Fast.certificate 4 1000 := by
  decide +kernel

theorem slow_exact : TextResourceAudit.ScheduledMatches Slow.certificate 4 2000 := by
  decide +kernel

theorem split_factory_exact :
    TextResourceAudit.ScheduledMatches SplitFactory.certificate 6 6000 := by decide +kernel

theorem fast_time_floor (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions Fast.raw candidate) :
    1000 ≤ TextResourceAudit.completionNs Fast.timing Fast.program.env candidate := by
  have floor := TextResourceAudit.retiming_duration_floor
    (timing := Fast.timing) (env := Fast.program.env) same
  have value : TextResourceAudit.durationFloor Fast.timing Fast.program.env Fast.raw = 1000 := by
    decide +kernel
  rwa [value] at floor

theorem slow_time_floor (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions Slow.raw candidate) :
    2000 ≤ TextResourceAudit.completionNs Slow.timing Slow.program.env candidate := by
  have floor := TextResourceAudit.retiming_duration_floor
    (timing := Slow.timing) (env := Slow.program.env) same
  have value : TextResourceAudit.durationFloor Slow.timing Slow.program.env Slow.raw = 2000 := by
    decide +kernel
  rwa [value] at floor

/-- A whole batch must coexist, regardless of any reordering or retiming of its release. -/
theorem fast_space_floor {dataWidth : Nat} {program : SysProg}
    (candidate : VerifiedResources.Certificate Fast.timing Fast.program.env Fast.supply
      Fast.factories dataWidth program)
    (same : ProgramResourceBounds.SameInstructions Fast.raw candidate.ops) :
    4 ≤ candidate.ledger.peak := by
  have floor := TextResourceAudit.retiming_opening_floor candidate same
  have value : TextResourceAudit.openingFloor Fast.program.env Fast.raw = 4 := by decide +kernel
  rwa [value] at floor

theorem slow_space_floor {dataWidth : Nat} {program : SysProg}
    (candidate : VerifiedResources.Certificate Slow.timing Slow.program.env Slow.supply
      Slow.factories dataWidth program)
    (same : ProgramResourceBounds.SameInstructions Slow.raw candidate.ops) :
    4 ≤ candidate.ledger.peak := by
  have floor := TextResourceAudit.retiming_opening_floor candidate same
  have value : TextResourceAudit.openingFloor Slow.program.env Slow.raw = 4 := by decide +kernel
  rwa [value] at floor

/-- Four qubits in 1000 ns require four qubits/us; changing capacity invalidates admission. -/
theorem fast_bandwidth_refused :
    MachineContract.check Fast.timing Fast.program.env
      { Fast.supply with ancillaQubitsPerUs := 3 } 4 Fast.ops = false := by decide +kernel

/-- The same input size over twice the duration needs two qubits/us, and one is insufficient. -/
theorem slow_bandwidth_refused :
    MachineContract.check Slow.timing Slow.program.env
      { Slow.supply with ancillaQubitsPerUs := 1 } 4 Slow.ops = false := by decide +kernel

theorem missing_release_refused :
    (Lifetimes.run Fast.timing Fast.program.env (Fast.ops.take 1) (Lifetimes.initial [])).map
      VerifiedResources.closed = some false := by decide +kernel

#verify_clean empty_exact
#verify_clean single_exact
#verify_clean fast_exact
#verify_clean slow_exact
#verify_clean split_factory_exact
#verify_clean fast_time_floor
#verify_clean slow_time_floor
#verify_clean fast_space_floor
#verify_clean slow_space_floor
#verify_clean fast_bandwidth_refused
#verify_clean slow_bandwidth_refused
#verify_clean missing_release_refused

end FormalRV.Examples.PhysicalRanges
