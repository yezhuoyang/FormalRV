import FormalRV.Examples.AllocationExtents.Resources
import FormalRV.QParamSpecSys.Certificate.ProgramResourceBounds

namespace FormalRV.Examples.AllocationExtents
open FormalRV.QParamSpecSys FormalRV.System.SysProg

/-- Two prepared qubits require bandwidth times completion in ns to reach 2000, with bandwidth
in qubits/us. The candidate may reorder and retime operations under its own machine contract. -/
theorem preparation_work_floor {supply : MachineContract.Supply} {dataWidth : Nat}
    {program : SysProg}
    (candidate : VerifiedResources.Certificate Parallel.timing Parallel.program.env
      supply Parallel.factories dataWidth program)
    (same : ProgramResourceBounds.SameInstructions Parallel.ops candidate.ops) :
    2000 ≤ supply.ancillaQubitsPerUs *
      TextResourceAudit.completionNs Parallel.timing Parallel.program.env candidate.ops := by
  have bound := ProgramResourceBounds.every_schedule_work_floor Parallel.ops candidate same
    .ancilla (TextResourceAudit.completionNs Parallel.timing Parallel.program.env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have mandatory : ProgramResourceBounds.work Parallel.timing Parallel.program.env
      Parallel.factories .ancilla Parallel.ops = 2000 := by decide +kernel
  rw [mandatory] at bound
  exact bound

/-- The constrained machine's emitted 2000 ns schedule attains this schedule-independent floor. -/
theorem limited_schedule_optimal {dataWidth : Nat} {program : SysProg}
    (candidate : VerifiedResources.Certificate Parallel.timing Parallel.program.env
      PrepareLimited.supply Parallel.factories dataWidth program)
    (same : ProgramResourceBounds.SameInstructions Parallel.ops candidate.ops) :
    TextResourceAudit.completionNs PrepareLimited.timing PrepareLimited.program.env
        PrepareLimited.ops ≤
      TextResourceAudit.completionNs Parallel.timing Parallel.program.env candidate.ops := by
  have floor := preparation_work_floor candidate same
  change 2000 ≤ 1 * _ at floor
  have finish : TextResourceAudit.completionNs PrepareLimited.timing PrepareLimited.program.env
      PrepareLimited.ops = 2000 := by decide +kernel
  rw [finish]
  simpa using floor

/-- The optimality comparison really concerns the same emitted instruction multiset. -/
theorem same_mandatory_instructions :
    ProgramResourceBounds.SameInstructions Parallel.ops PrepareLimited.ops := by
  unfold ProgramResourceBounds.SameInstructions
  decide +kernel

#verify_clean preparation_work_floor
#verify_clean limited_schedule_optimal
#verify_clean same_mandatory_instructions

end FormalRV.Examples.AllocationExtents
