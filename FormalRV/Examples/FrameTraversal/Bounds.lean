import FormalRV.Examples.FrameTraversal.Resources
import FormalRV.Compile.System.Physical.FrameTraversalBounds

namespace FormalRV.Examples.FrameTraversal
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg

theorem actual_raw_relation : Parallel.raw = PublicCalls.Parallel.raw.map transform.op := by
  have target := Parallel.materialized
  rw [parallel_text_matches] at target
  change Materialize.materialize 4096 PublicCalls.Parallel.program.witness
    (move PublicCalls.Parallel.program).gadgets (move PublicCalls.Parallel.program).body =
      some Parallel.raw at target
  rw [whole_materialization, PublicCalls.Parallel.materialized] at target
  exact (Option.some.inj target).symm

/-- Eight prepared qubits require 8000 bandwidth-nanoseconds, under any admitted supply. -/
theorem preparation_work_floor {supply : MachineContract.Supply} {dataWidth : Nat}
    {program : SysProg}
    (candidate : VerifiedResources.Certificate Parallel.timing Parallel.program.env
      supply Parallel.factories dataWidth program)
    (same : ProgramResourceBounds.SameInstructions Parallel.raw candidate.ops) :
    8000 ≤ supply.ancillaQubitsPerUs *
      TextResourceAudit.completionNs Parallel.timing Parallel.program.env candidate.ops := by
  rw [actual_raw_relation] at same
  have bound := Compile.FrameTraversal.every_schedule_work_floor
    quantumOffset classicalOffset PublicCalls.Parallel.raw candidate same .ancilla
    (TextResourceAudit.completionNs Parallel.timing Parallel.program.env candidate.ops)
    (by
      intro op member
      exact ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _)) _
        (List.mem_map.mpr ⟨op, member, rfl⟩))
  have mandatory : ProgramResourceBounds.work Parallel.timing Parallel.program.env
      Parallel.factories .ancilla PublicCalls.Parallel.raw = 8000 := by decide +kernel
  rw [mandatory] at bound
  exact bound

/-- This lower bound is independent of the 4000 ns emitted schedule and need not be tight. -/
theorem preparation_time_floor {dataWidth : Nat} {program : SysProg}
    (candidate : VerifiedResources.Certificate Parallel.timing Parallel.program.env
      Parallel.supply Parallel.factories dataWidth program)
    (same : ProgramResourceBounds.SameInstructions Parallel.raw candidate.ops) :
    2000 ≤ TextResourceAudit.completionNs Parallel.timing Parallel.program.env candidate.ops := by
  have bound := preparation_work_floor candidate same
  change 8000 ≤ 4 * _ at bound
  omega

#verify_clean actual_raw_relation
#verify_clean preparation_work_floor
#verify_clean preparation_time_floor

end FormalRV.Examples.FrameTraversal
