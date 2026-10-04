import FormalRV.Examples.GE2021Preparation.ChunkInputs
import FormalRV.QParamSpecSys.LowerBounds.OperationListFold
import FormalRV.QParamSpecSys.LowerBounds.ReleaseQubitFloor
import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! Both authored bounds on the small text inputs, with explicit admitted witnesses.
The 3-qubit/us input attains its schedule-independent time floor. Doubling preparation
bandwidth halves the work floor without changing the fixed instruction latencies or workload. -/
namespace FormalRV.Examples.GE2021Preparation.ChunkBounds
open FormalRV.System.SysProg FormalRV.QParamSpecSys OperationListFold ChunkInputs
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem linear_work :
    ProgramResourceBounds.work Linear.timing Linear.program.env [] .ancilla Linear.ops = 78000 := by
  sys_fold_operations using workRule Linear.timing Linear.program.env [] .ancilla

theorem overlap_work :
    ProgramResourceBounds.work Overlap.timing Overlap.program.env [] .ancilla Overlap.ops =
      78000 := by
  sys_fold_operations using workRule Overlap.timing Overlap.program.env [] .ancilla

def linearReturn : SysOp := Linear.ops[65]'(by decide +kernel)
def overlapReturn : SysOp := Overlap.ops[65]'(by decide +kernel)

theorem linear_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate Linear.timing Linear.program.env Linear.supply []
      0 body) (same : ProgramResourceBounds.SameInstructions Linear.ops candidate.ops) :
    65 ≤ candidate.ledger.peak ∧
      26000 ≤ TextResourceAudit.completionNs Linear.timing Linear.program.env candidate.ops := by
  have space := ReleaseQubitFloor.every_schedule_floor candidate same linearReturn
    (List.getElem_mem _)
  have width : (Lifetimes.releasedKeys Linear.program.env linearReturn).length = 65 :=
    by decide +kernel
  have work := ProgramResourceBounds.every_schedule_work_floor Linear.ops candidate same .ancilla
    _ ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rw [linear_work] at work
  have capacity : MachineContract.capacity Linear.supply .ancilla = 3 := by decide +kernel
  rw [capacity] at work
  exact ⟨width ▸ space, by omega⟩

theorem overlap_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate Overlap.timing Overlap.program.env Overlap.supply []
      0 body) (same : ProgramResourceBounds.SameInstructions Overlap.ops candidate.ops) :
    65 ≤ candidate.ledger.peak ∧
      13000 ≤ TextResourceAudit.completionNs Overlap.timing Overlap.program.env candidate.ops := by
  have space := ReleaseQubitFloor.every_schedule_floor candidate same overlapReturn
    (List.getElem_mem _)
  have width : (Lifetimes.releasedKeys Overlap.program.env overlapReturn).length = 65 :=
    by decide +kernel
  have work := ProgramResourceBounds.every_schedule_work_floor Overlap.ops candidate same .ancilla
    _ ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rw [overlap_work] at work
  have capacity : MachineContract.capacity Overlap.supply .ancilla = 6 := by decide +kernel
  rw [capacity] at work
  exact ⟨width ▸ space, by omega⟩

theorem declared :
    DeclaredLowerBounds.readLower Linear.specFields = some ⟨65, 26000⟩ ∧
    DeclaredLowerBounds.readLower Overlap.specFields = some ⟨65, 13000⟩ := by decide +kernel

theorem linear_witness : ∃ body,
    ∃ candidate : VerifiedResources.Certificate Linear.timing Linear.program.env Linear.supply []
      0 body, ProgramResourceBounds.SameInstructions Linear.ops candidate.ops ∧
      candidate.ledger.peak = 65 ∧
      TextResourceAudit.completionNs Linear.timing Linear.program.env candidate.ops = 26000 := by
  refine ⟨_, Linear.certificate.execution.region, ?_, Linear.observation⟩
  unfold ProgramResourceBounds.SameInstructions
  rw [ScheduledResources.region_ops]
  exact (ScheduledResources.exact_occurrences Linear.certificate.execution).map _

theorem overlap_witness : ∃ body,
    ∃ candidate : VerifiedResources.Certificate Overlap.timing Overlap.program.env Overlap.supply []
      0 body, ProgramResourceBounds.SameInstructions Overlap.ops candidate.ops ∧
      candidate.ledger.peak = 65 ∧
      TextResourceAudit.completionNs Overlap.timing Overlap.program.env candidate.ops = 26000 := by
  refine ⟨_, Overlap.certificate.execution.region, ?_, Overlap.observation⟩
  unfold ProgramResourceBounds.SameInstructions
  rw [ScheduledResources.region_ops]
  exact (ScheduledResources.exact_occurrences Overlap.certificate.execution).map _

#verify_clean linear_work
#verify_clean overlap_work
#verify_clean linear_lower
#verify_clean overlap_lower
#verify_clean declared
#verify_clean linear_witness
#verify_clean overlap_witness
end FormalRV.Examples.GE2021Preparation.ChunkBounds
