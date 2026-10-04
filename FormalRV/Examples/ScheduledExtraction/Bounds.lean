import FormalRV.Examples.ScheduledExtraction.lp2_parallel
import FormalRV.Examples.ScheduledExtraction.lp2_serial
import FormalRV.QParamSpecSys.LowerBounds.PersistentFootprint

/-! Lower bounds use compulsory primitive work and the candidate machine, never gadget spans
or the chosen schedule's timestamps. They are intentionally not claims of optimality.
-/
namespace FormalRV.Examples.ScheduledExtraction.Bounds
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem parallel_work :
    MachineContract.Axis.all.map (fun axis ↦ ProgramResourceBounds.work
      lp2_parallel.timing lp2_parallel.program.env [] axis lp2_parallel.raw) =
        [6800, 0, 4000, 16000, 40000, 8000] := by decide +kernel

/-- Five routed qubits per request: total route work imposes 4000 ns at ten qubits/us. -/
theorem every_parallel_machine_schedule {p : SysProg}
    (candidate : VerifiedResources.Certificate lp2_parallel.timing lp2_parallel.program.env
      lp2_parallel.supply [] 12 p)
    (same : ProgramResourceBounds.SameInstructions lp2_parallel.raw candidate.ops) :
    4000 ≤ TextResourceAudit.completionNs lp2_parallel.timing lp2_parallel.program.env
      candidate.ops := by
  have floor := ProgramResourceBounds.every_schedule_work_floor lp2_parallel.raw candidate same
    .routing _ ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have work : ProgramResourceBounds.work lp2_parallel.timing lp2_parallel.program.env []
      .routing lp2_parallel.raw = 40000 := by decide +kernel
  rw [work] at floor
  change 40000 ≤ 10 * _ at floor
  omega

/-- Restricting the machine to one gate slot strengthens its all-schedule work floor. -/
theorem every_serial_machine_schedule {p : SysProg}
    (candidate : VerifiedResources.Certificate lp2_serial.timing lp2_serial.program.env
      lp2_serial.supply [] 12 p)
    (same : ProgramResourceBounds.SameInstructions lp2_serial.raw candidate.ops) :
    6800 ≤ TextResourceAudit.completionNs lp2_serial.timing lp2_serial.program.env
      candidate.ops := by
  have floor := ProgramResourceBounds.every_schedule_work_floor lp2_serial.raw candidate same
    .gates _ ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have work : ProgramResourceBounds.work lp2_serial.timing lp2_serial.program.env []
      .gates lp2_serial.raw = 6800 := by decide +kernel
  rw [work] at floor
  change 6800 ≤ 1 * _ at floor
  simpa using floor

/-- Twelve persistent data qubits and at least one live extraction ancilla are unavoidable.
The parallel schedule's fourteen-qubit peak is an upper bound, not this universal floor. -/
theorem every_parallel_machine_qubits {p : SysProg}
    (candidate : VerifiedResources.Certificate lp2_parallel.timing lp2_parallel.program.env
      lp2_parallel.supply [] 12 p)
    (same : ProgramResourceBounds.SameInstructions lp2_parallel.raw candidate.ops) :
    13 ≤ candidate.ledger.peak := by
  have floor := PersistentFootprint.every_schedule_floor (VerifiedResources.dataInputs 12)
    candidate same (List.Subset.refl _) (by decide +kernel)
    (lp2_parallel.raw.get ⟨0, by decide +kernel⟩) (by decide +kernel) (by decide +kernel)
  change 13 ≤ candidate.ledger.peak at floor
  exact floor

#verify_clean parallel_work
#verify_clean every_parallel_machine_schedule
#verify_clean every_serial_machine_schedule
#verify_clean every_parallel_machine_qubits
end FormalRV.Examples.ScheduledExtraction.Bounds
