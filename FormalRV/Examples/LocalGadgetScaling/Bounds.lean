import FormalRV.Examples.LocalGadgetScaling.Proofs

/-! A concrete parallel upper bound and a universal retiming lower bound for the small fixture.
The lower bound uses the canonical gate service work and the machine's two gate slots.
-/
namespace FormalRV.Examples.LocalGadgetScaling
open FormalRV.System.SysProg QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem gate_work : ProgramResourceBounds.work timing program.env factories .gates ops = 3200 :=
  by decide +kernel

theorem every_schedule_lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 2 p)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    1600 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have floor := ProgramResourceBounds.every_schedule_work_floor ops candidate same .gates
    _ ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rw [gate_work] at floor
  have capacity : MachineContract.capacity supply .gates = 2 := by decide +kernel
  rw [capacity] at floor
  omega

theorem concrete_upper : TextResourceAudit.completionNs timing program.env ops = 1600 :=
  by decide +kernel

theorem every_schedule_qubits {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 2 p) :
    2 ≤ candidate.ledger.peak := ProgramResourceBounds.data_qubit_floor candidate

#verify_clean gate_work
#verify_clean every_schedule_lower
#verify_clean concrete_upper
#verify_clean every_schedule_qubits
end FormalRV.Examples.LocalGadgetScaling
