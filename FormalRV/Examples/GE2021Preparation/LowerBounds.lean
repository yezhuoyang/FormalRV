import FormalRV.Examples.GE2021Preparation.Work
import FormalRV.Examples.GE2021Preparation.ReleaseFloor
import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! Authored lower bounds for every independently admitted retiming of the entire preparation.
All six capacity parameters remain explicit; the strongest service floor on the fixed machine
comes from routing. No premise identifies a candidate with the emitter's chosen timestamps. -/
namespace FormalRV.Examples.GE2021Preparation.LowerBounds
open FormalRV.System.SysProg FormalRV.QParamSpecSys LinkedInput TraceData Work
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem declared : DeclaredLowerBounds.readLower specFields = some ⟨729, 9743500⟩ :=
  by decide +kernel

theorem every_machine_schedule (machine : MachineContract.Supply) {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env machine [] 0 body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (axis : MachineContract.Axis) :
    serviceWork axis ≤ MachineContract.capacity machine axis *
      TextResourceAudit.completionNs timing program.env candidate.ops := by
  have floor := ProgramResourceBounds.every_schedule_work_floor ops candidate same axis
    (TextResourceAudit.completionNs timing program.env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rwa [exact_work] at floor

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 0 body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    729 ≤ candidate.ledger.peak ∧
      9743500 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have space := ReleaseFloor.every_schedule candidate same
  have time := every_machine_schedule supply candidate same .routing
  have capacity : MachineContract.capacity supply .routing = 12 := by decide +kernel
  rw [capacity] at time
  change 116922000 ≤ 12 * TextResourceAudit.completionNs timing program.env candidate.ops at time
  exact ⟨space, by omega⟩

#verify_clean declared
#verify_clean every_machine_schedule
#verify_clean every_schedule
end FormalRV.Examples.GE2021Preparation.LowerBounds
