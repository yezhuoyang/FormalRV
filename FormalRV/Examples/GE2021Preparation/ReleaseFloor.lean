import FormalRV.Examples.GE2021Preparation.Trace
import FormalRV.QParamSpecSys.LowerBounds.ReleaseQubitFloor

/-! The emitted collective return requires all 729 named qubits to be live together.
This lower bound survives all independently admitted retimings and reorderings. -/
namespace FormalRV.Examples.GE2021Preparation.ReleaseFloor
open FormalRV.System.SysProg FormalRV.QParamSpecSys LinkedInput TraceData Trace
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 64000000
set_option Elab.async false

def blockReturn : SysOp := ops[166863]'(by rw [count]; decide +kernel)

theorem return_member : blockReturn ∈ ops := List.getElem_mem _

theorem return_width : (Lifetimes.releasedKeys program.env blockReturn).length = 729 :=
  by decide +kernel

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 0 body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    729 ≤ candidate.ledger.peak := by
  have bound := ReleaseQubitFloor.every_schedule_floor candidate same blockReturn return_member
  rwa [return_width] at bound

#verify_clean return_member
#verify_clean return_width
#verify_clean every_schedule
end FormalRV.Examples.GE2021Preparation.ReleaseFloor
