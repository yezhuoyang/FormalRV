import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! The complete distance-27 paper gadget, in a standalone three-block caller. The finite
certificate checks its printed witness. Its source still contains the original nested loops;
this declaration does not establish an arbitrary-width resource family or idle maintenance.
-/
namespace FormalRV.Examples.GE2021Const.Resource
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option sys.resource.progressFile "compiler/_scratch/resource-review/ge2021-const-progress.txt"
set_option sys.memoryAssembly.progressFile
  "compiler/_scratch/resource-review/ge2021-const-memory.txt"
set_option sys.memoryAssembly.segmentEvents 1
set_option sys.resource.lifetimeSelection true
set_option sys.lifetimeSelection.progressFile
  "compiler/_scratch/resource-review/ge2021-const-lifetime.txt"

sys_certify_scheduled_resources from "FormalRV/Examples/GE2021Const/cPrepConst.sysprog"

theorem observed : TextResourceAudit.ScheduledMatches certificate 2187 120 := by decide +kernel

theorem written_lower :
    AuthoredResourceSpec.required specFields "peak_qubits_min" = some 2187 ∧
    AuthoredResourceSpec.required specFields "runtime_ns_min" = some 40 := by
  decide +kernel

theorem every_schedule {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 2187 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    2187 ≤ candidate.ledger.peak ∧
      40 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have floor := ProgramResourceBounds.every_schedule_operation_floor same
    (TextResourceAudit.completionNs timing program.env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
    (raw.get ⟨0, by decide +kernel⟩) (by decide +kernel)
  exact floor

/-- The lower-bound class contains the actual fully admitted schedule. -/
theorem realized : ProgramResourceBounds.SameInstructions raw region.ops := by
  change (ops.map ProgramResourceBounds.withoutStart).Perm
    (raw.map ProgramResourceBounds.withoutStart)
  rw [selected]
  exact schedule.ops_perm.map ProgramResourceBounds.withoutStart

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

#verify_clean observed
#verify_clean written_lower
#verify_clean every_schedule
#verify_clean realized
#verify_clean all_services
end FormalRV.Examples.GE2021Const.Resource
