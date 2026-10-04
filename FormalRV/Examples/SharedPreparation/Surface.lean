import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.LowerBounds.ReleaseQubitFloor

/-! A complete small surface-code preparation control for the production compiler change.
The source retains its allocation and extraction loops. This finite regression checks the
assembler; the distance-27 paper preparation must instead reuse the saved large leaf proof. -/
namespace FormalRV.Examples.SharedPreparation.Surface
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option sys.resource.progressFile "compiler/_scratch/resource-review/shared-preparation-surface.txt"

sys_certify_scheduled_resources from "FormalRV/Examples/SharedPreparation/Surface_baseline.sysprog"

theorem upper : TextResourceAudit.ScheduledMatches certificate 17 57900 := by decide +kernel

def blockReturn : SysOp := raw.get ⟨raw.length - 1, by decide +kernel⟩

theorem return_width : (Lifetimes.releasedKeys program.env blockReturn).length = 9 := by
  decide +kernel

theorem all_machine_service_floors (machine : MachineContract.Supply) {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env machine [] 0 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops)
    (axis : MachineContract.Axis) :
    ProgramResourceBounds.work timing program.env [] axis raw ≤
      MachineContract.capacity machine axis *
        TextResourceAudit.completionNs timing program.env candidate.ops :=
  ProgramResourceBounds.every_schedule_work_floor raw candidate same axis _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))

theorem written_lower :
    AuthoredResourceSpec.required specFields "peak_qubits_min" = some 9 ∧
    AuthoredResourceSpec.required specFields "runtime_ns_min" = some 21000 := by decide +kernel

theorem lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 0 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    9 ≤ candidate.ledger.peak ∧
      23200 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have qubits := ReleaseQubitFloor.every_schedule_floor candidate same blockReturn
    (List.get_mem _ _)
  rw [return_width] at qubits
  refine ⟨qubits, ?_⟩
  have floor := all_machine_service_floors supply candidate same .routing
  have work : ProgramResourceBounds.work timing program.env [] .routing raw = 116000 := by
    decide +kernel
  rw [work] at floor
  change 116000 ≤ 5 * TextResourceAudit.completionNs timing program.env candidate.ops at floor
  omega

/-- The written claim (`written_lower`) holds for every admitted schedule of this listing. It is
weaker than `lower`: the claim counts n routed encoder sites, which any encoder needs, while this
listing's encoder routes 2 sites per CNOT. -/
theorem written_holds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 0 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    9 ≤ candidate.ledger.peak ∧
      21000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have h := lower candidate same
  exact ⟨h.1, by omega⟩

theorem realized : ProgramResourceBounds.SameInstructions raw region.ops := by
  change (ops.map ProgramResourceBounds.withoutStart).Perm
    (raw.map ProgramResourceBounds.withoutStart)
  rw [selected]
  exact schedule.ops_perm.map ProgramResourceBounds.withoutStart

#verify_clean upper
#verify_clean return_width
#verify_clean all_machine_service_floors
#verify_clean written_lower
#verify_clean lower
#verify_clean written_holds
#verify_clean realized
end FormalRV.Examples.SharedPreparation.Surface
