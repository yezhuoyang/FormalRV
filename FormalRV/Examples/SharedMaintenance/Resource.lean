import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Complete finite controls for extraction/maintenance sharing. Each source keeps its loops
and named calls; these small controls check the automatic assembler, not a universal paper
certificate. Both lower bounds quantify independent admitted instruction schedules. -/
namespace FormalRV.Examples.SharedMaintenance
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option sys.resource.progressFile "compiler/_scratch/resource-review/shared-maintenance-proof-stage.txt"

namespace Narrow
sys_certify_scheduled_resources from "FormalRV/Examples/SharedMaintenance/b2_r3.sysprog"

theorem upper : TextResourceAudit.ScheduledMatches certificate 9 55200 := by decide +kernel

theorem written_lower :
    AuthoredResourceSpec.required specFields "peak_qubits_min" = some 8 ∧
    AuthoredResourceSpec.required specFields "runtime_ns_min" = some 12000 := by decide +kernel

theorem lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 8 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    8 ≤ candidate.ledger.peak ∧
      12000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_work_floor raw candidate same .routing _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env [] .routing raw = 60000 := by
    decide +kernel
  rw [amount] at bound
  change 60000 ≤ 5 * TextResourceAudit.completionNs timing program.env candidate.ops at bound
  omega

theorem realized : ProgramResourceBounds.SameInstructions raw region.ops := by
  change (ops.map ProgramResourceBounds.withoutStart).Perm
    (raw.map ProgramResourceBounds.withoutStart)
  rw [selected]
  exact schedule.ops_perm.map ProgramResourceBounds.withoutStart

#verify_clean upper
#verify_clean written_lower
#verify_clean lower
#verify_clean realized
end Narrow

namespace Wide
sys_certify_scheduled_resources from "FormalRV/Examples/SharedMaintenance/b64_r3.sysprog"

theorem upper : TextResourceAudit.ScheduledMatches certificate 9 50294 := by decide +kernel

theorem written_lower :
    AuthoredResourceSpec.required specFields "peak_qubits_min" = some 8 ∧
    AuthoredResourceSpec.required specFields "runtime_ns_min" = some 12000 := by decide +kernel

theorem lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 8 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    8 ≤ candidate.ledger.peak ∧
      12000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_work_floor raw candidate same .routing _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env [] .routing raw = 60000 := by
    decide +kernel
  rw [amount] at bound
  change 60000 ≤ 5 * TextResourceAudit.completionNs timing program.env candidate.ops at bound
  omega

theorem realized : ProgramResourceBounds.SameInstructions raw region.ops := by
  change (ops.map ProgramResourceBounds.withoutStart).Perm
    (raw.map ProgramResourceBounds.withoutStart)
  rw [selected]
  exact schedule.ops_perm.map ProgramResourceBounds.withoutStart

#verify_clean upper
#verify_clean written_lower
#verify_clean lower
#verify_clean realized
end Wide

end FormalRV.Examples.SharedMaintenance
