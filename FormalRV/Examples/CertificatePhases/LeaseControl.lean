import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Tests.LifetimeReuseTests

namespace FormalRV.Examples.CertificatePhases.LeaseControl
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

sys_certify_scheduled_resources from "FormalRV/Examples/CertificatePhases/lease_reordering.sysprog"

theorem observed : TextResourceAudit.ScheduledMatches certificate 3 11 := by decide +kernel

theorem operations_bound : raw = LifetimeReuseTests.ops := by rfl

theorem lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 2 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    2 ≤ candidate.ledger.peak ∧ 11 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  exact ProgramResourceBounds.every_schedule_operation_floor same
    (TextResourceAudit.completionNs timing program.env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
    (raw.get ⟨0, by decide +kernel⟩) (by decide +kernel)

theorem realized : ProgramResourceBounds.SameInstructions raw region.ops := by
  change (ops.map ProgramResourceBounds.withoutStart).Perm (raw.map ProgramResourceBounds.withoutStart)
  rw [selected]
  exact schedule.ops_perm.map ProgramResourceBounds.withoutStart

#verify_clean observed
#verify_clean operations_bound
#verify_clean lower
#verify_clean realized
end FormalRV.Examples.CertificatePhases.LeaseControl
