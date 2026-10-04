import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.LowerBounds.ReleaseQubitFloor
import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! The actual compiler output respects a one-qubit program budget on the unchanged GE2021
machine. Three private preparation/use/return intervals must therefore be serialized. -/
namespace FormalRV.Examples.GE2021Preparation.Budget
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/GE2021Preparation/budget.sysprog"

theorem observation : TextResourceAudit.ScheduledMatches certificate 1 1320 := by decide +kernel

theorem authored_lower : DeclaredLowerBounds.readLower specFields = some ⟨1, 400⟩ :=
  by decide +kernel

def prepareOp : SysOp := ops[0]'(by decide +kernel)
def returnOp : SysOp := ops[2]'(by decide +kernel)

theorem lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 0 body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    1 ≤ candidate.ledger.peak ∧
      400 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have space := ReleaseQubitFloor.every_schedule_floor candidate same returnOp
    (by decide +kernel : returnOp ∈ ops)
  have width : (Lifetimes.releasedKeys program.env returnOp).length = 1 := by decide +kernel
  have duration := ProgramResourceBounds.every_schedule_operation_floor (timing := timing)
    (env := program.env) same (TextResourceAudit.completionNs timing program.env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _)) prepareOp
    (by decide +kernel : prepareOp ∈ ops)
  have hold : opHoldNsAt timing program.env prepareOp.kind = 400 := by decide +kernel
  exact ⟨width ▸ space, hold ▸ duration⟩

#verify_clean observation
#verify_clean authored_lower
#verify_clean lower
end FormalRV.Examples.GE2021Preparation.Budget
