import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! The same distance-three extraction circuit with local parallel scheduling.
The route-bundle regression must pass independent VM admission before certification.
The machine and authored reservations match the slower Causal witness exactly. -/
namespace FormalRV.Examples.ScalableResourceBounds.Parallel
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
sys_certify_bounded_resources from "FormalRV/Examples/ScalableResourceBounds/parallel.sysprog"

theorem observed_upper : TextResourceAudit.ScheduledMatches certificate 17 16725 := by
  decide +kernel

theorem declared_lower : lower_certificate.lower.qubits = 9 ∧
    lower_certificate.lower.runtimeNs = 10550 := by decide +kernel

theorem every_admitted_schedule (schedule : SourceScheduleBounds.Retiming program.env raw)
    {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 9 body)
    (same : candidate.ops = schedule.ops) :
    9 ≤ candidate.ledger.peak ∧
      10550 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule schedule candidate same

#verify_clean observed_upper
#verify_clean declared_lower
#verify_clean every_admitted_schedule
end FormalRV.Examples.ScalableResourceBounds.Parallel
