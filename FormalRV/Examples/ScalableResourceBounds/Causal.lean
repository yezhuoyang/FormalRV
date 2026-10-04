import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! A complete concrete upper certificate and a schedule-independent causal lower
certificate read the same named specification in the same SysProg file.
The generous helper reservations are identical to Parallel's, for a fair comparison. -/
namespace FormalRV.Examples.ScalableResourceBounds.Causal
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
sys_certify_bounded_resources from "FormalRV/Examples/ScalableResourceBounds/causal.sysprog"

theorem observed_upper : TextResourceAudit.ScheduledMatches certificate 10 25700 := by
  decide +kernel

theorem declared_lower : lower_certificate.lower.qubits = 9 ∧
    lower_certificate.lower.runtimeNs = 10550 := by decide +kernel

#verify_clean observed_upper
#verify_clean declared_lower
end FormalRV.Examples.ScalableResourceBounds.Causal
