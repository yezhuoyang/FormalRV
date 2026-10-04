import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! Independent work/capacity lower-bound synthesis on a fully admitted small program,
using the same upper reservation envelope as Causal and Parallel. -/
namespace FormalRV.Examples.ScalableResourceBounds.Service
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
sys_certify_service_bounded_resources from "FormalRV/Examples/ScalableResourceBounds/service.sysprog"

theorem observed_upper : TextResourceAudit.ScheduledMatches certificate 17 16725 := by
  decide +kernel

theorem declared_lower : lower_certificate.lower.qubits = 9 ∧
    lower_certificate.lower.runtimeNs = 2000 := by decide +kernel

#verify_clean observed_upper
#verify_clean declared_lower
end FormalRV.Examples.ScalableResourceBounds.Service
