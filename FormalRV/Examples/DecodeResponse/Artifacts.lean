import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds
import FormalRV.QParamSpecSys.Decode.DecodeResponseBounds

/-! The actual source, accepted outputs, and deliberately unsafe comparison all receive
ordinary machine/resource/SSA admission. The extra response check distinguishes the latter.
-/
namespace FormalRV.Examples.DecodeResponse
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamSys.Parser
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

namespace Source
sys_certify_scheduled_resources from "FormalRV/Examples/DecodeResponse/queued_source.sysprog"
end Source

namespace Queued
sys_certify_scheduled_resources from "FormalRV/Examples/DecodeResponse/queued_checked.sysprog"
theorem observation : TextResourceAudit.ScheduledMatches certificate 2 5000 := by decide +kernel
#verify_clean observation
end Queued

namespace Parallel
sys_certify_scheduled_resources from "FormalRV/Examples/DecodeResponse/parallel_checked.sysprog"
theorem observation : TextResourceAudit.ScheduledMatches certificate 2 3000 := by decide +kernel
#verify_clean observation
end Parallel

namespace Unsafe
sys_certify_scheduled_resources from "FormalRV/Examples/DecodeResponse/queued_unsafe.sysprog"
theorem observation : TextResourceAudit.ScheduledMatches certificate 2 5000 := by decide +kernel
#verify_clean observation
end Unsafe

end FormalRV.Examples.DecodeResponse
