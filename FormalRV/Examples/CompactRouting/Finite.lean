import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! Finite checks read both actual compiler outputs at their printed witness n=3.
The symbolic proofs are separate; these checks supply an independent small-program audit.
-/
namespace FormalRV.Examples.CompactRouting
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace fast
sys_certify_service_bounded_resources from "FormalRV/Examples/CompactRouting/fast.sysprog"
theorem observed : TextResourceAudit.ScheduledMatches certificate 4 3600 := by decide +kernel
#verify_clean observed
end fast

namespace slow
sys_certify_service_bounded_resources from "FormalRV/Examples/CompactRouting/slow.sysprog"
theorem observed : TextResourceAudit.ScheduledMatches certificate 4 6000 := by decide +kernel
#verify_clean observed
end slow

end FormalRV.Examples.CompactRouting
