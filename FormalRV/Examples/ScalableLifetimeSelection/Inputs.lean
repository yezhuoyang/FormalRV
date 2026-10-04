import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Small complete resource certificates from text, independently executed by ftq_vm.
The selection proofs reuse these exact parsed instructions and compare their canonical ledgers.
-/
namespace FormalRV.Examples.ScalableLifetimeSelection.Inputs
open FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
set_option Elab.async false

namespace Fast
sys_certify_scheduled_resources from
  "FormalRV/Examples/ScalableLifetimeSelection/partial_fast.sysprog"
theorem observation : TextResourceAudit.ScheduledMatches certificate 5 480 := by decide +kernel
#verify_clean observation
end Fast

namespace Slow
sys_certify_scheduled_resources from
  "FormalRV/Examples/ScalableLifetimeSelection/partial_slow.sysprog"
theorem observation : TextResourceAudit.ScheduledMatches certificate 5 1430 := by decide +kernel
#verify_clean observation
end Slow

namespace Borrowed
sys_certify_scheduled_resources from "FormalRV/Examples/ScalableLifetimeSelection/borrowed.sysprog"
theorem observation : TextResourceAudit.ScheduledMatches certificate 5 973 := by decide +kernel
#verify_clean observation
end Borrowed
end FormalRV.Examples.ScalableLifetimeSelection.Inputs
