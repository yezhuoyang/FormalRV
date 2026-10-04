import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Save the original three-iteration text certificate separately from caller proof construction. -/
namespace FormalRV.Examples.MixedSystemCalls.AutomaticComposition.Three
open FormalRV.System.SysProg QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_certify_scheduled_resources from "FormalRV/Examples/MixedSystemCalls/mixed_three.sysprog"

end FormalRV.Examples.MixedSystemCalls.AutomaticComposition.Three
