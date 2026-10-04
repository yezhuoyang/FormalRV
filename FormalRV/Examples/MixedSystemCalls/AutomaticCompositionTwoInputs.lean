import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Save the original two-iteration text certificate separately from caller proof construction. -/
namespace FormalRV.Examples.MixedSystemCalls.AutomaticComposition.Two
open FormalRV.System.SysProg QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_certify_scheduled_resources from "FormalRV/Examples/MixedSystemCalls/mixed_two.sysprog"

end FormalRV.Examples.MixedSystemCalls.AutomaticComposition.Two
