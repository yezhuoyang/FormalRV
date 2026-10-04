import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.AncillaPreparation.Bandwidth20
open FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/AncillaPreparation/bandwidth20.sysprog"
theorem observation : TextResourceAudit.ScheduledMatches certificate 17 1880 := by decide +kernel
#verify_clean observation
end FormalRV.Examples.AncillaPreparation.Bandwidth20
