import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.AncillaPreparation.GE2021Block
open FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
set_option sys.resource.primitiveParts true
set_option sys.memoryAssembly.segmentEvents 1

sys_certify_scheduled_resources from "FormalRV/Examples/AncillaPreparation/ge2021_block.sysprog"
theorem observation : TextResourceAudit.ScheduledMatches certificate 729 36800 := by decide +kernel
#verify_clean observation
end FormalRV.Examples.AncillaPreparation.GE2021Block
