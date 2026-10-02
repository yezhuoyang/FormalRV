import FormalRV.Examples.CertificatePhases.Input

namespace FormalRV.Examples.CertificatePhases
open FormalRV.System.SysProg QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option sys.resource.lifetimeSelection true
set_option sys.resource.phase 2
sys_certify_scheduled_resources from "FormalRV/Examples/SharedMaintenance/b2_r1.sysprog"

set_option sys.resource.phase 3
sys_certify_scheduled_resources from "FormalRV/Examples/SharedMaintenance/b2_r1.sysprog"

set_option sys.resource.phase 4
sys_certify_scheduled_resources from "FormalRV/Examples/SharedMaintenance/b2_r1.sysprog"

set_option sys.resource.phase 5
sys_certify_scheduled_resources from "FormalRV/Examples/SharedMaintenance/b2_r1.sysprog"

end FormalRV.Examples.CertificatePhases
