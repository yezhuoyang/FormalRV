import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.CertificatePhases
open FormalRV.System.SysProg QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option sys.resource.lifetimeSelection true
set_option sys.resource.phase 1
sys_certify_scheduled_resources from "FormalRV/Examples/SharedMaintenance/b2_r1.sysprog"

end FormalRV.Examples.CertificatePhases
