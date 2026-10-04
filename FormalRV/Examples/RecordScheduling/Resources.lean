import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.RecordScheduling

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Fast
sys_certify_scheduled_resources from "FormalRV/Examples/RecordScheduling/fast.sysprog"
end Fast

namespace Slow
sys_certify_scheduled_resources from "FormalRV/Examples/RecordScheduling/slow.sysprog"
end Slow

end FormalRV.Examples.RecordScheduling
