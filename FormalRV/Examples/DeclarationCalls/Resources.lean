import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.DeclarationCalls

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Parallel
sys_certify_scheduled_resources from "FormalRV/Examples/DeclarationCalls/parallel.sysprog"
end Parallel

namespace QubitsLimited
sys_certify_scheduled_resources from "FormalRV/Examples/DeclarationCalls/qubits_limited.sysprog"
end QubitsLimited

namespace BandwidthLimited
sys_certify_scheduled_resources from "FormalRV/Examples/DeclarationCalls/bandwidth_limited.sysprog"
end BandwidthLimited

namespace Slower
sys_certify_scheduled_resources from "FormalRV/Examples/DeclarationCalls/slower.sysprog"
end Slower

end FormalRV.Examples.DeclarationCalls
