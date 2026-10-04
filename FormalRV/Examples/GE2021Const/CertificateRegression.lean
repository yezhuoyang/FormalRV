import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Recheck the existing repeated-call, concurrent-extraction and primitive admission paths
after introducing scoped specification evaluation and cached caller memory.
-/
namespace FormalRV.Examples.GE2021Const.CertificateRegression
open FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace Repeated
sys_certify_scheduled_resources from "FormalRV/Examples/CallMemory/pulse_family.sysprog"
end Repeated

namespace Concurrent
sys_certify_scheduled_resources from "FormalRV/Examples/ScheduledExtraction/lp2_parallel.sysprog"
end Concurrent

namespace Primitive
set_option sys.memoryAssembly.segmentEvents 1 in
set_option sys.resource.primitiveParts true in
sys_certify_scheduled_resources from "FormalRV/Examples/AncillaPreparation/ge2021_block.sysprog"
end Primitive

end FormalRV.Examples.GE2021Const.CertificateRegression
