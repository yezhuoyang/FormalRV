import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.Compile.System.Protocol.SystemSites

/-! Certificates read the actual outputs of compiler/test/physical_ranges.ml. Each nonempty
program opens a whole batch and explicitly returns it when preparation finishes. -/

namespace FormalRV.Examples.PhysicalRanges

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Empty
sys_certify_scheduled_resources from "FormalRV/Examples/PhysicalRanges/empty.sysprog"
end Empty

namespace Single
sys_certify_scheduled_resources from "FormalRV/Examples/PhysicalRanges/single.sysprog"
end Single

namespace Fast
sys_certify_scheduled_resources from "FormalRV/Examples/PhysicalRanges/fast.sysprog"
end Fast

namespace Slow
sys_certify_scheduled_resources from "FormalRV/Examples/PhysicalRanges/slow.sysprog"
end Slow

namespace SplitFactory
sys_certify_scheduled_resources from "FormalRV/Examples/PhysicalRanges/split_factory.sysprog"
end SplitFactory

end FormalRV.Examples.PhysicalRanges
