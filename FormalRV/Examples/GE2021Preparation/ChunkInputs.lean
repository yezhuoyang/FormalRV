import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Complete resource certificates for the same small text inputs audited by ftq_vm.
Each preparation lasts 400 ns and reserves ceil(1000/400) = 3 qubits/us. The final release
names all 65 live qubits. The overlapping input changes only the last start and its supply. -/
namespace FormalRV.Examples.GE2021Preparation.ChunkInputs
open FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
set_option Elab.async false

namespace Linear
sys_certify_scheduled_resources from "FormalRV/Examples/GE2021Preparation/chunk_linear.sysprog"
theorem observation : TextResourceAudit.ScheduledMatches certificate 65 26000 := by decide +kernel
#verify_clean observation
end Linear

namespace Overlap
sys_certify_scheduled_resources from "FormalRV/Examples/GE2021Preparation/chunk_overlap.sysprog"
theorem observation : TextResourceAudit.ScheduledMatches certificate 65 26000 := by decide +kernel
#verify_clean observation
end Overlap
end FormalRV.Examples.GE2021Preparation.ChunkInputs
