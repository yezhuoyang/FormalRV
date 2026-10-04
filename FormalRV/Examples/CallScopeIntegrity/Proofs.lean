import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit
import FormalRV.Compile.Source.CallScopeBoundary

namespace FormalRV.Examples.CallScopeIntegrity
open QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

sys_certify_resources from "FormalRV/Examples/CallScopeIntegrity/global_and_explicit.sysprog"

/-- Two sequential 100 ns gates on the two persistent data qubits. -/
theorem hand_observation : TextResourceAudit.Matches certificate 2 200 := by
  decide +kernel

/-- The global read stays at zero; the explicitly passed caller formal is one. -/
theorem exact_operands :
    (ops.map fun op ↦ op.qubits.map fun site ↦ site.idx.eval program.env) = [[0], [1]] := by
  decide +kernel

#verify_clean hand_observation
#verify_clean exact_operands
end FormalRV.Examples.CallScopeIntegrity
