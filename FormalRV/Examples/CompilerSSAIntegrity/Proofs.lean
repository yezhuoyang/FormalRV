import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit
import FormalRV.QParamSpecSys.SSA.ProtocolSSA

namespace FormalRV.Examples.CompilerSSAIntegrity
open QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

sys_certify_resources from "FormalRV/Examples/CompilerSSAIntegrity/distinct.sysprog"

/-- Two 1000 ns measurements followed by a 1500 ns decoder on one persistent qubit. -/
theorem hand_observation : TextResourceAudit.Matches certificate 1 3500 := by
  decide +kernel

/-- The generic SSA theorem applies to the certificate built from the actual text file. -/
theorem complete_write_history :
    (ProtocolSSA.writes program.env region.ops).Nodup :=
  ProtocolSSA.certificate_ssa region

#verify_clean hand_observation
#verify_clean complete_write_history
end FormalRV.Examples.CompilerSSAIntegrity
