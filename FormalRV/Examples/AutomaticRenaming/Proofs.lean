import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit
import FormalRV.QParamSpecSys.SSA.ProtocolSSA
import FormalRV.Compile.Source.LoopRenaming

namespace FormalRV.Examples.AutomaticRenaming
open QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

sys_certify_resources from "FormalRV/Examples/AutomaticRenaming/nested.sysprog"

/-- Two 9400 ns iterations reuse three ancillas alongside four persistent data qubits. -/
theorem hand_observation : TextResourceAudit.Matches certificate 7 18800 := by
  decide +kernel

theorem complete_write_history : (ProtocolSSA.writes program.env region.ops).Nodup :=
  ProtocolSSA.certificate_ssa region

#verify_clean hand_observation
#verify_clean complete_write_history
end FormalRV.Examples.AutomaticRenaming
