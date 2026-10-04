import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit

namespace FormalRV.Examples.IdleMaintenance
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

namespace one_round
sys_certify_scheduled_resources from "FormalRV/Examples/IdleMaintenance/one_round.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 5 11700 := by
  decide +kernel

theorem no_opaque_idle : ops.all (fun op ↦ match op.kind with
    | .idleExtract _ _ => false | _ => true) = true := by decide +kernel

theorem every_check_measured_and_decoded :
    (ops.filter (fun op ↦ match op.kind with | .measure _ => true | _ => false)).length =
      2 ∧
    (ops.filter (fun op ↦ match op.kind with | .decodeSyndrome _ => true | _ => false)).length =
      2 := by decide +kernel

#verify_clean hand_observation
#verify_clean no_opaque_idle
#verify_clean every_check_measured_and_decoded
end one_round

namespace three_rounds
sys_certify_scheduled_resources from "FormalRV/Examples/IdleMaintenance/three_rounds.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 5 35100 := by
  decide +kernel

theorem no_opaque_idle : ops.all (fun op ↦ match op.kind with
    | .idleExtract _ _ => false | _ => true) = true := by decide +kernel

theorem every_check_measured_and_decoded :
    (ops.filter (fun op ↦ match op.kind with | .measure _ => true | _ => false)).length =
      6 ∧
    (ops.filter (fun op ↦ match op.kind with | .decodeSyndrome _ => true | _ => false)).length =
      6 := by decide +kernel

#verify_clean hand_observation
#verify_clean no_opaque_idle
#verify_clean every_check_measured_and_decoded
end three_rounds

namespace parallel_nested
sys_certify_scheduled_resources from "FormalRV/Examples/IdleMaintenance/parallel_nested.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 10 23400 := by
  decide +kernel

theorem no_opaque_idle : ops.all (fun op ↦ match op.kind with
    | .idleExtract _ _ => false | _ => true) = true := by decide +kernel

theorem every_check_measured_and_decoded :
    (ops.filter (fun op ↦ match op.kind with | .measure _ => true | _ => false)).length =
      8 ∧
    (ops.filter (fun op ↦ match op.kind with | .decodeSyndrome _ => true | _ => false)).length =
      8 := by decide +kernel

#verify_clean hand_observation
#verify_clean no_opaque_idle
#verify_clean every_check_measured_and_decoded
end parallel_nested

namespace staggered_nested
sys_certify_scheduled_resources from "FormalRV/Examples/IdleMaintenance/staggered_nested.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 10 25400 := by
  decide +kernel

theorem no_opaque_idle : ops.all (fun op ↦ match op.kind with
    | .idleExtract _ _ => false | _ => true) = true := by decide +kernel

theorem every_check_measured_and_decoded :
    (ops.filter (fun op ↦ match op.kind with | .measure _ => true | _ => false)).length = 8 ∧
    (ops.filter (fun op ↦ match op.kind with | .decodeSyndrome _ => true | _ => false)).length =
      8 := by decide +kernel

#verify_clean hand_observation
#verify_clean no_opaque_idle
#verify_clean every_check_measured_and_decoded
end staggered_nested

end FormalRV.Examples.IdleMaintenance
