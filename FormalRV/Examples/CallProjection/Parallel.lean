import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.SpecificationInput

namespace FormalRV.Examples.CallProjection.Parallel
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/CallProjection/parallel.sysprog"
sys_contract_fields machineInput "machine" from "FormalRV/Examples/CallProjection/parallel.machine"
sys_specification_input specificationInput from "FormalRV/Examples/CallProjection/parallel.sysspec"
  against "FormalRV/Examples/CallProjection/parallel.sysprog"

theorem machine_agrees : machineInput.Perm machineFields := by decide +kernel
theorem specification_agrees : specificationInput.Perm specFields := by decide +kernel
theorem hand_observation : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 8 500 := by decide +kernel

#verify_clean machine_agrees
#verify_clean specification_agrees
#verify_clean hand_observation
end FormalRV.Examples.CallProjection.Parallel
