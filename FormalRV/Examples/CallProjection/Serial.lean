import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.SpecificationInput

namespace FormalRV.Examples.CallProjection.Serial
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/CallProjection/serial.sysprog"
sys_contract_fields machineInput "machine" from "FormalRV/Examples/CallProjection/serial.machine"
sys_specification_input specificationInput from "FormalRV/Examples/CallProjection/serial.sysspec"
  against "FormalRV/Examples/CallProjection/serial.sysprog"

theorem machine_agrees : machineInput.Perm machineFields := by decide +kernel
theorem specification_agrees : specificationInput.Perm specFields := by decide +kernel
theorem hand_observation : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 7 1000 := by decide +kernel

#verify_clean machine_agrees
#verify_clean specification_agrees
#verify_clean hand_observation
end FormalRV.Examples.CallProjection.Serial
