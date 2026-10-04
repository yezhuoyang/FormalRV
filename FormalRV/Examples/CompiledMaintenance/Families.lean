import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Materialize.ParameterScope

namespace FormalRV.Examples.CompiledMaintenance.Families
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

namespace family_0
sys_certify_scheduled_resources from "FormalRV/Examples/CompiledMaintenance/family_0.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 0 0 := by
  decide +kernel

theorem every_allocation_released : ledger.live = [] := by decide +kernel

theorem lexical_scope : ParameterScope.checkFile ["blocks"] program.gadgets program.body
    (program.totals.getD {}) = true := by decide +kernel

#verify_clean hand_observation
#verify_clean every_allocation_released
#verify_clean lexical_scope
end family_0

namespace family_1
sys_certify_scheduled_resources from "FormalRV/Examples/CompiledMaintenance/family_1.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 6 10700 := by
  decide +kernel

theorem every_allocation_released : ledger.live = [] := by decide +kernel

theorem lexical_scope : ParameterScope.checkFile ["blocks"] program.gadgets program.body
    (program.totals.getD {}) = true := by decide +kernel

#verify_clean hand_observation
#verify_clean every_allocation_released
#verify_clean lexical_scope
end family_1

namespace family_2
sys_certify_scheduled_resources from "FormalRV/Examples/CompiledMaintenance/family_2.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 10 20400 := by
  decide +kernel

theorem every_allocation_released : ledger.live = [] := by decide +kernel

theorem lexical_scope : ParameterScope.checkFile ["blocks"] program.gadgets program.body
    (program.totals.getD {}) = true := by decide +kernel

#verify_clean hand_observation
#verify_clean every_allocation_released
#verify_clean lexical_scope
end family_2

end FormalRV.Examples.CompiledMaintenance.Families
