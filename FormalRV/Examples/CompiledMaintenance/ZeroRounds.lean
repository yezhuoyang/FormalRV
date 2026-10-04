import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Materialize.ParameterScope

namespace FormalRV.Examples.CompiledMaintenance.ZeroRounds
open QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/CompiledMaintenance/rounds_0.sysprog"

theorem no_phantom_decode : ops = [] := by decide +kernel
theorem retains_data_only : TextResourceAudit.ScheduledMatches certificate 8 0 := by decide +kernel
theorem all_bodies_scoped : ParameterScope.checkFile ["rounds"] program.gadgets program.body
    (program.totals.getD {}) = true := by decide +kernel

#verify_clean no_phantom_decode
#verify_clean retains_data_only
#verify_clean all_bodies_scoped
end FormalRV.Examples.CompiledMaintenance.ZeroRounds
