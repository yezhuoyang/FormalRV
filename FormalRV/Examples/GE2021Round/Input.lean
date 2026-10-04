import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Saved phase of the canonical certificate for the fixed distance-27 extraction leaf.
The source call remains intact. This local unit is not the complete paper program. -/
namespace FormalRV.Examples.GE2021Round.Resource
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option sys.resource.lifetimeSelection true
set_option sys.resource.phase 1
set_option sys.resource.progressFile "compiler/_scratch/resource-review/ge2021-round-input-stage.txt"

sys_certify_scheduled_resources from "FormalRV/Examples/GE2021Round/round.sysprog"

theorem machine_bound :
    AuthoredResourceSpec.machineBinds machineFields program timing supply = true := by
  decide +kernel

theorem written_bounds : budget.qubits = 1457 ∧ budget.runtimeNs = 400000 ∧
    AuthoredResourceSpec.required specFields "peak_qubits_min" = some 729 ∧
    AuthoredResourceSpec.required specFields "runtime_ns_min" = some 351000 := by
  decide +kernel

#verify_clean machine_bound
#verify_clean written_bounds

end FormalRV.Examples.GE2021Round.Resource
