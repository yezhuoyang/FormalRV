import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! A canonical full resource certificate for the 194-instruction residency control. -/
namespace FormalRV.Examples.ScalableLifetimeSelection.ResidentInput
open FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000
set_option Elab.async false
set_option sys.resource.primitiveParts true
set_option sys.resource.progressFile
  "compiler/_scratch/resource-review/LifetimeSelectionResidentInput-progress.log"
sys_certify_scheduled_resources from "FormalRV/Examples/ScalableLifetimeSelection/resident.sysprog"
theorem observation : TextResourceAudit.ScheduledMatches certificate 101 28560 := by decide +kernel
#verify_clean observation
end FormalRV.Examples.ScalableLifetimeSelection.ResidentInput
