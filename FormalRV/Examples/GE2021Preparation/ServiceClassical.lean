import FormalRV.Examples.GE2021Preparation.Trace
import FormalRV.Examples.GE2021Preparation.ServiceCandidates

/-! Independently exported capacity proof for the classical service of the complete preparation.
The candidate intervals and carried cursors are checked against every original instruction. -/
namespace FormalRV.Examples.GE2021Preparation.ServiceClassical
open FormalRV.System.SysProg FormalRV.QParamSpecSys LinkedInput TraceData ServiceSweepChunks
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 64000000
set_option Elab.async false
set_option sys.serviceChunks.progressFile
  "compiler/_scratch/resource-review/ge2021-service-classical-stage.txt"

theorem checked :
    ServiceSweep.run (MachineContract.capacity supply .classical)
      (claims timing program.env (MachineContract.weight timing program.env .classical) ops) 0 [] =
      true := by
  sys_check_service_operations candidates ServiceCandidates.classical
    with_profiles_from "FormalRV/Examples/GE2021Preparation/ServiceProfiles/classical.json"

#verify_clean checked
end FormalRV.Examples.GE2021Preparation.ServiceClassical
