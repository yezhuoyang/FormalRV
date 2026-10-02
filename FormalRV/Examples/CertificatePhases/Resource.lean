import FormalRV.Examples.CertificatePhases.Middle

namespace FormalRV.Examples.CertificatePhases
open FormalRV.System.SysProg QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option sys.resource.lifetimeSelection true
set_option sys.resource.phase 6
sys_certify_scheduled_resources from "FormalRV/Examples/SharedMaintenance/b2_r1.sysprog"

theorem observed : TextResourceAudit.ScheduledMatches certificate 9 20400 := by
  decide +kernel

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

#verify_clean observed
#verify_clean all_services
end FormalRV.Examples.CertificatePhases
