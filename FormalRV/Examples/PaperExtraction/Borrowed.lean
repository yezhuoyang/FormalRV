import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Two calls maintain one borrowed physical block. This system harness claims resources,
ownership and SSA; it makes no claim that its initial physical reset encodes a logical state.
The helper bodies are copied unchanged from the R2 extraction fixtures.
-/
namespace FormalRV.Examples.PaperExtraction.Borrowed
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/PaperExtraction/borrowed.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 10 41650 := by
  decide +kernel

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

#verify_clean hand_observation
#verify_clean all_services
end FormalRV.Examples.PaperExtraction.Borrowed
