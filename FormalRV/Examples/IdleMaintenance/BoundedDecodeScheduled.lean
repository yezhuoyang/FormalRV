import FormalRV.Examples.IdleMaintenance.BoundedDecode

namespace FormalRV.Examples.IdleMaintenance.BoundedDecodeScheduled
open QParamSpecSys FormalRV.System.SysProg

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from
  "FormalRV/Examples/IdleMaintenance/bounded_decode_scheduled.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 5 40500 := by
  decide +kernel

theorem overlapped_decoding : ops.filterMap (fun op ↦ match op.kind with
    | .decodeSyndrome _ => some (op.startAt.toNs program.env)
    | _ => none) = [15400, 30800, 38500] := by decide +kernel

theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

#verify_clean hand_observation
#verify_clean overlapped_decoding
#verify_clean every_service

end FormalRV.Examples.IdleMaintenance.BoundedDecodeScheduled
