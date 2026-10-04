import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit
import FormalRV.QParamSpecSys.Machine.DecodeBatching

/-! The actual compiler helper output, including the compiler's retirement pass.
This is a finite resource/SSA certificate; it does not assert universal QEC correctness. -/
namespace FormalRV.Examples.IdleMaintenance.BoundedDecode
open QParamSpecSys FormalRV.System.SysProg

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from
  "FormalRV/Examples/IdleMaintenance/bounded_decode.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 5 44500 := by
  decide +kernel

theorem complete_round_batches :
    ops.filterMap (fun op ↦ match op.kind with
      | .decodeSyndrome rounds => some (rounds.eval program.env)
      | _ => none) = [2, 2, 1] := by decide +kernel

theorem explicit_retirement :
    (ops.filter (fun op ↦ match op.kind with
      | .releaseAncilla _ => true | _ => false)).length = 10 := by decide +kernel

theorem smaller_bandwidth_refused :
    MachineContract.check timing program.env
      { supply with classicalBitsPerUs := 1 } 5 ops = false := by
  decide +kernel

theorem all_syndromes_decoded_once :
    (ops.filter (fun op ↦ match op.kind with
      | .decodeSyndrome _ => true | _ => false)).flatMap
        (fun op ↦ Protocol.recordKeys program.env op.reads) =
      (List.range 10).map (fun i ↦ (.syndrome, i)) := by decide +kernel

#verify_clean hand_observation
#verify_clean complete_round_batches
#verify_clean explicit_retirement
#verify_clean smaller_bandwidth_refused
#verify_clean all_syndromes_decoded_once

end FormalRV.Examples.IdleMaintenance.BoundedDecode
