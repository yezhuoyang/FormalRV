import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! The scheduler analyzes the same nonzero record base that the renderer exposes. The full
VM certificate refuses read-before-write and preserves the producer/decoder source stream.
-/
namespace FormalRV.Examples.ScheduledExtraction.RecordFrame
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

sys_certify_scheduled_resources from "FormalRV/Examples/ScheduledExtraction/record_frame.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 1 3000 := by
  decide +kernel

theorem actual_record_frame :
    raw.map (fun op ↦ Protocol.recordKeys program.env op.writes) = [[(.c, 3)], []] ∧
    raw.map (fun op ↦ Protocol.recordKeys program.env op.reads) = [[], [(.c, 3)]] := by
  decide +kernel

theorem decoder_after_producer :
    raw.map (fun op ↦ op.startAt.toNs program.env) = [0, 1000] := by decide +kernel

#verify_clean hand_observation
#verify_clean actual_record_frame
#verify_clean decoder_after_producer
end FormalRV.Examples.ScheduledExtraction.RecordFrame
