import FormalRV.Compile.Extraction.ExtractionCertificateCommand

namespace FormalRV.Examples.ExtractionSequence.Traffic
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_qec_extraction_sequence from "FormalRV/Examples/ExtractionSequence/traffic.qec"
  on "FormalRV/Examples/ExtractionSequence/traffic.machine"
  under "FormalRV/Examples/ExtractionSequence/traffic.sysspec"
  to "FormalRV/Examples/ExtractionSequence/traffic.sysprog"

theorem hand_observation : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 6 55160 := by decide +kernel

theorem round_counts : extractionRegions.map (fun part ↦ part.request.rounds.eval program.env) =
    [1, 2, 1] := by decide +kernel

#verify_clean hand_observation
#verify_clean round_counts
end FormalRV.Examples.ExtractionSequence.Traffic
