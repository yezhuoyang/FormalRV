import FormalRV.Compile.Extraction.ExtractionCertificateCommand

namespace FormalRV.Examples.ExtractionSequence.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_qec_extraction_sequence from "FormalRV/Examples/ExtractionSequence/three.qec"
  on "FormalRV/Examples/ExtractionSequence/three.machine"
  under "FormalRV/Examples/ExtractionSequence/three.sysspec"
  to "FormalRV/Examples/ExtractionSequence/three.sysprog"

theorem hand_observation : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 6 77880 := by decide +kernel

theorem round_counts : extractionRegions.map (fun part ↦ part.request.rounds.eval program.env) =
    [1, 2, 1] := by decide +kernel

#verify_clean hand_observation
#verify_clean round_counts
end FormalRV.Examples.ExtractionSequence.Three
