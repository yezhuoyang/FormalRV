import FormalRV.Compile.Extraction.ExtractionCertificateCommand

namespace FormalRV.Examples.ExtractionSequence.Nested
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_qec_extraction_sequence from "FormalRV/Examples/ExtractionSequence/nested.qec"
  on "FormalRV/Examples/ExtractionSequence/nested.machine"
  under "FormalRV/Examples/ExtractionSequence/nested.sysspec"
  to "FormalRV/Examples/ExtractionSequence/nested.sysprog"

theorem hand_observation : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 6 90880 := by decide +kernel

theorem iteration_bands : extractionRegions.map
    (fun part ↦ part.request.site.edst.lo.eval program.env) = [0, 4, 8, 12] := by decide +kernel

#verify_clean hand_observation
#verify_clean iteration_bands
end FormalRV.Examples.ExtractionSequence.Nested
