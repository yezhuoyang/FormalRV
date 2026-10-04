import FormalRV.Compile.Extraction.ExtractionCertificateCommand

namespace FormalRV.Examples.ExtractionSequence.NestedWide
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_qec_extraction_sequence from "FormalRV/Examples/ExtractionSequence/nested-wide.qec"
  on "FormalRV/Examples/ExtractionSequence/nested-wide.machine"
  under "FormalRV/Examples/ExtractionSequence/nested-wide.sysspec"
  to "FormalRV/Examples/ExtractionSequence/nested-wide.sysprog"

theorem hand_observation : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 6 71520 := by decide +kernel

#verify_clean hand_observation
end FormalRV.Examples.ExtractionSequence.NestedWide
