import FormalRV.Compile.Extraction.ExtractionCertificateCommand

namespace FormalRV.Examples.PaperExtraction.Signed.Automatic
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_qec_extraction from "FormalRV/Examples/PaperExtraction/Signed/two.qec"
  on "FormalRV/Examples/PaperExtraction/Signed/two.machine"
  under "FormalRV/Examples/PaperExtraction/Signed/two.sysspec"
  to "FormalRV/Examples/PaperExtraction/Signed/two.sysprog"

theorem hand_observation : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 10 41500 := by decide +kernel

#verify_clean hand_observation
end FormalRV.Examples.PaperExtraction.Signed.Automatic
