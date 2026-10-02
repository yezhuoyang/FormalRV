import FormalRV.QParamSpecSys.HeaderTiming
import FormalRV.Examples.CompilerExport.SystemResourceCertificate
import FormalRV.Examples.CompilerExport.StructuredSystemCertificate
import FormalRV.Examples.CompilerExport.SurgeryResourceCertificate
import FormalRV.Examples.CompilerExport.SurgeryConsumerResourceCertificate

/-!
Recover every timing field from four actual parsed system headers. The existing certificates
already require exact header agreement, so the generic inverse theorem establishes these facts
without copying timing values into another reader or changing any resource model. The consumer
also exercises admission through the new wrapper without a caller-supplied timing table.
-/

namespace FormalRV.Examples.CompilerExport.HeaderTimingCertificate

open FormalRV.QParamSpecSys

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

theorem actual_factory_timing :
    HeaderTiming.read SystemResourceCertificate.emitted.header =
      some SystemResourceCertificate.timing :=
  HeaderTiming.read_complete SystemResourceCertificate.fileCertificate.timingDeclared

theorem actual_structured_timing :
    HeaderTiming.read StructuredSystemCertificate.emitted.header =
      some StructuredSystemCertificate.timing :=
  HeaderTiming.read_complete StructuredSystemCertificate.certificate.timingDeclared

theorem actual_surgery_timing :
    HeaderTiming.read SurgeryResourceCertificate.emitted.header =
      some SurgeryResourceCertificate.timing :=
  HeaderTiming.read_complete SurgeryResourceCertificate.certificate.timingDeclared

theorem actual_consumer_timing :
    HeaderTiming.read SurgeryConsumerResourceCertificate.emitted.header =
      some SurgeryConsumerResourceCertificate.timing :=
  HeaderTiming.read_complete SurgeryConsumerResourceCertificate.certificate.timingDeclared

def consumerResult := HeaderTiming.certifyFile 512 SurgeryConsumerResourceCertificate.supply []
  SurgeryConsumerResourceCertificate.emitted

/-- Actual admission reads its timing while retaining explicit capacity and factory assumptions. -/
theorem actual_consumer_admitted : consumerResult.isSome = true := by decide +kernel

def consumerCertificate := consumerResult.get (by simpa using actual_consumer_admitted)

theorem actual_consumer_peak : consumerCertificate.2.region.ledger.peak = 15 := by decide +kernel

#verify_clean actual_factory_timing
#verify_clean actual_structured_timing
#verify_clean actual_surgery_timing
#verify_clean actual_consumer_timing
#verify_clean actual_consumer_admitted
#verify_clean actual_consumer_peak

end FormalRV.Examples.CompilerExport.HeaderTimingCertificate
