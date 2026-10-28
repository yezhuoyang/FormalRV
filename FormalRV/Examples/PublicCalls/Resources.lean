import FormalRV.Compile.Lowering.Calls.PublicCall
import FormalRV.Compile.System.Physical.PublicFrame
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-!
# Scheduled resources of the public-call examples

This module certifies the scheduled resources of the compiled `parallel`, `decoder_limited` and `slow_decoder`
system programs in `FormalRV/Examples/PublicCalls/` and proves that each certificate matches its hand-observed peak
and duration (`parallel_exact`, `decoder_limited_exact`, `slow_decoder_exact`), and that the wrapper reserves a peak
of four (`wrapper_reserved_peak`). `FormalRV.Examples.FrameTraversal.Inputs` reuses these programs.
-/

namespace FormalRV.Examples.PublicCalls
open FormalRV.QParamSpecSys

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace Parallel
sys_certify_scheduled_resources from "FormalRV/Examples/PublicCalls/parallel.sysprog"
end Parallel

namespace DecoderLimited
sys_certify_scheduled_resources from "FormalRV/Examples/PublicCalls/decoder_limited.sysprog"
end DecoderLimited

namespace SlowDecoder
sys_certify_scheduled_resources from "FormalRV/Examples/PublicCalls/slow_decoder.sysprog"
end SlowDecoder

theorem parallel_exact : TextResourceAudit.ScheduledMatches Parallel.certificate 4 4000 := by
  decide +kernel

theorem decoder_limited_exact :
    TextResourceAudit.ScheduledMatches DecoderLimited.certificate 2 8000 := by decide +kernel

theorem slow_decoder_exact :
    TextResourceAudit.ScheduledMatches SlowDecoder.certificate 4 5000 := by decide +kernel

theorem wrapper_reserved_peak : Parallel.source_services.memory.final.peak = 4 := by
  decide +kernel

#verify_clean parallel_exact
#verify_clean decoder_limited_exact
#verify_clean slow_decoder_exact
#verify_clean wrapper_reserved_peak

end FormalRV.Examples.PublicCalls
