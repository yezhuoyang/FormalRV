import FormalRV.Examples.FrameTraversal.Controls

namespace FormalRV.Examples.FrameTraversal
open FormalRV.QParamSpecSys

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace Parallel
sys_certify_scheduled_resources from "FormalRV/Examples/FrameTraversal/parallel.sysprog"
end Parallel

namespace DecoderLimited
sys_certify_scheduled_resources from "FormalRV/Examples/FrameTraversal/decoder_limited.sysprog"
end DecoderLimited

namespace SlowDecoder
sys_certify_scheduled_resources from "FormalRV/Examples/FrameTraversal/slow_decoder.sysprog"
end SlowDecoder

theorem parallel_text_matches : Parallel.program = move PublicCalls.Parallel.program := rfl

theorem decoder_text_matches :
    DecoderLimited.program = move PublicCalls.DecoderLimited.program := rfl

theorem slow_text_matches : SlowDecoder.program = move PublicCalls.SlowDecoder.program := rfl

theorem parallel_exact : TextResourceAudit.ScheduledMatches Parallel.certificate 4 4000 := by
  decide +kernel

theorem decoder_exact : TextResourceAudit.ScheduledMatches DecoderLimited.certificate 2 8000 := by
  decide +kernel

theorem slow_exact : TextResourceAudit.ScheduledMatches SlowDecoder.certificate 4 5000 := by
  decide +kernel

#verify_clean parallel_text_matches
#verify_clean decoder_text_matches
#verify_clean slow_text_matches
#verify_clean parallel_exact
#verify_clean decoder_exact
#verify_clean slow_exact

end FormalRV.Examples.FrameTraversal
