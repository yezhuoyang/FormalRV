import FormalRV.Compile.System.Physical.PublicFrame
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.PublicFrames
open FormalRV.QParamSpecSys

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Parallel
sys_certify_scheduled_resources from "FormalRV/Examples/PublicFrames/parallel.sysprog"
end Parallel

namespace DecoderLimited
sys_certify_scheduled_resources from "FormalRV/Examples/PublicFrames/decoder_limited.sysprog"
end DecoderLimited

namespace SlowDecoder
sys_certify_scheduled_resources from "FormalRV/Examples/PublicFrames/slow_decoder.sysprog"
end SlowDecoder

theorem parallel_exact : TextResourceAudit.ScheduledMatches Parallel.certificate 4 2000 := by
  decide +kernel

theorem decoder_limited_exact :
    TextResourceAudit.ScheduledMatches DecoderLimited.certificate 2 4000 := by decide +kernel

theorem slow_decoder_exact :
    TextResourceAudit.ScheduledMatches SlowDecoder.certificate 4 2500 := by decide +kernel

theorem parallel_reserved : Parallel.source_services.memory.final.peak = 4 := by decide +kernel

theorem decoder_limited_reserved : DecoderLimited.source_services.memory.final.peak = 2 := by
  decide +kernel

#verify_clean parallel_exact
#verify_clean decoder_limited_exact
#verify_clean slow_decoder_exact
#verify_clean parallel_reserved
#verify_clean decoder_limited_reserved

end FormalRV.Examples.PublicFrames
