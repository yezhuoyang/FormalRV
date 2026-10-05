import FormalRV.Compile.Artifact.ArtifactTextChunks

namespace FormalRV.Examples.GlobalCapacity.OriginalLookupText
open FormalRV.Compile
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_checked_text actualTarget from "FormalRV/Examples/Lookup/Lookup.qec"

#verify_clean actualTarget.checked
end FormalRV.Examples.GlobalCapacity.OriginalLookupText
