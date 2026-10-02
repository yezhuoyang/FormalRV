import FormalRV.Compile.ArtifactTextChunks

/-! Kernel-checked normalization of the complete current Lookup QEC file.
Recheck this module directly after changing external file bytes. -/
namespace FormalRV.Examples.GlobalCapacity.LookupText
open FormalRV.Compile
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_checked_text actualTarget from "FormalRV/Examples/GlobalCapacity/LookupInputs.qec"

#verify_clean actualTarget.checked
end FormalRV.Examples.GlobalCapacity.LookupText
