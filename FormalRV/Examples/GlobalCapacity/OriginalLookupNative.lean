import FormalRV.Examples.GlobalCapacity.OriginalLookupNativeData
import FormalRV.Examples.GlobalCapacity.OriginalLookupScope

namespace FormalRV.Examples.GlobalCapacity.OriginalLookupNative
open FormalRV.Compile OriginalLookupNativeData
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem normalized_matches : source = OriginalLookupScope.normalizedSource := by rfl

theorem normalization_checked :
    SourceFormalRenaming.checkFile OriginalLookupScope.source source = true := by
  rw [normalized_matches]
  exact OriginalLookupScope.normalization_checked

theorem all_native_passes_checked : NativePlanPortBounds.checkFile source target plans = true := by
  decide +kernel

#verify_clean normalized_matches
#verify_clean normalization_checked
#verify_clean all_native_passes_checked
end FormalRV.Examples.GlobalCapacity.OriginalLookupNative
