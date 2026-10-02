import FormalRV.Examples.GlobalCapacity.LookupNativeData
import FormalRV.Examples.GlobalCapacity.LookupSource

/-! All native-plan passes for the actual Lookup input. The source parser connection
is checked too. Target-text association and whole-file resource composition are separate
obligations; this module deliberately does not claim a complete artifact certificate. -/
namespace FormalRV.Examples.GlobalCapacity.LookupNative
open FormalRV.Compile LookupNativeData
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem source_matches : source = LookupSource.source := by rfl

theorem source_text_checked : ArtifactRead.source LookupSource.actualSource = some source := by
  rw [source_matches]
  exact LookupSource.current_source_checked

theorem all_native_passes_checked : NativePlanPortBounds.checkFile source target plans = true := by
  decide +kernel

#verify_clean source_matches
#verify_clean source_text_checked
#verify_clean all_native_passes_checked
end FormalRV.Examples.GlobalCapacity.LookupNative
