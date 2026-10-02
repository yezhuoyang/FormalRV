import FormalRV.Compile.NativeScopedArtifact
import FormalRV.Compile.ArtifactRenderChunks
import FormalRV.Examples.GlobalCapacity.OriginalLookupNative
import FormalRV.Examples.GlobalCapacity.OriginalLookupText

/-! Complete artifact admission for the original Lookup source and its registered QEC output.
General resource composition and system-service accounting are separate obligations. -/
namespace FormalRV.Examples.GlobalCapacity.OriginalLookupTarget
open FormalRV.Compile OriginalLookupNativeData OriginalLookupText
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_render_checked rendered :
  (ArtifactSurface.targetLines target).map String.toList against actualTarget.rows

theorem target_text_checked : ArtifactSurface.checkTarget actualTarget target = true :=
  ArtifactRenderChunks.target_checked actualTarget target actualTarget.rows
    actualTarget.checked rendered

theorem code_checked : CodeSelection.check OriginalLookupScope.source target = true := by
  decide +kernel
theorem extraction_checked : EmittedExtraction.checkFile target = true := by decide +kernel
theorem recursion_checked : NativePlanRecursion.checkFile source plans = true := by decide +kernel
theorem capacity_checked : QecGlobalCapacity.checkFile target = true := by decide +kernel
theorem data_checked : QecDataCapacity.checkFile target = true := by decide +kernel

theorem certificate : NativeScopedArtifact.DataCertificate
    OriginalLookupScope.actualSource actualTarget OriginalLookupScope.source source target plans where
  sourceParsed := OriginalLookupScope.current_source_checked
  sourceScoped := OriginalLookupNative.normalization_checked
  targetPrinted := target_text_checked
  planChecked := OriginalLookupNative.all_native_passes_checked
  codeSelected := code_checked
  extractionChecked := extraction_checked
  recursionChecked := recursion_checked
  capacityChecked := capacity_checked
  dataChecked := data_checked

#verify_clean rendered
#verify_clean target_text_checked
#verify_clean code_checked
#verify_clean extraction_checked
#verify_clean recursion_checked
#verify_clean capacity_checked
#verify_clean data_checked
#verify_clean certificate
end FormalRV.Examples.GlobalCapacity.OriginalLookupTarget
