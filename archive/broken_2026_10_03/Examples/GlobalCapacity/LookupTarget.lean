import FormalRV.Compile.ArtifactRenderChunks
import FormalRV.Examples.GlobalCapacity.LookupText
import FormalRV.Examples.GlobalCapacity.LookupNative

/-! Complete source/target artifact association for the emitted Lookup input.
The native, code, extraction, recursion and capacity gates are tied to these same files.
General resource composition and the release matrix remain separate obligations. -/
namespace FormalRV.Examples.GlobalCapacity.LookupTarget
open FormalRV.Compile LookupNativeData LookupText
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_render_checked rendered :
  (ArtifactSurface.targetLines target).map String.toList against actualTarget.rows

theorem target_text_checked : ArtifactSurface.checkTarget actualTarget target = true :=
  ArtifactRenderChunks.target_checked actualTarget target actualTarget.rows
    actualTarget.checked rendered

theorem code_selection_checked : CodeSelection.check source target = true := by decide +kernel
theorem extraction_checked : EmittedExtraction.checkFile target = true := by decide +kernel
theorem recursion_checked : NativePlanRecursion.checkFile source plans = true := by decide +kernel
theorem capacity_checked : QecGlobalCapacity.checkFile target = true := by decide +kernel
theorem data_checked : QecDataCapacity.checkFile target = true := by decide +kernel

theorem certificate : NativePlanArtifact.DataCertificate
    LookupSource.actualSource actualTarget source target plans where
  sourceParsed := LookupNative.source_text_checked
  targetPrinted := target_text_checked
  planChecked := LookupNative.all_native_passes_checked
  codeSelected := code_selection_checked
  extractionChecked := extraction_checked
  recursionChecked := recursion_checked
  capacityChecked := capacity_checked
  dataChecked := data_checked

#verify_clean rendered
#verify_clean target_text_checked
#verify_clean code_selection_checked
#verify_clean extraction_checked
#verify_clean recursion_checked
#verify_clean capacity_checked
#verify_clean data_checked
#verify_clean certificate
end FormalRV.Examples.GlobalCapacity.LookupTarget
