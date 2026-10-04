import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Examples.CompilerExport.ArtifactParsedFixtures

namespace FormalRV.CompilerArtifactTests.ReadControls

open FormalRV.Compile
open ArtifactText
open FormalRV.QEC.Parametric (IdxExpr)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

artifact_text_def preparationSourceBytes from "compiler/test/fixtures/translation/ArtifactRepeatPreparation.qppm"
artifact_text_def preparationTargetBytes from "compiler/test/fixtures/translation/ArtifactRepeatPreparation.qec"
theorem preparation_source_read :
    ArtifactRead.source preparationSourceBytes = some Parsed.RepeatPreparation.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars preparationSourceBytes
  simp only [String.toList_ofList]
  rfl
theorem preparation_target_read :
    ArtifactRead.target preparationTargetBytes = some Parsed.RepeatPreparation.target := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars preparationTargetBytes
  simp only [String.toList_ofList]
  rfl
theorem preparation_source_decodes :
    (ArtifactRead.source preparationSourceBytes).isSome = true := by rw [preparation_source_read]; rfl
theorem preparation_target_decodes :
    (ArtifactRead.target preparationTargetBytes).isSome = true := by rw [preparation_target_read]; rfl
#verify_clean preparation_source_read
#verify_clean preparation_target_read
#verify_clean preparation_source_decodes
#verify_clean preparation_target_decodes
end FormalRV.CompilerArtifactTests.ReadControls
