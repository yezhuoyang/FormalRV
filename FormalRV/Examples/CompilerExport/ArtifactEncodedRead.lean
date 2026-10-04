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

artifact_text_def sourceBytes from "compiler/test/fixtures/translation/ArtifactEncoded.qppm"
artifact_text_def targetBytes from "compiler/test/fixtures/translation/ArtifactEncoded.qec"
theorem source_read : ArtifactRead.source sourceBytes = some Parsed.Encoded.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars sourceBytes
  simp only [String.toList_ofList]
  rfl
theorem target_read : ArtifactRead.target targetBytes = some Parsed.Encoded.target := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars targetBytes
  simp only [String.toList_ofList]
  rfl
theorem source_decodes : (ArtifactRead.source sourceBytes).isSome = true := by rw [source_read]; rfl
theorem target_decodes : (ArtifactRead.target targetBytes).isSome = true := by rw [target_read]; rfl
#verify_clean source_read
#verify_clean target_read
#verify_clean source_decodes
#verify_clean target_decodes
end FormalRV.CompilerArtifactTests.ReadControls
