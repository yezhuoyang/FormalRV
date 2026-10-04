import FormalRV.Compile.FileCertificate.ArtifactTraversal
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.Examples.CompilerExport.CallBinderCaptureFixture

/-! Direct checks of actual source/QEC files, including the preserved wrong-record output.
The acceptance computation has no exported AST argument. -/
namespace FormalRV.CompilerExportTests.ArtifactCallConstruction

open FormalRV.Compile

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def sourceBytes from "compiler/test/fixtures/translation/CallBinderCapture.qppm"
artifact_text_def targetBytes from "FormalRV/Examples/CompilerExport/CallBinderCaptureFixture.qec"
artifact_text_def brokenBytes from "FormalRV/Examples/CompilerExport/CallBinderCaptureBefore.qec"
artifact_text_def duplicateBytes from "compiler/test/fixtures/translation/DuplicateGadget.qppm"

artifact_qec_def parsedTarget := ArtifactRead.target targetBytes
artifact_qec_def parsedBroken := ArtifactRead.target brokenBytes

theorem source_read : ArtifactRead.source sourceBytes = some CallBinderCaptureFixture.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars sourceBytes
  simp only [String.toList_ofList]
  rfl

theorem target_read : ArtifactRead.target targetBytes = some parsedTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars targetBytes
  simp only [String.toList_ofList]
  decide +kernel

theorem broken_read : ArtifactRead.target brokenBytes = some parsedBroken := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars brokenBytes
  simp only [String.toList_ofList]
  decide +kernel

theorem actual_files_constructed :
    (ArtifactTraversal.certify sourceBytes targetBytes {} 2 64 {}).isSome = true := by
  rw [ArtifactTraversal.certify_isSome source_read target_read]
  decide +kernel

theorem actual_wrong_record_rejected :
    (ArtifactTraversal.certify sourceBytes brokenBytes {} 2 64 {}).isSome = false := by
  rw [ArtifactTraversal.certify_isSome source_read broken_read]
  decide +kernel

theorem duplicate_declaration_rejected : (ArtifactRead.source duplicateBytes).isNone = true := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars duplicateBytes
  simp only [String.toList_ofList]
  decide +kernel

theorem malformed_maps_rejected :
    (["touch() @ shfit(1)", "touch() @ id(1)", "touch() @ shift()",
      "touch() @ shift(1, 2)", "touch() @ id() trailing()", "touch(1,)"]).all
      (fun text ↦ (ArtifactRead.readSourceCall text.toList).isNone) = true := by decide +kernel

theorem shift_preserved :
    ArtifactRead.readSourceCall "touch(2) @ shift(1)".toList = some
      (.call "touch" [.lit 2] (.gen (.add (.lit 1) (.var "#i")))) := by rfl

#verify_clean source_read
#verify_clean target_read
#verify_clean broken_read
#verify_clean actual_files_constructed
#verify_clean actual_wrong_record_rejected
#verify_clean duplicate_declaration_rejected
#verify_clean malformed_maps_rejected
#verify_clean shift_preserved

end FormalRV.CompilerExportTests.ArtifactCallConstruction
