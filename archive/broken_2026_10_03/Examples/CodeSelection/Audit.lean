import FormalRV.Compile.NativePlanArtifact

namespace FormalRV.Examples.CodeSelection.Audit
open FormalRV.Compile FormalRV.QParamQEC.Syntax
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def oldSource from "FormalRV/Examples/CodeSelection/Before/api_code_override.qppm"
artifact_text_def oldTarget from "FormalRV/Examples/CodeSelection/Before/api_code_override.qec"
artifact_text_def duplicateSelection from
  "FormalRV/Examples/CodeSelection/Before/overwritten_selection.qppm"

theorem old_source_selects_steane :
    (ArtifactRead.source oldSource).map (·.codeDecl) = some (some ("steane", 3)) := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars oldSource
  simp only [String.toList_ofList]
  rfl

theorem old_target_uses_zero_parent_checks :
    (ArtifactRead.target oldTarget).map (fun f ↦ f.codes.map
      (fun c ↦ (c.n, c.d, c.stabs.length))) = some [(1, 1, 0)] := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars oldTarget
  simp only [String.toList_ofList]
  decide +kernel

theorem wrong_code_refused :
    ((ArtifactRead.source oldSource).bind fun source ↦
      (ArtifactRead.target oldTarget).map (CodeSelection.check source)) = some false := by
  unfold ArtifactRead.source ArtifactRead.target ArtifactRead.lines
    ArtifactSurface.significantChars oldSource oldTarget
  simp only [String.toList_ofList]
  decide +kernel

theorem overwritten_distance_refused : ArtifactRead.source duplicateSelection = none := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars duplicateSelection
  simp only [String.toList_ofList]
  rfl

private def source : SourceFile := ⟨[], [], none, none, none, some ("steane", 3), none, [], none⟩
private def target (code : CodeBlock) : File :=
  ⟨[], [], [code], [], [], [], none, none, none, .skip, ⟨.lit 0, .lit 0, .lit 0⟩⟩

theorem signed_logical_change_refused :
    CodeSelection.check source (target { CodeInterpretation.steane with
      logZ := CodeInterpretation.steane.logZ.map (fun row ↦ {row with negative := true}) }) =
      false := by decide +kernel

theorem removed_check_refused :
    CodeSelection.check source (target {CodeInterpretation.steane with
      stabs := CodeInterpretation.steane.stabs.tail}) = false := by decide +kernel

theorem reordered_declarations_preserve_selection :
    CodeSelection.check {source with
      codes := [CodeInterpretation.fiveQubit, CodeInterpretation.steane]}
      (target CodeInterpretation.steane) = true := by decide +kernel

theorem ambiguous_declarations_refused :
    CodeSelection.check {source with codes := [CodeInterpretation.steane,
      {CodeInterpretation.steane with name := "sTeAnE"}]}
      (target CodeInterpretation.steane) = false := by decide +kernel

#verify_clean old_source_selects_steane
#verify_clean old_target_uses_zero_parent_checks
#verify_clean wrong_code_refused
#verify_clean overwritten_distance_refused
#verify_clean signed_logical_change_refused
#verify_clean removed_check_refused
#verify_clean reordered_declarations_preserve_selection
#verify_clean ambiguous_declarations_refused
end FormalRV.Examples.CodeSelection.Audit
