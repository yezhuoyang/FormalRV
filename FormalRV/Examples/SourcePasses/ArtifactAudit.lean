import FormalRV.Compile.NativePlanArtifact

/-! The frozen native distance-option counterexample and fail-closed source boundaries.
Specification blocks are non-executable input to a separate specification checker; accepting
their presence here does not prove their claims or use them as parameter assumptions. -/
namespace FormalRV.Examples.SourcePasses.ArtifactAudit
open FormalRV.Compile

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def malformed from
  "FormalRV/Examples/SourcePasses/Before/ignored_code_distance.qppm"
artifact_text_def beforeTarget from
  "FormalRV/Examples/SourcePasses/Before/ignored_code_distance.qec"

theorem malformed_distance_refused : ArtifactRead.source malformed = none := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars malformed
  simp only [String.toList_ofList]
  rfl

theorem old_output_used_default :
    (ArtifactRead.target beforeTarget).map (fun file ↦ file.codes.map (·.d)) = some [3] := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars beforeTarget
  simp only [String.toList_ofList]
  decide +kernel

theorem spec_boundary_retains_following_code :
    ArtifactRead.executableLines false
      [(0, "spec program:".toList), (2, "requires n > 0".toList),
       (0, "unexpected_instruction".toList)] = [(0, "unexpected_instruction".toList)] := by
  decide +kernel

theorem typo_is_not_a_spec_block :
    ArtifactRead.executableLines false
      [(0, "specc program:".toList), (2, "skip".toList)] =
      [(0, "specc program:".toList), (2, "skip".toList)] := by decide +kernel

#verify_clean malformed_distance_refused
#verify_clean old_output_used_default
#verify_clean spec_boundary_retains_following_code
#verify_clean typo_is_not_a_spec_block
end FormalRV.Examples.SourcePasses.ArtifactAudit
