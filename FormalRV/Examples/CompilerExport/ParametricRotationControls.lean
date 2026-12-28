import FormalRV.Examples.CompilerExport.ParametricRotationScope
import FormalRV.Compile.Artifact.ArtifactRenderChunks

/-! Text association and deliberate reservation-overlap mutations of actual compiler output. -/
namespace FormalRV.CompilerExportTests.ParametricRotationControls

open FormalRV.Compile ParametricRotationCertificate

set_option maxRecDepth 100000

artifact_checked_text loopText of ParametricRotationLoop.qecText

artifact_render_checked loop_rows :
  (ArtifactSurface.targetLines ParametricRotationLoop.target).map String.toList
    against loopText.rows

theorem surface_loop : ArtifactSurface.checkTarget ParametricRotationLoop.qecText
    ParametricRotationLoop.target = true :=
  loopText.source ▸ ArtifactRenderChunks.target_checked loopText ParametricRotationLoop.target
    loopText.rows loopText.checked loop_rows

artifact_checked_text nestedText of ParametricRotationNested.qecText

artifact_render_checked nested_rows :
  (ArtifactSurface.targetLines ParametricRotationNested.target).map String.toList
    against nestedText.rows

theorem surface_nested : ArtifactSurface.checkTarget ParametricRotationNested.qecText
    ParametricRotationNested.target = true :=
  nestedText.source ▸ ArtifactRenderChunks.target_checked nestedText ParametricRotationNested.target
    nestedText.rows nestedText.checked nested_rows

artifact_checked_text callText of ParametricRotationCall.qecText

artifact_render_checked call_rows :
  (ArtifactSurface.targetLines ParametricRotationCall.target).map String.toList
    against callText.rows

theorem surface_call : ArtifactSurface.checkTarget ParametricRotationCall.qecText
    ParametricRotationCall.target = true :=
  callText.source ▸ ArtifactRenderChunks.target_checked callText ParametricRotationCall.target
    callText.rows callText.checked call_rows

def checkScope (target : FormalRV.QParamQEC.Syntax.File) (count exponent : Nat) :
    Except String Bool := do
  let result ← GuardedTargetExecution.expand target.gadgets 256 8
    (CheckedExecution.targetContext (environment count exponent)) target.body.spine
  return DynamicFileScope.check source target (environment count exponent)
    (expanded count exponent) result

theorem original_scoped (count exponent : Nat) : checkScope target count exponent = .ok true := by
  simp [checkScope, target_expanded, scope]

theorem ancilla_overlap_refused : checkScope ParametricRotationOverlap.target 2 3 = .ok false := by
  decide +kernel

theorem record_overlap_refused :
    checkScope ParametricRotationRecordOverlap.target 2 3 = .ok false := by decide +kernel

#verify_clean surface_loop
#verify_clean surface_nested
#verify_clean surface_call
#verify_clean original_scoped
#verify_clean ancilla_overlap_refused
#verify_clean record_overlap_refused

end FormalRV.CompilerExportTests.ParametricRotationControls
