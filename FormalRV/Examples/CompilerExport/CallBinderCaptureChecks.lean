import FormalRV.Examples.CompilerExport.CallBinderCaptureBefore
import FormalRV.Examples.CompilerExport.CallBinderCaptureFixture
import FormalRV.Compile.Lowering.Calls.ReturnedRecordBinder
import FormalRV.Compile.FileCertificate.ConstructedTraversal
import FormalRV.Compile.Artifact.ArtifactText

/-! The actual before-fix output passes allocation checks but reads the wrong measurement.
The corrected export constructs its source/emission receipts without supplied histories. -/
namespace FormalRV.CompilerExportTests.CallBinderCaptureChecks

open FormalRV.Compile TranslationValidation
open FormalRV.QParamQEC.Syntax
open CallBinderCaptureFixture (source target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem same_source : CallBinderCaptureBefore.source = source := rfl

def candidate (file : File) := ConstructedTraversal.certify source file {} 2 64

theorem before_rejected : (candidate CallBinderCaptureBefore.target).isSome = false := by
  decide +kernel

theorem after_constructed : (candidate target).isSome = true := by decide +kernel

def scopeCheck (file : File) :=
  match GuardedTargetExecution.expand file.gadgets 64 2 (CheckedExecution.targetContext {})
      file.body.spine with
  | .error _ => false
  | .ok tree => DynamicFileScope.check source file {}
      (SourceExecution.expand source.gadgets 2 (CheckedExecution.sourceContext {})
        (source.progBody.getD .nop)) tree

theorem both_allocations_pass :
    scopeCheck CallBinderCaptureBefore.target = true ∧ scopeCheck target = true := by
  decide +kernel

def returnedSelector (file : File) : Band := match file.body with
  | .forRange _ _ _ body => match body.spine.getLast? with
    | some (.stmt (.condFrame [.bits _ band _] _)) => band
    | _ => ⟨.lit 0, .lit 0⟩
  | _ => ⟨.lit 0, .lit 0⟩

theorem concrete_wrong_writer :
    (returnedSelector CallBinderCaptureBefore.target).at { vars := [("i", 1)] } = (22, 24) ∧
    (returnedSelector target).at { vars := [("i", 1)] } = (28, 30) := by decide +kernel

theorem old_freshness_obligation_fails :
    CallBinderSubstitution.free "i" [("b", .var "i")] = false := by decide +kernel

theorem renamed_freshness_obligation_passes :
    CallBinderSubstitution.free "rv_export0" [("b", .var "i")] = true := by decide +kernel

artifact_string_def sourceText from "compiler/test/fixtures/translation/CallBinderCapture.qppm"
artifact_string_def targetText from "FormalRV/Examples/CompilerExport/CallBinderCaptureFixture.qec"

theorem source_fresh : sourceText = CallBinderCaptureFixture.sourceText := rfl
theorem target_fresh : targetText = CallBinderCaptureFixture.qecText := rfl

#verify_clean same_source
#verify_clean before_rejected
#verify_clean after_constructed
#verify_clean both_allocations_pass
#verify_clean concrete_wrong_writer
#verify_clean old_freshness_obligation_fails
#verify_clean renamed_freshness_obligation_passes
#verify_clean source_fresh
#verify_clean target_fresh

end FormalRV.CompilerExportTests.CallBinderCaptureChecks
