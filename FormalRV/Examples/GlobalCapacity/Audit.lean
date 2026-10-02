import FormalRV.Examples.GlobalCapacity.Before
import FormalRV.Examples.GlobalCapacity.Renamed

namespace FormalRV.Examples.GlobalCapacity
open FormalRV.Compile
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def capturedText from "FormalRV/Examples/GlobalCapacity/Before/Captured.qec"
artifact_text_def capturedCallResourcesText from
  "FormalRV/Examples/GlobalCapacity/Before/CallResourcesCaptured.qec"

theorem historical_call_resources_refused :
    (ArtifactRead.target capturedCallResourcesText).map QecGlobalCapacity.checkFile =
      some false := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars
    capturedCallResourcesText
  simp only [String.toList_ofList]
  decide +kernel

theorem historical_surface :
    ArtifactSurface.checkTargetWithoutSummary capturedText Before.captured = true := by
  unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars capturedText
  simp only [String.toList_ofList, String.toList_append]
  simp [ArtifactSurface.targetLines, ArtifactSurface.codeLines, ArtifactSurface.mergedLine,
    ArtifactSurface.program, ArtifactSurface.statement, ArtifactSurface.codeOperator,
    ArtifactSurface.band, ArtifactSurface.target, ArtifactSurface.factor, ArtifactSurface.indent,
    ArtifactSurface.formal, ArtifactSurface.index, ArtifactSurface.foldIndex,
    ArtifactSurface.resourceLine, ArtifactSurface.comma, ArtifactSurface.count,
    ArtifactSurface.countStatement, ArtifactSurface.address, ArtifactSurface.proven,
    ArtifactSurface.selectors, ArtifactSurface.selector, ArtifactSurface.creg,
    ArtifactSurface.kind, ArtifactSurface.gadgetLines, String.join, String.intercalate,
    List.foldl, String.toList_append, Before.captured]
  all_goals decide +kernel

theorem old_scalar_admission : QecScalarScope.checkFile Before.captured = true := by
  decide +kernel

theorem capture_refused : QecGlobalCapacity.checkFile Before.captured = false := by
  decide +kernel

theorem actual_capacity_loss :
    let env : TranslationValidation.Environment := { vars := [("n", 3)] }
    env.eval (.var "n") = 3 ∧
      (CallSubstitution.bind env [("n", .lit 0)]).eval (.var "n") = 0 := by
  decide +kernel

theorem dead_loop_refused : QecGlobalCapacity.checkFile
    { Before.captured with body := .forRange "j" (.lit 0) (.lit 0) Before.captured.body }
      = false := by decide +kernel

theorem table_bound_refused : QecGlobalCapacity.stable [("n", .lit 0)]
    (.tableMax "width" (.var "n")) = false := by decide +kernel

theorem identity_binding_keeps_capacity (env : TranslationValidation.Environment) :
    (CallSubstitution.bind env [("n", .var "n")]).eval (.var "n") = env.eval (.var "n") :=
  QecGlobalCapacity.call_preserves (by decide +kernel) env

theorem renamed_file : QecGlobalCapacity.checkFile Renamed.target = true :=
  Renamed.capacity_checked

theorem every_current_body_safe :
    QecGlobalCapacity.Safe (QecGlobalCapacity.capacities Renamed.target)
      Renamed.target.gadgets Renamed.target.body ∧
      ∀ g ∈ Renamed.target.gadgets,
        QecGlobalCapacity.Safe (QecGlobalCapacity.capacities Renamed.target)
          Renamed.target.gadgets g.gbody :=
  Renamed.capacity_files_checked.dimensions

#verify_clean historical_surface
#verify_clean historical_call_resources_refused
#verify_clean old_scalar_admission
#verify_clean capture_refused
#verify_clean actual_capacity_loss
#verify_clean dead_loop_refused
#verify_clean table_bound_refused
#verify_clean identity_binding_keeps_capacity
#verify_clean renamed_file
#verify_clean every_current_body_safe
end FormalRV.Examples.GlobalCapacity
