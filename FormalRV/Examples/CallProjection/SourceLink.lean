import FormalRV.Examples.CallProjection.Controls
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection

namespace FormalRV.Examples.CallProjection.SourceLink
open FormalRV.Compile FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

artifact_text_def qecText from "FormalRV/Examples/CallProjection/parallel.qec"
artifact_qec_def qecSource := ArtifactRead.target qecText

theorem source_text : ArtifactSurface.significantLines qecText =
    (ArtifactSurface.targetLines qecSource).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound qecText qecSource (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta qecText
    rw [String.toList_ofList]
    decide +kernel)

def callee := qecSource.gadgets[0]'(by decide +kernel)

theorem source_body : callee.gbody.spine = [.stmt (.alloc .phys ⟨.lit 0, .var "n"⟩)] := by
  decide +kernel

theorem complete_source_calls : qecSource.body.spine =
    [.call "reserve" [.var "LogicData", .lit 1],
     .call "reserve" [.var "LogicData", .lit 2]] := by decide +kernel

/-- The actual source declaration uses the proved call rule for every scalar argument. -/
theorem all_source_arguments (argument : IdxExpr) :
    QecCallProjection.project callee.gformals [.var "LogicData", argument] =
      some [("n", argument)] := rfl

theorem source_width_transport (env : TranslationValidation.Environment) (argument : IdxExpr) :
    env.eval (CallSubstitution.index [("n", argument)] (.sub (.var "n") (.lit 0))) =
      env.eval argument := by
  rw [QecCallProjection.substitution_correct env _ (all_source_arguments argument)]
  have signature : callee.gformals = [.fam "FiveQubit" (.lit 1) "LogicData", .idx "n"] := rfl
  rw [signature]
  simp [QecCallProjection.sourceEnvironment, TranslationValidation.Environment.eval,
    nexpr_eval]

theorem emitted_scalar_signature : (Parallel.program.gadgets.find?
    (fun g ↦ g.name == "reserve")).map (fun g ↦ g.formals) =
      some ["n", "rv_pabase"] := by decide +kernel

theorem complete_emitted_calls : Parallel.program.body =
    .seq (.call "reserve" [.lit 1, .lit 0] ⟨.lit 0, .ns⟩)
      (.call "reserve" [.lit 2, .lit 1] ⟨.lit 0, .ns⟩) := by decide +kernel

def requestSizes (ops : List FormalRV.System.SysProg.SysOp) : List Nat :=
  ops.filterMap (fun op ↦ match op.kind with
    | .requestAncilla count => some (count.eval Parallel.program.env)
    | _ => none)

theorem actual_allocation_sizes : requestSizes Parallel.raw = [1, 2] ∧
    requestSizes Serial.raw = [1, 2] ∧ requestSizes Nested.raw = [1, 2] := by decide +kernel

theorem actual_fresh_frames : Parallel.raw.flatMap
    (FormalRV.QParamSpecSys.Lifetimes.allocationKeys Parallel.program.env) =
      [(.anc, 0), (.anc, 1), (.anc, 2)] := by decide +kernel

theorem nested_callee_receives_its_frame : (Nested.program.gadgets.find?
    (fun g ↦ g.name == "outer")).map (fun g ↦ g.body) =
      some (.call "reserve" [.var "n", .var "rv_pabase"] ⟨.lit 0, .ns⟩) := by decide +kernel

artifact_text_def nestedText from "FormalRV/Examples/CallProjection/nested.qec"
artifact_qec_def nestedSource := ArtifactRead.target nestedText

theorem nested_source_text : ArtifactSurface.significantLines nestedText =
    (ArtifactSurface.targetLines nestedSource).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound nestedText nestedSource (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta nestedText
    rw [String.toList_ofList]
    decide +kernel)

theorem complete_nested_source : nestedSource.body.spine =
    [.call "outer" [.var "LogicData", .lit 1],
     .call "outer" [.var "LogicData", .lit 2]] ∧
    (nestedSource.gadgets.find? (fun g ↦ g.gname == "outer")).map
      (fun g ↦ g.gbody.spine) = some [.call "reserve" [.var "LogicData", .var "n"]] := by
  decide +kernel

#verify_clean source_text
#verify_clean source_body
#verify_clean complete_source_calls
#verify_clean all_source_arguments
#verify_clean source_width_transport
#verify_clean emitted_scalar_signature
#verify_clean complete_emitted_calls
#verify_clean actual_allocation_sizes
#verify_clean actual_fresh_frames
#verify_clean nested_callee_receives_its_frame
#verify_clean nested_source_text
#verify_clean complete_nested_source
end FormalRV.Examples.CallProjection.SourceLink
