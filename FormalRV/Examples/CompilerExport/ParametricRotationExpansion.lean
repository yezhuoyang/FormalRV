import FormalRV.Compile.Execution.Parametric.ParametricExpansion
import FormalRV.Compile.Execution.CheckedExecution
import FormalRV.Compile.Lowering.Resources.ResourcePitch
import FormalRV.Examples.CompilerExport.ParametricFixtures

/-! Uniform replay of an actual OCaml-exported rotation loop. The trip count and rotation
exponent remain arbitrary, including an empty loop. Per-trip reservations are freshly rebased. -/
namespace FormalRV.CompilerExportTests.ParametricRotationCertificate

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def code := ParametricRotationLoop.target.codes[0]
def source := ParametricRotationLoop.source
def target := ParametricRotationLoop.target
def environment (count exponent : Nat) : Environment := { vars := [("n", count), ("e", exponent)] }
def cursor (count exponent : Nat) : GuardedPreparationCursor.Cursor :=
  { addressing := CheckedExecution.addressing (environment count exponent) }

def context (count exponent trip : Nat) : Instrument.Context :=
  { CheckedExecution.sourceContext (environment count exponent) with
    env := ("i", trip) :: (environment count exponent).vars }

def request (exponent trip : Nat) : TargetExecution.Rotation :=
  ⟨false, exponent, 5, (trip * 2, trip * 2 + 2), (trip * 4, trip * 4 + 4), 3, true,
    [("LogicData", 0, 0, .z)]⟩

def bodyTree (exponent trip : Nat) : GuardedTargetExecution.Action :=
  .seq (.atom (.rotation (request exponent trip))) .skip

def tree (count exponent : Nat) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence ((List.range count).map (bodyTree exponent))) .skip

def expanded (count exponent : Nat) := SourceExecution.expand source.gadgets 8
  (CheckedExecution.sourceContext (environment count exponent)) (source.progBody.getD .nop)

theorem target_expanded (count exponent : Nat) :
    GuardedTargetExecution.expand target.gadgets 256 8
      (CheckedExecution.targetContext (environment count exponent)) target.body.spine =
        .ok (tree count exponent) := by
  apply ParametricExpansion.target_range _ 254 8 _ _ _ _ _ (bodyTree exponent)
  intro i hi
  simp [GuardedTargetExecution.expand, GuardedTargetExecution.atomic, TargetExecution.expand,
    TranslationValidation.readPrefix, CheckedExecution.targetContext, environment,
    Environment.eval, nexpr_eval,
    ValidationTraversal.offsetBand, FormalRV.QParamQEC.Syntax.Band.at,
    TargetExecution.Context.target, ValidationTraversal.CallFrame.target,
    ValidationTraversal.CallFrame.factor, groundTarget, groundFactor, bodyTree, request,
    FormalRV.QParamQEC.Syntax.Prog.spine]
  rfl


def plan (count exponent : Nat) : DynamicReplay.Plan code target.mergedDecls
    [cursor count exponent] (expanded count exponent)
    (DynamicPreparationMatch.spine (tree count exponent)) [cursor count exponent] := by
  have steps (i : Nat) : DynamicReplay.Plan code [] [cursor count exponent]
      (.leaf (context count exponent i)
        (.ppmRot false [⟨.lit 0, .z, .q⟩] (.var "e") (.lit 5)
          (.lit 0) (.lit 2) (.lit 0) (.lit 4)))
      [.atom (.rotation (request exponent i))] [cursor count exponent] := by
    have metadata : ExecutionMatch.RotationValid code (context count exponent i) false
        (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4) (request exponent i) := by
      simp [ExecutionMatch.RotationValid, BandRelocation.Relocated, context, request,
        environment, CheckedExecution.sourceContext, Instrument.Context.index, code,
        ParametricRotationLoop.target, factorsCommute,
        nexpr_eval]
    have resolved : ExecutionMatch.groundSource code
        (cursor count exponent).matching.ports.addressing (context count exponent i)
        [⟨.lit 0, .z, .q⟩] = some (request exponent i).factors := by
      simp [ExecutionMatch.groundSource, ExecutionMatch.groundSourceFactor, request,
        code, ParametricRotationLoop.target, cursor,
        GuardedPreparationCursor.Cursor.matching, GuardedPreparationCursor.Cursor.ports,
        CheckedExecution.addressing, CheckedExecution.sourceContext, environment, context,
        Instrument.Context.site, Instrument.Context.index,
        nexpr_eval, Except.toOption]
    exact .leaf (.cons (.ordinary (.rotation resolved metadata)) .nil)
  have loop := ParametricExpansion.source_range_plan code []
    (fun _ name _ _ ↦ .error (.callFuel name))
    (CheckedExecution.sourceContext (environment count exponent))
    "i" (.lit 0) (.var "n")
    (.ppmRot false [⟨.lit 0, .z, .q⟩] (.var "e") (.lit 5)
      (.lit 0) (.lit 2) (.lit 0) (.lit 4))
    (fun _ ↦ [cursor count exponent])
    (fun i ↦ [.atom (.rotation (request exponent i))]) (fun i _ ↦ by
      simpa only [context, Instrument.Context.index,
        nexpr_eval, Nat.zero_add] using! steps i)
  simpa only [tree, DynamicPreparationMatch.spine, ParametricExpansion.spine_sequence,
    List.map_map, List.append_nil, bodyTree] using! loop

#verify_clean target_expanded
#verify_clean plan

end FormalRV.CompilerExportTests.ParametricRotationCertificate
