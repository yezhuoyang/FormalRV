import FormalRV.Examples.CompilerExport.ParametricSyntaxControls

/-! Actual OCaml nested-loop syntax, checked for arbitrary dimensions and exponent. -/
namespace FormalRV.CompilerExportTests.ParametricNestedComposition

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation
open ParametricRotationCertificate (code request bodyTree)
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def source := ParametricRotationNested.source
def target := ParametricRotationNested.target

def environment (count columns exponent : Nat) : Environment :=
  { vars := [("n", count), ("m", columns), ("e", exponent)] }

def cursor (count columns exponent : Nat) : GuardedPreparationCursor.Cursor :=
  { addressing := CheckedExecution.addressing (environment count columns exponent) }

def context (count columns exponent row col : Nat) : Instrument.Context :=
  { CheckedExecution.sourceContext (environment count columns exponent) with
    env := ("j", col) :: ("i", row) :: (environment count columns exponent).vars }

def innerTree (columns exponent row : Nat) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence
    ((List.range columns).map (fun j ↦ bodyTree exponent (row * columns + j)))) .skip

def tree (count columns exponent : Nat) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence
    ((List.range count).map (innerTree columns exponent))) .skip

noncomputable def sourceDerivation (count columns exponent : Nat) :
    SourceComposition.Derivation code target.mergedDecls source.gadgets 8
      (CheckedExecution.sourceContext (environment count columns exponent))
      (source.progBody.getD .nop) [cursor count columns exponent]
      (DynamicPreparationMatch.spine (tree count columns exponent))
      [cursor count columns exponent] := by
  have steps (i j : Nat) : SourceComposition.Derivation code [] source.gadgets 8
      (context count columns exponent i j) (.ppmRot false [⟨.lit 0, .z, .q⟩] (.var "e") (.lit 5)
          (.lit 0) (.lit 2) (.lit 0) (.lit 4)) [cursor count columns exponent]
      [.atom (.rotation (request exponent (i * columns + j)))] [cursor count columns exponent] := by
    have metadata : ExecutionMatch.RotationValid code (context count columns exponent i j) false
        (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4)
        (request exponent (i * columns + j)) := by
      simp [ExecutionMatch.RotationValid, BandRelocation.Relocated, context, request,
        environment, CheckedExecution.sourceContext, Instrument.Context.index,
        ParametricRotationCertificate.code,
        ParametricRotationLoop.target, factorsCommute,
        nexpr_eval]
    have resolved : ExecutionMatch.groundSource code
        (cursor count columns exponent).matching.ports.addressing
        (context count columns exponent i j)
        [⟨.lit 0, .z, .q⟩] = some (request exponent (i * columns + j)).factors := by
      simp [ExecutionMatch.groundSource, ExecutionMatch.groundSourceFactor, request,
        ParametricRotationCertificate.code, ParametricRotationLoop.target, cursor,
        GuardedPreparationCursor.Cursor.matching, GuardedPreparationCursor.Cursor.ports,
        CheckedExecution.addressing, CheckedExecution.sourceContext, environment, context,
        Instrument.Context.site, Instrument.Context.index,
        nexpr_eval, Except.toOption]
    exact .leaf (by trivial) (.cons (.ordinary (.rotation resolved metadata)) .nil)
  have inner (i : Nat) := SourceComposition.Derivation.range
    (code := code) (decls := []) (gadgets := source.gadgets) (fuel := 8)
    (ctx := { CheckedExecution.sourceContext (environment count columns exponent) with
      env := ("i", i) :: (environment count columns exponent).vars })
    (name := "j") (lo := .lit 0) (hi := .var "m")
    (body := .ppmRot false [⟨.lit 0, .z, .q⟩] (.var "e") (.lit 5)
      (.lit 0) (.lit 2) (.lit 0) (.lit 4))
    (fun _ ↦ [cursor count columns exponent])
    (fun j ↦ [.atom (.rotation (request exponent (i * columns + j)))]) (fun j _ ↦ by
      simpa only [context, Instrument.Context.index,
        nexpr_eval, Nat.zero_add] using! steps i j)
  have outer := SourceComposition.Derivation.range
    (code := code) (decls := []) (gadgets := source.gadgets) (fuel := 8)
    (ctx := CheckedExecution.sourceContext (environment count columns exponent))
    (name := "i") (lo := .lit 0) (hi := .var "n")
    (body := .forRange "j" (.lit 0) (.var "m")
      (.ppmRot false [⟨.lit 0, .z, .q⟩] (.var "e") (.lit 5)
        (.lit 0) (.lit 2) (.lit 0) (.lit 4)))
    (fun _ ↦ [cursor count columns exponent])
    (fun i ↦ DynamicPreparationMatch.spine (innerTree columns exponent i)) (fun i _ ↦ by
      simpa only [innerTree, DynamicPreparationMatch.spine, ParametricExpansion.spine_sequence,
        bodyTree, List.append_nil, List.map_map, Instrument.Context.index,
        CheckedExecution.sourceContext, environment, nexpr_eval,
        Nat.zero_add, Nat.sub_zero] using! inner i)
  simpa only [tree, DynamicPreparationMatch.spine, ParametricExpansion.spine_sequence,
    List.append_nil, List.map_map, Instrument.Context.index, CheckedExecution.sourceContext,
    environment,
    nexpr_eval, Nat.sub_zero] using! outer

def targetDerivation (count columns exponent : Nat) :
    TargetComposition.Derivation target.gadgets 256 8
      (CheckedExecution.targetContext (environment count columns exponent)) target.body.spine
      (tree count columns exponent) := by
  apply TargetComposition.Derivation.range (innerTree columns exponent) ?_ .nil
  intro i hi
  apply TargetComposition.Derivation.range (fun j ↦ bodyTree exponent (i * columns + j)) ?_ .nil
  intro j hj
  apply TargetComposition.Derivation.primitive (.rotation _) ?_ .nil
  simp [GuardedTargetExecution.atomic, TargetExecution.expand,
    TranslationValidation.readPrefix, CheckedExecution.targetContext, environment,
    Environment.eval, nexpr_eval,
    ValidationTraversal.offsetBand, FormalRV.QParamQEC.Syntax.Band.at,
    TargetExecution.Context.target, ValidationTraversal.CallFrame.target,
    ValidationTraversal.CallFrame.factor, groundTarget, groundFactor, request,
    Nat.add_mul, Nat.mul_assoc]
  rfl

#verify_clean sourceDerivation
#verify_clean targetDerivation

end FormalRV.CompilerExportTests.ParametricNestedComposition
