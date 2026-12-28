import FormalRV.Examples.CompilerExport.ParametricSyntaxControls

/-! Actual OCaml gadget-loop syntax, with arbitrary trip count and rotation exponent. -/
namespace FormalRV.CompilerExportTests.ParametricCallComposition

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation
open ParametricRotationCertificate (code environment cursor request bodyTree)
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def source := ParametricRotationCall.source
def target := ParametricRotationCall.target

def context (count exponent trip : Nat) : Instrument.Context :=
  (ParametricRotationCertificate.context count exponent trip).called source.gadgets[0]
    [.var "e"] (.gen (.var "#i"))

def callTree (exponent trip : Nat) : GuardedTargetExecution.Action :=
  .seq (bodyTree exponent trip) .skip

def tree (count exponent : Nat) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence ((List.range count).map (callTree exponent))) .skip

noncomputable def sourceDerivation (count exponent : Nat) :
    SourceComposition.Derivation code target.mergedDecls source.gadgets 8
      (CheckedExecution.sourceContext (environment count exponent)) (source.progBody.getD .nop)
      [cursor count exponent] (DynamicPreparationMatch.spine (tree count exponent))
      [cursor count exponent] := by
  have steps (i : Nat) : SourceComposition.Derivation code [] source.gadgets 7
      (context count exponent i) (.ppmRot false [⟨.lit 0, .z, .q⟩] (.var "e") (.lit 5)
          (.lit 0) (.lit 2) (.lit 0) (.lit 4)) [cursor count exponent]
      [.atom (.rotation (request exponent i))] [cursor count exponent] := by
    have metadata : ExecutionMatch.RotationValid code (context count exponent i) false
        (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4) (request exponent i) := by
      simp [ExecutionMatch.RotationValid, BandRelocation.Relocated, context,
        ParametricRotationCertificate.context, source, ParametricRotationCall.source,
        FormalRV.Shor.Program.GateLang.idxVar, request,
        environment, CheckedExecution.sourceContext, Instrument.Context.index,
        Instrument.Context.called, Instrument.mapAt, ParametricRotationCertificate.code,
        ParametricRotationLoop.target, factorsCommute,
        nexpr_eval]
    have resolved : ExecutionMatch.groundSource code
        (cursor count exponent).matching.ports.addressing (context count exponent i)
        [⟨.lit 0, .z, .q⟩] = some (request exponent i).factors := by
      simp [ExecutionMatch.groundSource, ExecutionMatch.groundSourceFactor, request,
        ParametricRotationCertificate.code, ParametricRotationLoop.target, cursor,
        GuardedPreparationCursor.Cursor.matching, GuardedPreparationCursor.Cursor.ports,
        CheckedExecution.addressing, CheckedExecution.sourceContext, environment, context,
        ParametricRotationCertificate.context,
        FormalRV.Shor.Program.GateLang.idxVar, source, ParametricRotationCall.source,
        Instrument.Context.site, Instrument.Context.index, Instrument.Context.called,
        Instrument.mapAt,
        nexpr_eval, Except.toOption]
    exact .leaf (by trivial) (.cons (.ordinary (.rotation resolved metadata)) .nil)
  have calls (i : Nat) : SourceComposition.Derivation code [] source.gadgets 8
      (ParametricRotationCertificate.context count exponent i)
      (.call "rotate" [.var "e"] (.gen (.var "#i"))) [cursor count exponent]
      [.atom (.rotation (request exponent i))] [cursor count exponent] :=
    .call (gadget := source.gadgets[0]) rfl rfl (steps i)
  have loop := SourceComposition.Derivation.range
    (code := code) (decls := []) (gadgets := source.gadgets) (fuel := 8)
    (ctx := CheckedExecution.sourceContext (environment count exponent))
    (name := "i") (lo := .lit 0) (hi := .var "n")
    (body := .call "rotate" [.var "e"] (.gen (.var "#i")))
    (fun _ ↦ [cursor count exponent])
    (fun i ↦ [.atom (.rotation (request exponent i))]) (fun i _ ↦ by
      simpa only [ParametricRotationCertificate.context, Instrument.Context.index,
        nexpr_eval, Nat.zero_add] using! calls i)
  simpa only [tree, callTree, DynamicPreparationMatch.spine,
    ParametricExpansion.spine_sequence, bodyTree, List.append_nil, List.map_map,
    Instrument.Context.index, CheckedExecution.sourceContext, environment,
    nexpr_eval, Nat.sub_zero] using! loop

def calledContext (count exponent trip : Nat) : TargetExecution.Context :=
  { environment := { environment count exponent with vars :=
      [("e", exponent), ("rv_database", 0), ("rv_ancillabase", trip * 2),
       ("rv_logicalancillabase", 0), ("rv_synbase", 0), ("rv_recbase", trip * 4),
       ("i", trip)] ++ (environment count exponent).vars }
    frame := { physical := trip * 2, record := trip * 4 } }

def targetDerivation (count exponent : Nat) :
    TargetComposition.Derivation target.gadgets 256 8
      (CheckedExecution.targetContext (environment count exponent)) target.body.spine
      (tree count exponent) := by
  apply TargetComposition.Derivation.range (callTree exponent) ?_ .nil
  intro i hi
  apply TargetComposition.Derivation.call (gadget := target.gadgets[0])
    (inside := calledContext count exponent i) ?_ ?_ .nil
  · simp [calledContext, TargetExecution.called, target, ParametricRotationCall.target,
      CheckedExecution.targetContext, environment, Environment.eval,
      nexpr_eval, ValidationTraversal.hiddenScalarFormals] <;> rfl
  · apply TargetComposition.Derivation.primitive (.rotation _) ?_ .nil
    simp [calledContext, GuardedTargetExecution.atomic, TargetExecution.expand,
      TranslationValidation.readPrefix, CheckedExecution.targetContext, environment,
      Environment.eval, nexpr_eval,
      ValidationTraversal.offsetBand, FormalRV.QParamQEC.Syntax.Band.at,
      TargetExecution.Context.target, ValidationTraversal.CallFrame.target,
      ValidationTraversal.CallFrame.factor, groundTarget, groundFactor, bodyTree, request]
    rfl

#verify_clean sourceDerivation
#verify_clean targetDerivation

end FormalRV.CompilerExportTests.ParametricCallComposition
