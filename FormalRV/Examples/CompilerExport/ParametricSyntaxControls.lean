import FormalRV.Compile.FileCertificate.ParametricFileCoverage
import FormalRV.Examples.CompilerExport.ParametricRotationCertificate

/-! The actual OCaml loop fixture exercises the syntax-directed common-producer endpoint
for every trip count and exponent, including zero trips. -/
namespace FormalRV.CompilerExportTests.ParametricSyntaxControls

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation ParametricRotationCertificate
open FormalRV.Examples.CompilerExport
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

noncomputable def sourceDerivation (count exponent : Nat) :
    SourceComposition.Derivation code target.mergedDecls source.gadgets 8
      (CheckedExecution.sourceContext (environment count exponent)) (source.progBody.getD .nop)
      [cursor count exponent] (DynamicPreparationMatch.spine (tree count exponent))
      [cursor count exponent] := by
  have steps (i : Nat) : SourceComposition.Derivation code [] source.gadgets 8
      (context count exponent i) (.ppmRot false [⟨.lit 0, .z, .q⟩] (.var "e") (.lit 5)
          (.lit 0) (.lit 2) (.lit 0) (.lit 4)) [cursor count exponent]
      [.atom (.rotation (request exponent i))] [cursor count exponent] := by
    have metadata : ExecutionMatch.RotationValid code (context count exponent i) false
        (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4) (request exponent i) := by
      simp [ExecutionMatch.RotationValid, BandRelocation.Relocated, context, request,
        environment, CheckedExecution.sourceContext, Instrument.Context.index,
        ParametricRotationCertificate.code, ParametricRotationLoop.target, factorsCommute,
        nexpr_eval]
    have resolved : ExecutionMatch.groundSource code
        (cursor count exponent).matching.ports.addressing (context count exponent i)
        [⟨.lit 0, .z, .q⟩] = some (request exponent i).factors := by
      simp [ExecutionMatch.groundSource, ExecutionMatch.groundSourceFactor, request,
        ParametricRotationCertificate.code, ParametricRotationLoop.target, cursor,
        GuardedPreparationCursor.Cursor.matching, GuardedPreparationCursor.Cursor.ports,
        CheckedExecution.addressing, CheckedExecution.sourceContext, environment, context,
        Instrument.Context.site, Instrument.Context.index,
        nexpr_eval, Except.toOption]
    exact .leaf (by trivial) (.cons (.ordinary (.rotation resolved metadata)) .nil)
  have loop := SourceComposition.Derivation.range
    (code := code) (decls := []) (gadgets := source.gadgets) (fuel := 8)
    (ctx := CheckedExecution.sourceContext (environment count exponent))
    (name := "i") (lo := .lit 0) (hi := .var "n")
    (body := .ppmRot false [⟨.lit 0, .z, .q⟩] (.var "e") (.lit 5)
      (.lit 0) (.lit 2) (.lit 0) (.lit 4))
    (fun _ ↦ [cursor count exponent])
    (fun i ↦ [.atom (.rotation (request exponent i))]) (fun i _ ↦ by
      simpa only [context, Instrument.Context.index,
        nexpr_eval, Nat.zero_add] using! steps i)
  simpa only [tree, DynamicPreparationMatch.spine, ParametricExpansion.spine_sequence,
    bodyTree, List.append_nil, List.map_map, List.flatten_flatten,
    Instrument.Context.index, CheckedExecution.sourceContext, environment,
    nexpr_eval, Nat.sub_zero] using! loop

def targetDerivation (count exponent : Nat) :
    TargetComposition.Derivation target.gadgets 256 8
      (CheckedExecution.targetContext (environment count exponent)) target.body.spine
      (tree count exponent) := by
  apply TargetComposition.Derivation.range (bodyTree exponent) ?_ .nil
  intro i hi
  apply TargetComposition.Derivation.primitive (.rotation _) ?_ .nil
  simp [GuardedTargetExecution.atomic, TargetExecution.expand,
    TranslationValidation.readPrefix, CheckedExecution.targetContext, environment,
    Environment.eval, nexpr_eval,
    ValidationTraversal.offsetBand, FormalRV.QParamQEC.Syntax.Band.at,
    TargetExecution.Context.target, ValidationTraversal.CallFrame.target,
    ValidationTraversal.CallFrame.factor, groundTarget, groundFactor, bodyTree, request]
  rfl

theorem generated (count exponent : Nat) :
    (DynamicFileQuantum.certify source target (environment count exponent)
      rfl 9 1 1 place inventory 256 8 256).isOk = true := by
  have rank : CodeRankCertificate.Certificate code :=
    ⟨CodeRankControls.surface3Witness, CodeRankControls.surface3_accepts⟩
  apply ParametricFileCoverage.complete source target (environment count exponent)
    rfl 9 1 1 place inventory 256 8 256
    (code := code) (body := source.progBody.getD .nop)
    (tree := tree count exponent) (mapping := mapping)
  · rw [header]
    rfl
  · rfl
  · decide +kernel
  · exact rank.signed_consistent
  · exact rank.rank_correct
  · rfl
  · exact targetDerivation count exponent
  · exact sourceDerivation count exponent
  · exact scope count exponent
  · decide +kernel
  · exact actions count exponent
  · exact (show source.progQubits = some (.lit 1) from rfl)
  · change 0 + 1 ≤ 1
    decide +kernel
  · decide +kernel
  · change "LogicData" ≠ "LogicalAncilla"
    decide +kernel
  · exact canonical count exponent
  · change ∀ i, CursorLogicalLayout.resolve code 1 inventory
      (cursor 0 0).ports i.val = .ok (mapping i)
    decide +kernel
  · decide +kernel

#verify_clean generated
#verify_clean sourceDerivation
#verify_clean targetDerivation

end FormalRV.CompilerExportTests.ParametricSyntaxControls
