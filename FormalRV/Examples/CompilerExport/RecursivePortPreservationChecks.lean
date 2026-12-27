import FormalRV.Examples.CompilerExport.RecursivePortPreservationFixture
import FormalRV.Compile.Lowering.Walk.Effect.EffectPortReturn
import FormalRV.Compile.Lowering.Walk.PortPreparation
import FormalRV.Compile.Artifact.ArtifactText

/-! The production compiler formerly rejected this recursive measurement-only call because
its stub invalidated a caller's T port. Check the inferred effect and actual emitted operand;
the return theorem applies to every finite call derivation, not just witness n=2. -/
namespace FormalRV.CompilerExportTests.RecursivePortPreservationChecks

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax
open TranslationValidation
open RecursivePortPreservationFixture (source target)

def callSite : QParamPPMAST := match source.progBody with
  | some (.app _ (.app call _)) => call
  | _ => .nop

def imports : List SymbolicPorts.Export := [.prepared (.lit 7) (.lit 0)]

def initial : GuardedPreparationCursor.Cursor :=
  ({} : GuardedPreparationCursor.Cursor).prepare true .tState 7

def measured : Protocol := ((readPrefix (target.body.spine.drop 3)).get (by decide +kernel)).1

theorem call_effect :
    SourceEffects.body (EffectInference.lookup (EffectInference.infer source.gadgets)) callSite =
      ⟨false, true, false⟩ := by decide +kernel

theorem return_lookup : SymbolicPorts.resolve (.lit 7)
    (EffectPortReturn.returned
      (SourceEffects.body (EffectInference.lookup (EffectInference.infer source.gadgets)) callSite)
      imports) = .ok (.lit 0) := by decide +kernel

theorem old_barrier_rejects :
    SymbolicPorts.resolve (.lit 7) (.barrier none :: imports) = .error () := rfl

theorem emitted_operand : measured.target = [⟨"LogicalAncilla", .lit 0, .lit 0, .x, 0⟩] := rfl

theorem initial_tracked (env : Environment) :
    SymbolicPorts.Tracks env "LogicalAncilla" imports initial.addressing.ancilla := by
  simpa [imports, initial, PortPreparation.exports, PreparationExecution.arity] using!
    PortPreparation.prepare env ({} : GuardedPreparationCursor.Cursor) []
      (SymbolicPorts.Tracks.empty _ _ _) true true (.lit 7) (.lit 0) .tState
      (fun _ ↦ rfl) rfl

variable {code : CodeBlock}

theorem preserved_after_call
    (d : SourceComposition.Derivation code decls source.gadgets fuel ctx callSite
      [initial] execution after) (env : Environment) :
    ∀ c ∈ after, c.addressing.ancilla 7 = some ("LogicalAncilla", 0, 0) := by
  apply EffectPortReturn.inferred_lookup d env "LogicalAncilla" imports
    (index := .lit 7) (patch := .lit 0) ?_ return_lookup
  intro c member
  have same : c = initial := by simpa using! member
  subst c
  exact initial_tracked env

artifact_string_def sourceText from
  "compiler/test/fixtures/translation/RecursivePortPreservation.qppm"

theorem source_fresh : sourceText = RecursivePortPreservationFixture.sourceText := rfl

#verify_clean call_effect
#verify_clean return_lookup
#verify_clean old_barrier_rejects
#verify_clean emitted_operand
#verify_clean initial_tracked
#verify_clean preserved_after_call
#verify_clean source_fresh

end FormalRV.CompilerExportTests.RecursivePortPreservationChecks
