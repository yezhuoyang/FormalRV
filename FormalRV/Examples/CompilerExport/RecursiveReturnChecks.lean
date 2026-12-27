import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveReturnHistory
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordSelector
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveCallReturn
import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Examples.CompilerExport.RecursivePortPreservationChecks

/-! Native recursive-return barriers use the effects of the actual parsed example.
Controls distinguish definite rewrites from guarded or unrelated writes. -/
namespace FormalRV.CompilerExportTests.RecursiveReturnChecks

open FormalRV.Compile FormalRV.QParamPPM
open RecursiveRecordSummary (Summary)
open RecursiveReturnHistory (summary)
open RecursivePortPreservationFixture (source)
open RecursivePortPreservationChecks (callSite)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

artifact_text_def sourceBytes from
  "compiler/test/fixtures/translation/RecursivePortPreservation.qppm"

theorem source_read : ArtifactRead.source sourceBytes = some source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars sourceBytes
  simp only [String.toList_ofList]
  rfl

def effects := SourceEffects.body (EffectInference.lookup (EffectInference.infer source.gadgets))
  callSite

theorem inferred_barrier : summary effects = .barrier [.c] := rfl

def row (reg : CReg) (slot lo : Nat) : Summary :=
  .leaf (.scalar ⟨reg, .lit slot, ⟨.lit lo, .lit (lo + 2)⟩, true⟩)

def returned : Summary := .seq (row .c 999 0) (summary effects)

def selected (reg : CReg) (slot : Nat) (s : Summary) :=
  (RecursiveRecordSelector.resolve [] reg (.lit slot) [] s).toOption.map
    (fun r ↦ r.1.map RecordBandNormalization.band)

theorem stale_blocked : selected .c 999 returned = none := by decide +kernel

theorem rewritten : selected .c 999 (.seq returned (row .c 999 8)) =
    some (some ⟨.lit 8, .lit 10⟩) := by decide +kernel

theorem unrelated_blocked : selected .c 999 (.seq returned (row .c 998 8)) = none := by
  decide +kernel

theorem guarded_blocked : selected .c 999 (.seq returned (.optional (row .c 999 8))) = none := by
  decide +kernel

theorem unaffected_namespace : selected .m 999 (.seq (row .m 999 4) returned) =
    some (some ⟨.lit 4, .lit 6⟩) := by decide +kernel

theorem empty_loop_preserves : selected .c 999
    (.seq (row .c 999 0) (.range "i" (.lit 2) (.lit 2) (summary effects))) =
    some (some ⟨.lit 0, .lit 2⟩) := by decide +kernel

theorem nonempty_loop_blocks : selected .c 999
    (.seq (row .c 999 0) (.range "i" (.lit 2) (.lit 3) (summary effects))) = none := by
  decide +kernel

theorem call_return_admitted :
    (RecursiveCallReturn.generate [("d", .sub (.var "n") (.lit 1))]
      .empty (.seq .empty (summary effects))).isSome = true := by decide +kernel

theorem any_index_blocked (env : TranslationValidation.Environment) (index : Nat) :
    RecursiveRecordSummary.read env .c index (summary effects) = .error () := by
  rw [inferred_barrier]
  simp [RecursiveRecordSummary.read]

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

/-- Uniform in the source call's parameter context and expansion depth. Replay is still a
premise: this theorem constructs its return history, not the whole recursive compiler. -/
theorem actual_return (env : TranslationValidation.Environment) (earlier : Summary)
    (d : SparseReplay.Derivation code decls before
      (SourceExecution.expand source.gadgets fuel ctx callSite) target after) :
    ∀ output ∈ after, ∃ input ∈ before,
      RecursiveRecordExtension.Extension env earlier (.seq earlier (.barrier [.c]))
        input.records output.records := by
  simpa only [← inferred_barrier, effects] using! RecursiveReturnHistory.inferred env earlier d

#verify_clean source_read
#verify_clean inferred_barrier
#verify_clean stale_blocked
#verify_clean rewritten
#verify_clean unrelated_blocked
#verify_clean guarded_blocked
#verify_clean unaffected_namespace
#verify_clean empty_loop_preserves
#verify_clean nonempty_loop_blocks
#verify_clean call_return_admitted
#verify_clean any_index_blocked
#verify_clean actual_return

end FormalRV.CompilerExportTests.RecursiveReturnChecks
