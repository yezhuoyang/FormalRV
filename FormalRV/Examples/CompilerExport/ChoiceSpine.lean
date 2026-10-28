import FormalRV.Compile.Lowering.Walk.Choice.ChoiceSpine
import FormalRV.Examples.CompilerExport.ChoiceRecordsSyntax

/-! The entire actual exported guarded-choice source enters one accepted compiler call.
The fixture supplies no intermediate contexts, predicate translation, target decoding or
write histories. This exercises the source-directed entry point around the retained choice. -/
namespace FormalRV.CompilerExportTests.ChoiceSpine

open FormalRV.Compile FormalRV.QParamPPM
open ChoiceRecordsFixture ChoiceRecords
open TranslationValidation (Environment)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def body := source.progBody.getD .nop
def fallback : Compile.ChoiceSpine.Result := ⟨{}, 0, .local ChoiceRecords.fallback⟩
def result := (Compile.ChoiceSpine.lower cfg {} 0 body).toOption.getD fallback

theorem lowered : Compile.ChoiceSpine.lower cfg {} 0 body = .ok result := rfl

theorem fresh (n : Nat) : Compile.ChoiceSpine.Fresh (environment n) := by
  intro serial
  have hy : Compile.ChoiceSpine.yesName serial ≠ "n" := by
    intro equal
    have size := congrArg String.length equal
    simp [Compile.ChoiceSpine.yesName, String.length_append] at size
    change 4 + serial.repr.length = 1 at size
    omega
  have hn : Compile.ChoiceSpine.noName serial ≠ "n" := by
    intro equal
    have size := congrArg String.length equal
    simp [Compile.ChoiceSpine.noName, String.length_append] at size
    change 4 + serial.repr.length = 1 at size
    omega
  simp [environment, List.lookup, beq_eq_false_iff_ne.mpr hy, beq_eq_false_iff_ne.mpr hn]

instance outputConditions (env : Environment) : (output : Compile.ChoiceSpine.Output) →
    Decidable (output.Conditions cfg env target.mergedDecls)
  | .local result => by
      dsimp [Compile.ChoiceSpine.Output.Conditions, LocalLowering.Result.Conditions]
      infer_instance
  | .choice serial guard result => by
      dsimp [Compile.ChoiceSpine.Output.Conditions, ChoiceLowering.Result.Conditions,
        LocalLowering.Result.Conditions]
      infer_instance
  | .seq first second =>
      letI := outputConditions env first
      letI := outputConditions env second
      show Decidable (first.Conditions cfg env target.mergedDecls ∧
        second.Conditions cfg env target.mergedDecls) from inferInstance

theorem conditions (n : Nat) : result.output.Conditions cfg (environment n) target.mergedDecls := by
  apply of_decide_eq_true
  change decide (result.output.Conditions cfg (environment 0) target.mergedDecls) = true
  decide +kernel

theorem constructed (n fuel : Nat) : ∃ after,
    SparseReplay.Derivation cfg.code target.mergedDecls [start n]
      (SourceExecution.expand source.gadgets fuel (context n) body)
      (DynamicPreparationMatch.spine (result.output.tree cfg (environment n))) after ∧
    (∀ c ∈ after,
      HierarchicalLowering.SparseInvariant cfg (environment n) (context n) result.after c) ∧
    ContextHistory.Branches (environment n) {} result.after [start n] after :=
  Compile.ChoiceSpine.correct cfg {} 0 body result lowered (environment n) (context n)
    target.mergedDecls source.gadgets fuel [start n] (by decide +kernel) (by decide +kernel)
    (conditions n) (fresh n) (by simp)
    (by intro c member; rcases List.mem_singleton.mp member with rfl; exact entry n)

theorem decoded (n fuel : Nat) : GuardedTargetExecution.expand target.gadgets result.output.budget
    fuel (LocalLowering.targetContext cfg (environment n)) (result.output.program cfg).spine =
      .ok (result.output.tree cfg (environment n)) :=
  (result.output.decoding cfg (environment n) target.gadgets fuel).expands

def generated := { target with body := result.output.program cfg }
def certified (n : Fin 3) := FileQuantum.certify source generated (environment n) rfl 7 1 5
  ChoiceRecordsQuantum.place ChoiceRecordsQuantum.inventory result.output.budget 8
    result.output.budget

theorem certified_accepted : ∀ n, (certified n).toOption.isSome = true := by decide +kernel

#verify_clean lowered
#verify_clean fresh
#verify_clean conditions
#verify_clean constructed
#verify_clean decoded
#verify_clean certified_accepted

end FormalRV.CompilerExportTests.ChoiceSpine
