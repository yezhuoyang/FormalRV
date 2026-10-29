import FormalRV.Compile.Lowering.Scoped.Sequence.ScopedSequenceReplay
import FormalRV.Examples.CompilerExport.ScopedCursorSequence
import FormalRV.Compile.Execution.Dynamic.DynamicReplayProducer

/-! The actual CCZ-port source supplies one accepted receipt for source replay, generated
contexts and emitted decoding. The saved OCaml target has an independent replay certificate. -/
namespace FormalRV.CompilerExportTests.ScopedSequenceCorrect

open FormalRV.Compile
open ScopedCursorSequence
open TranslationValidation (Environment)

def environment (env : Environment) : Environment :=
  { env with usedAncilla := [], usedRecord := [], usedSyndrome := [] }

theorem resources (env : Environment) (offset : ProgramRelocation.Offsets) :
    ScopedResourceContext.Invariant cfg (environment env) offset before
      (input (environment env) offset) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pair member
    change pair ∈ ([] : List (Nat × Nat)) at member
    simp at member
  · intro pair member; simp [environment] at member
  · intro pair member; simp [environment] at member
  · intro pair member; simp [environment] at member
  · intro serial equal
    have size := congrArg String.length equal
    simp [cfg, String.length_append] at size
    change 15 + serial.repr.length = 14 at size
    omega

theorem conditions (env : Environment) (offset : ProgramRelocation.Offsets) :
    compiled.2.Conditions env offset 0 CCZPort.target.mergedDecls := by
  change True ∧ ScopedMeasurementReplay.Conditions cfg env offset 0 _ _
  refine ⟨trivial, ?_, ?_, ?_⟩
  · decide
  · decide
  · change [_, _].Pairwise TranslationValidation.factorsCommute
    simp [TranslationValidation.factorsCommute, TranslationValidation.groundFactor,
      LogicalRelocation.factor]

noncomputable def replay (env : Environment) (offset : ProgramRelocation.Offsets) (fuel : Nat) :
    SourceComposition.Derivation cfg.code CCZPort.target.mergedDecls CCZPort.source.gadgets fuel
      (context (environment env)) source [input (environment env) offset]
      (DynamicPreparationMatch.spine (compiled.2.tree offset 0 (environment env)))
      [finalCursor (environment env) offset] :=
  compiled.2.replay _ (by
    intro c member
    rcases List.mem_singleton.mp member with rfl
    exact initial _ _)
    (by
      intro c member
      rcases List.mem_singleton.mp member with rfl
      exact resources _ _)
    (ScopedAllocationContext.allocated_empty _ _ _)
    (by intro reservation member; simp [before] at member)
    (by decide) (by decide) (by decide) (by decide) (conditions _ _)

theorem emitted (env : Environment) (offset : ProgramRelocation.Offsets) (budget fuel : Nat)
    (enough : compiled.2.budget ≤ budget) :
    GuardedTargetExecution.expand CCZPort.target.gadgets budget fuel
      (CheckedExecution.targetContext (environment env))
      (compiled.1.instructions.map (ProgramRelocation.program offset 0)) =
        .ok (compiled.2.tree offset 0 (environment env)) :=
  compiled.2.sufficient offset 0 (environment env) CCZPort.target.gadgets budget fuel enough

def exportedTree := (GuardedTargetExecution.expand CCZPort.target.gadgets 4 0
  (CheckedExecution.targetContext {}) CCZPort.target.body.spine).toOption.get (by rfl)

def exportedSource := SourceExecution.expand CCZPort.source.gadgets 0 (context {}) source

def checkedExport := DynamicReplayProducer.certifyAll cfg.code CCZPort.target.mergedDecls
  [input {} ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩] exportedSource exportedTree

theorem exported_accepted : checkedExport.isSome = true := by decide +kernel

def exportedReplay := checkedExport.get exported_accepted

theorem exported_cursor : exportedReplay.after =
    [finalCursor {} ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩] := by rfl

#verify_clean resources
#verify_clean conditions
#verify_clean replay
#verify_clean emitted
#verify_clean exported_accepted
#verify_clean exportedReplay
#verify_clean exported_cursor

end FormalRV.CompilerExportTests.ScopedSequenceCorrect
