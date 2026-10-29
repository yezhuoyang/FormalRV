import FormalRV.Examples.CompilerExport.ScopedSequenceCorrect
import FormalRV.Examples.CompilerExport.LocalSequenceFixture

/-! The saved parametric overwrite example exercises CCZ/Y port shadowing, both record
namespaces, measurement overwrites and conditional frames through the common sequence proof. -/
namespace FormalRV.CompilerExportTests.ScopedOverwriteCorrect

open FormalRV.Compile
open TranslationValidation (Environment)
open ScopedSequenceCorrect (environment)
open ScopedCursorSequence (before context input)

set_option maxRecDepth 10000

def cfg : LocalLowering.Config := { code := LocalSequenceFixture.target.codes[0] }
def source := LocalSequenceFixture.source.progBody.getD .nop
def compiled := (ScopedSequenceRecords.lower cfg 1 before source).toOption.get (by rfl)

theorem initial (env : Environment) (offset : ProgramRelocation.Offsets) :
    ScopedCursorContext.Invariant cfg offset 0 env (context env) before (input env offset) := by
  refine ⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordFamilies.Tracks.empty _ _, ?_, rfl, rfl⟩
  · funext name
    exact SourceScope.scalar_lookup _ _
  · intro wire
    exact congrArg some (Nat.zero_add wire).symm
  · change env.eval offset.logical + 0 = env.eval offset.logical
    omega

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
    compiled.2.Conditions env offset 0 LocalSequenceFixture.target.mergedDecls := by
  change True ∧ True ∧ ScopedMeasurementReplay.Conditions cfg env offset 0 _ _ ∧
    True ∧ ScopedMeasurementReplay.Conditions cfg env offset 0 _ _ ∧
      ScopedMeasurementReplay.Conditions cfg env offset 0 _ _ ∧ True
  refine ⟨trivial, trivial, ⟨by decide, by decide, ?_⟩, trivial,
    ⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩, trivial⟩
  · change [_, _, _].Pairwise TranslationValidation.factorsCommute
    simp [TranslationValidation.factorsCommute, TranslationValidation.groundFactor,
      LogicalRelocation.factor]
  · exact List.pairwise_singleton _ _
  · change [_, _, _].Pairwise TranslationValidation.factorsCommute
    simp [TranslationValidation.factorsCommute, TranslationValidation.groundFactor,
      LogicalRelocation.factor]

def finalCursor (env : Environment) (offset : ProgramRelocation.Offsets) :=
  compiled.2.execute offset 0 env (input env offset)

noncomputable def replay (env : Environment) (offset : ProgramRelocation.Offsets) (fuel : Nat) :
    SourceComposition.Derivation cfg.code LocalSequenceFixture.target.mergedDecls
      LocalSequenceFixture.source.gadgets fuel (context (environment env)) source
      [input (environment env) offset]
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

theorem final_records (env : Environment) (offset : ProgramRelocation.Offsets) :
    (finalCursor env offset).records.lookup .c 0 =
        some (env.eval offset.record + 4, env.eval offset.record + 6) ∧
      (finalCursor env offset).records.lookup .m 0 =
        some (env.eval offset.record + 2, env.eval offset.record + 4) := by
  constructor
  · change some (0 + (env.eval offset.record + 6) - 2, 0 + (env.eval offset.record + 6)) = _
    congr 2 <;> omega
  · change some (0 + (env.eval offset.record + 4) - 2, 0 + (env.eval offset.record + 4)) = _
    congr 2 <;> omega

theorem emitted (env : Environment) (offset : ProgramRelocation.Offsets) (budget fuel : Nat)
    (enough : compiled.2.budget ≤ budget) :
    GuardedTargetExecution.expand LocalSequenceFixture.target.gadgets budget fuel
      (CheckedExecution.targetContext (environment env))
      (compiled.1.instructions.map (ProgramRelocation.program offset 0)) =
        .ok (compiled.2.tree offset 0 (environment env)) :=
  compiled.2.sufficient offset 0 (environment env) LocalSequenceFixture.target.gadgets
    budget fuel enough

#verify_clean initial
#verify_clean resources
#verify_clean conditions
#verify_clean replay
#verify_clean final_records
#verify_clean emitted

end FormalRV.CompilerExportTests.ScopedOverwriteCorrect
