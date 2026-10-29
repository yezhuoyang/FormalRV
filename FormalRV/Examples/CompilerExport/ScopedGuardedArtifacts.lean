import FormalRV.Examples.CompilerExport.ScopedNestedGuards
import FormalRV.Examples.CompilerExport.ArtifactFixtures

/-! Both saved guarded-preparation artifacts use the recursive scoped compiler. The
overwrite artifact preserves distinct active mappings despite equal reserved capacities. -/
namespace FormalRV.CompilerExportTests.ScopedGuardedArtifacts

open FormalRV.Compile
open ScopedCursorSequence (before context input)
open ScopedSequenceCorrect (environment)
open ScopedNestedGuards (cfg initial resources)
open TranslationValidation (Environment)

def saved (overwrite : Bool) : FormalRV.QParamQEC.Syntax.SourceFile :=
  if overwrite then FormalRV.CompilerArtifactTests.GuardedOverwrite.source
  else FormalRV.CompilerArtifactTests.GuardedPreparation.source

def target (overwrite : Bool) : FormalRV.QParamQEC.Syntax.File :=
  if overwrite then FormalRV.CompilerArtifactTests.GuardedOverwrite.target
  else FormalRV.CompilerArtifactTests.GuardedPreparation.target

def source (overwrite : Bool) := (saved overwrite).progBody.getD .nop

def compiled (overwrite : Bool) :=
  (ScopedControlLowering.lower cfg 1 before (source overwrite)).toOption.get
    (by cases overwrite <;> rfl)

theorem conditions (overwrite : Bool) (env : Environment) (offset : ProgramRelocation.Offsets) :
    (compiled overwrite).2.Conditions env offset 0 (target overwrite).mergedDecls := by
  cases overwrite
  · change ScopedMeasurementReplay.Conditions cfg env offset 0 _ _ ∧ True ∧ True ∧
      ScopedMeasurementReplay.Conditions cfg env offset 0 _ _
    exact ⟨⟨by decide, by decide, List.pairwise_singleton _ _⟩, trivial, trivial,
      ⟨by decide, by decide, List.pairwise_singleton _ _⟩⟩
  · change True ∧ ScopedMeasurementReplay.Conditions cfg env offset 0 _ _ ∧ True
    exact ⟨trivial, ⟨by decide, by decide, List.pairwise_singleton _ _⟩, trivial⟩

def outputs (overwrite : Bool) (env : Environment) (offset : ProgramRelocation.Offsets) :=
  (compiled overwrite).2.execute offset 0 env [input env offset]

noncomputable def replay (overwrite : Bool) (env : Environment)
    (offset : ProgramRelocation.Offsets) (fuel : Nat) :
    SourceComposition.Derivation cfg.code (target overwrite).mergedDecls (saved overwrite).gadgets
      fuel (context (environment env)) (source overwrite) [input (environment env) offset]
      (DynamicPreparationMatch.spine ((compiled overwrite).2.tree offset 0 (environment env)))
      (outputs overwrite (environment env) offset) :=
  (compiled overwrite).2.replay _ (by
    intro c member
    rcases List.mem_singleton.mp member with rfl
    exact initial _ _)
    (by
      intro c member
      rcases List.mem_singleton.mp member with rfl
      exact resources _ _)
    (ScopedAllocationContext.allocated_empty _ _ _)
    (by intro reservation member; simp [before] at member)
    (by decide) (by decide) (by decide) (by decide) (conditions overwrite _ _)

theorem active_overwrite (env : Environment) (offset : ProgramRelocation.Offsets) :
    (outputs true env offset).map (fun c ↦ c.addressing.ancilla 0) =
      [some ("LogicalAncilla", env.eval offset.logical + 1, 0),
        some ("LogicalAncilla", env.eval offset.logical, 0)] := rfl

theorem reserved_overwrite (env : Environment) (offset : ProgramRelocation.Offsets) :
    (outputs true env offset).map (fun c ↦ c.reserved) =
      [env.eval offset.logical + 2, env.eval offset.logical + 2] := rfl

theorem emitted (overwrite : Bool) (env : Environment) (offset : ProgramRelocation.Offsets)
    (budget fuel : Nat) (enough : (compiled overwrite).2.budget ≤ budget) :
    GuardedTargetExecution.expand (target overwrite).gadgets budget fuel
      (CheckedExecution.targetContext (environment env))
      ((compiled overwrite).1.instructions.map (ProgramRelocation.program offset 0)) =
        .ok ((compiled overwrite).2.tree offset 0 (environment env)) :=
  (compiled overwrite).2.expands offset 0 (environment env) (target overwrite).gadgets
    budget fuel enough

#verify_clean conditions
#verify_clean replay
#verify_clean active_overwrite
#verify_clean reserved_overwrite
#verify_clean emitted

end FormalRV.CompilerExportTests.ScopedGuardedArtifacts
