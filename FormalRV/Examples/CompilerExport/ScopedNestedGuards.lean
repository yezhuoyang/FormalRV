import FormalRV.Compile.Lowering.Scoped.Control.ScopedControlCorrect
import FormalRV.Examples.CompilerExport.ScopedOverwriteCorrect
import FormalRV.Examples.CompilerExport.NestedRuntimeGuardsFixture

/-! A fresh OCaml example with nested guards, partial CCZ overwrites and a post-guard
measurement uses the common recursive receipt, uniformly over parameters and relocation. -/
namespace FormalRV.CompilerExportTests.ScopedNestedGuards

open FormalRV.Compile
open TranslationValidation (Environment)
open ScopedCursorSequence (before context input)
open ScopedSequenceCorrect (environment)

set_option maxRecDepth 10000

def cfg : LocalLowering.Config := { code := NestedRuntimeGuardsFixture.target.codes[0] }
def source := NestedRuntimeGuardsFixture.source.progBody.getD .nop
def compiled := (ScopedControlLowering.lower cfg 1 before source).toOption.get (by rfl)

theorem initial (env : Environment) (offset : ProgramRelocation.Offsets) :
    ScopedCursorContext.Invariant cfg offset 0 env (context env) before (input env offset) :=
  ScopedOverwriteCorrect.initial env offset

theorem resources (env : Environment) (offset : ProgramRelocation.Offsets) :
    ScopedResourceContext.Invariant cfg (environment env) offset before
      (input (environment env) offset) := ScopedOverwriteCorrect.resources env offset

theorem conditions (env : Environment) (offset : ProgramRelocation.Offsets) :
    compiled.2.Conditions env offset 0 NestedRuntimeGuardsFixture.target.mergedDecls := by
  change True ∧ ScopedMeasurementReplay.Conditions cfg env offset 0 _ _ ∧
    (True ∧ ScopedMeasurementReplay.Conditions cfg env offset 0 _ _ ∧
      (True ∧ ScopedMeasurementReplay.Conditions cfg env offset 0 _ _)) ∧
        True ∧ True ∧ ScopedMeasurementReplay.Conditions cfg env offset 0 _ _
  refine ⟨trivial, ⟨by decide, by decide, ?_⟩,
    ⟨trivial, ⟨by decide, by decide, ?_⟩, trivial, ⟨by decide, by decide, ?_⟩⟩,
      trivial, trivial, ⟨by decide, by decide, ?_⟩⟩
  all_goals exact List.pairwise_singleton _ _

def outputs (env : Environment) (offset : ProgramRelocation.Offsets) :=
  compiled.2.execute offset 0 env [input env offset]

noncomputable def replay (env : Environment) (offset : ProgramRelocation.Offsets) (fuel : Nat) :
    SourceComposition.Derivation cfg.code NestedRuntimeGuardsFixture.target.mergedDecls
      NestedRuntimeGuardsFixture.source.gadgets fuel (context (environment env)) source
      [input (environment env) offset]
      (DynamicPreparationMatch.spine (compiled.2.tree offset 0 (environment env)))
      (outputs (environment env) offset) :=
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

theorem contexts (env : Environment) (offset : ProgramRelocation.Offsets) :
    ∀ c ∈ outputs env offset,
      ScopedCursorContext.Invariant cfg offset 0 env (context env) compiled.1.after c :=
  compiled.2.contexts _ (by
    intro c member
    rcases List.mem_singleton.mp member with rfl
    exact initial _ _) (by decide) (by decide)

theorem three_branches (env : Environment) (offset : ProgramRelocation.Offsets) :
    (outputs env offset).length = 3 := rfl

theorem reserved (env : Environment) (offset : ProgramRelocation.Offsets)
    (c) (member : c ∈ outputs env offset) : c.reserved = env.eval offset.logical + 6 := by
  have final := (contexts env offset c member).reserved
  change env.eval offset.logical + 6 = c.reserved at final
  exact final.symm

theorem emitted (env : Environment) (offset : ProgramRelocation.Offsets) (budget fuel : Nat)
    (enough : compiled.2.budget ≤ budget) :
    GuardedTargetExecution.expand NestedRuntimeGuardsFixture.target.gadgets budget fuel
      (CheckedExecution.targetContext (environment env))
      (compiled.1.instructions.map (ProgramRelocation.program offset 0)) =
        .ok (compiled.2.tree offset 0 (environment env)) :=
  compiled.2.expands offset 0 (environment env) NestedRuntimeGuardsFixture.target.gadgets
    budget fuel enough

def exportedTree := (GuardedTargetExecution.expand NestedRuntimeGuardsFixture.target.gadgets 32 0
  (CheckedExecution.targetContext {}) NestedRuntimeGuardsFixture.target.body.spine).toOption.get
    (by rfl)

def checkedExport := DynamicReplayProducer.certifyAll cfg.code
  NestedRuntimeGuardsFixture.target.mergedDecls [input {} ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩]
  (SourceExecution.expand NestedRuntimeGuardsFixture.source.gadgets 0 (context {}) source)
  exportedTree

theorem exported_accepted : checkedExport.isSome = true := by decide +kernel

def exportedReplay := checkedExport.get exported_accepted

theorem exported_cursors : exportedReplay.after =
    outputs {} ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩ := rfl

theorem uncertain_port_refused :
    (ScopedControlLowering.lower cfg 1 before
      (.app source (.frameP [⟨.add (.var "i") (.lit 1), .x, .anc⟩]))).isOk = false := rfl

theorem uncertain_record_refused :
    (ScopedControlLowering.lower cfg 1 before
      (.app source (.cond ⟨.lit 2, .c⟩ (.frameP [⟨.lit 0, .x, .q⟩])))).isOk = false := rfl

#verify_clean initial
#verify_clean resources
#verify_clean conditions
#verify_clean replay
#verify_clean contexts
#verify_clean three_branches
#verify_clean reserved
#verify_clean emitted
#verify_clean exported_accepted
#verify_clean exportedReplay
#verify_clean exported_cursors
#verify_clean uncertain_port_refused
#verify_clean uncertain_record_refused

end FormalRV.CompilerExportTests.ScopedNestedGuards
