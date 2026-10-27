import FormalRV.Compile.Lowering.Scoped.Control.ScopedControlCorrect
import FormalRV.Examples.CompilerExport.ScopedOverwriteCorrect
import FormalRV.Examples.CompilerExport.EmbeddedScopeFixture

/-! The actual nested-embedding artifact uses the common recursive compiler. Its symbolic
data offset is restored before the continuation, and prepared ancillas escape correctly. -/
namespace FormalRV.CompilerExportTests.ScopedEmbeddedCorrect

open FormalRV.Compile
open ScopedCursorSequence (before context input)
open ScopedSequenceCorrect (environment)
open TranslationValidation (Environment)

def cfg : LocalLowering.Config := { code := EmbeddedScopeFixture.target.codes[0] }
def source := EmbeddedScopeFixture.source.progBody.getD .nop
def compiled := (ScopedControlLowering.lower cfg 1 before source).toOption.get (by rfl)

theorem initial (env : Environment) (offset : ProgramRelocation.Offsets) :
    ScopedCursorContext.Invariant cfg offset 0 env (context env) before (input env offset) :=
  ScopedOverwriteCorrect.initial env offset

theorem resources (env : Environment) (offset : ProgramRelocation.Offsets) :
    ScopedResourceContext.Invariant cfg (environment env) offset before
      (input (environment env) offset) := ScopedOverwriteCorrect.resources env offset

theorem conditions (env : Environment) (offset : ProgramRelocation.Offsets) :
    compiled.2.Conditions env offset 0 EmbeddedScopeFixture.target.mergedDecls := by
  change (True ∧ ScopedMeasurementReplay.Conditions
    ((cfg.embedded (.var "off")).embedded (.lit 1)) env offset 0 _ _ ∧ True) ∧
      ScopedMeasurementReplay.Conditions cfg env offset 0 _ _ ∧
        ScopedMeasurementReplay.Conditions cfg env offset 0 _ _
  exact ⟨⟨trivial, ⟨by decide, by decide, List.pairwise_singleton _ _⟩, trivial⟩,
    ⟨by decide, by decide, List.pairwise_singleton _ _⟩,
    ⟨by decide, by decide, List.pairwise_singleton _ _⟩⟩

def outputs (env : Environment) (offset : ProgramRelocation.Offsets) :=
  compiled.2.execute offset 0 env [input env offset]

noncomputable def replay (env : Environment) (offset : ProgramRelocation.Offsets) (fuel : Nat) :
    SourceComposition.Derivation cfg.code EmbeddedScopeFixture.target.mergedDecls
      EmbeddedScopeFixture.source.gadgets fuel (context (environment env)) source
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

theorem escaped_ancilla (env : Environment) (offset : ProgramRelocation.Offsets) :
    (outputs env offset).map (fun c ↦ c.addressing.ancilla 0) =
      [some ("LogicalAncilla", env.eval offset.logical, 0),
        some ("LogicalAncilla", env.eval offset.logical, 0)] := rfl

def measured (env : Environment) (offset : ProgramRelocation.Offsets) :=
  (GuardedTargetExecution.atoms (compiled.2.tree offset 0 env)).filterMap fun action ↦
    match action with
    | .measurement actual protocol =>
        some (TranslationValidation.groundTarget actual protocol.target)
    | _ => none

theorem data_placement (env : Environment) (offset : ProgramRelocation.Offsets) :
    measured env offset =
      [[("LogicData", env.eval (.var "off") + 1, 0, .z)],
        [("LogicData", 0, 0, .x)], [("LogicalAncilla", env.eval offset.logical, 0, .z)]] := by
  change ([[_], [_], [_]] : List (List TranslationValidation.GroundFactor)) = _
  simp [TranslationValidation.groundFactor, ValidationTraversal.CallFrame.factor,
    LogicalRelocation.factor, LocalLowering.Config.embedded, cfg, Environment.eval,
    nexpr_eval]
  change ((_ / 1 = _ ∧ _ % 1 = 0) ∧ 0 = 0)
  simp [Nat.mod_one]


theorem emitted (env : Environment) (offset : ProgramRelocation.Offsets) (budget fuel : Nat)
    (enough : compiled.2.budget ≤ budget) :
    GuardedTargetExecution.expand EmbeddedScopeFixture.target.gadgets budget fuel
      (RelocatedSurgerySyntax.context (environment env))
      (compiled.1.instructions.map (ProgramRelocation.program offset 0)) =
        .ok (compiled.2.tree offset 0 (environment env)) :=
  compiled.2.expands offset 0 (environment env) EmbeddedScopeFixture.target.gadgets
    budget fuel enough

#verify_clean initial
#verify_clean resources
#verify_clean conditions
#verify_clean replay
#verify_clean contexts
#verify_clean escaped_ancilla
#verify_clean data_placement
#verify_clean emitted

end FormalRV.CompilerExportTests.ScopedEmbeddedCorrect
