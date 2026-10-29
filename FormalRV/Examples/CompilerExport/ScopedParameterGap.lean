import FormalRV.Compile.Lowering.Scoped.Choice.ScopedChoiceSyntax
import FormalRV.Examples.CompilerExport.ScopedOverwriteCorrect
import FormalRV.Examples.CompilerExport.ParameterGapFixture

/-! The complete saved parameter-gap source uses generated scoped arm and continuation
contexts. Source replay covers every parameter value and every relocation offset. -/
namespace FormalRV.CompilerExportTests.ScopedParameterGap

open FormalRV.Compile
open FormalRV.QParamPPM
open TranslationValidation (Environment)
open ScopedCursorSequence (before context input)
open ScopedSequenceCorrect (environment)

def cfg : LocalLowering.Config := { code := ParameterGapFixture.target.codes[0] }
def source := ParameterGapFixture.source.progBody.getD .nop
def parts := ((match source with
  | .app (.ite predicate first second) tail => some (predicate, first, second, tail)
  | _ => none)).get (by rfl)
def compiled := (ScopedChoiceLowering.lowerThen cfg 1 before parts.2.1 parts.2.2.1
  parts.2.2.2).toOption.get (by rfl)

theorem initial (env : Environment) (offset : ProgramRelocation.Offsets) :
    ScopedSparseReplay.Invariant cfg offset 0 env (context env) before (input env offset) :=
  ScopedSparseReplay.of_dense (ScopedOverwriteCorrect.initial env offset)
    (SparseReplay.Below.refl _)

theorem floors (env : Environment) (offset : ProgramRelocation.Offsets) :
    ScopedResourceContext.Invariant cfg (environment env) offset before
      (input (environment env) offset) := ScopedOverwriteCorrect.resources env offset

theorem conditions (env : Environment) (offset : ProgramRelocation.Offsets) :
    compiled.choice.Conditions env offset 0 ParameterGapFixture.target.mergedDecls :=
  ⟨trivial, trivial⟩

theorem tail_conditions (env : Environment) (offset : ProgramRelocation.Offsets) :
    compiled.tailProof.Conditions env offset 0 ParameterGapFixture.target.mergedDecls := by
  change True ∧ ScopedMeasurementReplay.Conditions cfg env offset 0 _ _
  exact ⟨trivial, by decide, by decide, List.pairwise_singleton _ _⟩

def tree (env : Environment) (offset : ProgramRelocation.Offsets) :=
  compiled.tree offset 0 (environment env)
    (parts.1.eval (context (environment env)).env (context (environment env)).aenv)

def candidate (env : Environment) (offset : ProgramRelocation.Offsets) :=
  SparseReplay.certifyAll cfg.code ParameterGapFixture.target.mergedDecls
    [input (environment env) offset]
    (SourceExecution.expand ParameterGapFixture.source.gadgets 0 (context (environment env)) source)
    (tree env offset)

theorem accepted (env : Environment) (offset : ProgramRelocation.Offsets) :
    (candidate env offset).isSome = true := by
  obtain ⟨after, replay, _, _⟩ := compiled.correct parts.1
    [input (environment env) offset] (by simp)
    (by
      intro c member
      rcases List.mem_singleton.mp member with rfl
      exact initial _ _)
    (by
      intro c member
      rcases List.mem_singleton.mp member with rfl
      exact floors _ _)
    (ScopedAllocationContext.allocated_empty _ _ _)
    (by intro reservation member; simp [before] at member)
    (by decide) (by decide) (by decide) (by decide)
    (conditions (environment env) offset) (tail_conditions (environment env) offset)
    (gadgets := ParameterGapFixture.source.gadgets) (fuel := 0)
  exact replay.accepted (by simp)

def certificate (env : Environment) (offset : ProgramRelocation.Offsets) :=
  (candidate env offset).get (accepted env offset)

def zero : ProgramRelocation.Offsets := ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩
def parameter (n : Nat) : Environment := { vars := [("n", n)] }

theorem selected_ports :
    ((certificate (parameter 0) zero).after.map (fun c ↦
      (c.reserved, c.addressing.ancilla 0, c.addressing.ancilla 1))) =
        [(3, some ("LogicalAncilla", 0, 0), some ("LogicalAncilla", 2, 0))] ∧
    ((certificate (parameter 1) zero).after.map (fun c ↦
      (c.reserved, c.addressing.ancilla 0, c.addressing.ancilla 1))) =
        [(3, some ("LogicalAncilla", 1, 0), some ("LogicalAncilla", 2, 0))] := ⟨rfl, rfl⟩

theorem cross_arm_read_refused :
    (ScopedChoiceLowering.lower cfg 1 before parts.2.1
      (.measP [⟨.lit 0, .z, .anc⟩] ⟨.lit 0, .c⟩)).isOk = false := rfl

theorem uncertain_return_refused :
    (ScopedControlLowering.lower cfg 1 compiled.choice.after
      (.frameP [⟨.lit 0, .x, .anc⟩])).isOk = false := rfl

def predicateIndex := (ProductionPredicate.lower parts.1).get (by rfl)

def retainedTree (env : Environment) (offset : ProgramRelocation.Offsets) :=
  ScopedChoiceSyntax.thenTree compiled offset 0 (environment env) "rv_g0" "rv_e0" predicateIndex

def retainedCandidate (env : Environment) (offset : ProgramRelocation.Offsets) :=
  SparseReplay.certifyAll cfg.code ParameterGapFixture.target.mergedDecls
    [input (environment env) offset]
    (SourceExecution.expand ParameterGapFixture.source.gadgets 0 (context (environment env)) source)
    (retainedTree env offset)

theorem retained_accepted (env : Environment) (offset : ProgramRelocation.Offsets)
    (freshYes : (env.vars.lookup "rv_g0").getD 0 = 0)
    (freshNo : (env.vars.lookup "rv_e0").getD 0 = 0) :
    (retainedCandidate env offset).isSome = true := by
  obtain ⟨after, replay, _, _⟩ := ScopedChoiceSyntax.correct_then (env := environment env)
    compiled parts.1
    "rv_g0" "rv_e0" predicateIndex rfl freshYes freshNo
    [input (environment env) offset] (by simp)
    (by
      intro c member
      rcases List.mem_singleton.mp member with rfl
      exact initial _ _)
    (by
      intro c member
      rcases List.mem_singleton.mp member with rfl
      exact floors _ _)
    (ScopedAllocationContext.allocated_empty _ _ _)
    (by intro reservation member; simp [before] at member)
    (by decide) (by decide) (by decide) (by decide)
    (conditions (environment env) offset) (tail_conditions (environment env) offset)
    (gadgets := ParameterGapFixture.source.gadgets) (fuel := 0)
  exact replay.accepted (by simp)

theorem every_parameter (n : Nat) (offset : ProgramRelocation.Offsets) :
    (retainedCandidate (parameter n) offset).isSome = true :=
  retained_accepted _ _ rfl rfl

def retainedCertificate (n : Nat) (offset : ProgramRelocation.Offsets) :=
  (retainedCandidate (parameter n) offset).get (every_parameter n offset)

theorem retained_cursors :
    (retainedCertificate 0 zero).after = (certificate (parameter 0) zero).after ∧
      (retainedCertificate 1 zero).after = (certificate (parameter 1) zero).after := ⟨rfl, rfl⟩

theorem emitted (env : Environment) (offset : ProgramRelocation.Offsets) (budget fuel : Nat)
    (enough : ScopedChoiceSyntax.thenBudget compiled ≤ budget) :
    GuardedTargetExecution.expand ParameterGapFixture.target.gadgets budget fuel
      (CheckedExecution.targetContext (environment env))
      (ProgramRelocation.program offset 0
        (ScopedChoiceSyntax.thenProgram compiled "rv_g0" "rv_e0" predicateIndex)).spine =
          .ok (retainedTree env offset) :=
  ScopedChoiceSyntax.then_expands compiled offset 0 (environment env)
    ParameterGapFixture.target.gadgets budget fuel "rv_g0" "rv_e0" predicateIndex enough

#verify_clean initial
#verify_clean floors
#verify_clean conditions
#verify_clean tail_conditions
#verify_clean accepted
#verify_clean certificate
#verify_clean selected_ports
#verify_clean cross_arm_read_refused
#verify_clean uncertain_return_refused
#verify_clean retained_accepted
#verify_clean every_parameter
#verify_clean retainedCertificate
#verify_clean retained_cursors
#verify_clean emitted

end FormalRV.CompilerExportTests.ScopedParameterGap
