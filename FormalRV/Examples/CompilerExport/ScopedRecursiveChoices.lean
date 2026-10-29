import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveCorrect
import FormalRV.Examples.CompilerExport.ScopedOverwriteCorrect
import FormalRV.Examples.CompilerExport.ChoiceSpine
import FormalRV.Examples.CompilerExport.NestedChoiceFixture
import FormalRV.Examples.CompilerExport.GuardNestedChoiceFixture
import FormalRV.Examples.CompilerExport.NestedEmbeddingFixture

/-! Actual nested-choice, enclosing-guard and embedding artifacts exercise the recursive
scoped compiler. Replay and relocated decoding are uniform in parameters, offsets and fuel. -/
namespace FormalRV.CompilerExportTests.ScopedRecursiveChoices

open FormalRV.Compile
open TranslationValidation (Environment)
open ScopedCursorSequence (before context input)
open ScopedSequenceCorrect (environment)

set_option maxRecDepth 10000

inductive Variant where
  | plain | guarded | embedded
  deriving DecidableEq

def sourceFile : Variant → FormalRV.QParamQEC.Syntax.SourceFile
  | .plain => NestedChoiceFixture.source
  | .guarded => GuardNestedChoiceFixture.source
  | .embedded => NestedEmbeddingFixture.source

def targetFile : Variant → FormalRV.QParamQEC.Syntax.File
  | .plain => NestedChoiceFixture.target
  | .guarded => GuardNestedChoiceFixture.target
  | .embedded => NestedEmbeddingFixture.target

def cfg := ScopedOverwriteCorrect.cfg
def source (which : Variant) := (sourceFile which).progBody.getD .nop
def compiled (which : Variant) :=
  (ScopedRecursiveLowering.lower cfg 1 0 before (source which)).toOption.get
    (by cases which <;> rfl)

theorem initial (env : Environment) (offset : ProgramRelocation.Offsets) :
    ScopedSparseReplay.Invariant cfg offset 0 env (context env) before (input env offset) :=
  ScopedSparseReplay.of_dense (ScopedOverwriteCorrect.initial env offset)
    (SparseReplay.Below.refl _)

theorem floors (env : Environment) (offset : ProgramRelocation.Offsets) :
    ScopedResourceContext.Invariant cfg (environment env) offset before
      (input (environment env) offset) := ScopedOverwriteCorrect.resources env offset

theorem conditions (which : Variant) (env : Environment) (offset : ProgramRelocation.Offsets) :
    (compiled which).2.Conditions env offset 0 (targetFile which).mergedDecls := by
  cases which <;>
    repeat' first | exact True.intro | exact List.pairwise_singleton _ _ | decide | constructor

theorem constructed (which : Variant) (env : Environment) (offset : ProgramRelocation.Offsets)
    (fuel : Nat) (names : FormalRV.Compile.ChoiceSpine.Fresh env) :
    ∃ after, SparseReplay.Derivation cfg.code (targetFile which).mergedDecls
      [input (environment env) offset]
      (SourceExecution.expand (sourceFile which).gadgets fuel (context (environment env))
        (source which))
      (DynamicPreparationMatch.spine ((compiled which).2.tree offset 0 (environment env))) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset 0 (environment env)
        (context (environment env)) (compiled which).1.after c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg (environment env) offset
        (compiled which).1.after c) := by
  exact (compiled which).2.correct (environment env) (context (environment env))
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
    (by decide) (by decide) (by decide) (by decide) (conditions _ _ _) names

def candidate (which : Variant) (env : Environment) (offset : ProgramRelocation.Offsets)
    (fuel : Nat) :=
  SparseReplay.certifyAll cfg.code (targetFile which).mergedDecls [input (environment env) offset]
    (SourceExecution.expand (sourceFile which).gadgets fuel (context (environment env))
      (source which)) ((compiled which).2.tree offset 0 (environment env))

theorem accepted (which : Variant) (env : Environment) (offset : ProgramRelocation.Offsets)
    (fuel : Nat) (names : FormalRV.Compile.ChoiceSpine.Fresh env) :
    (candidate which env offset fuel).isSome = true := by
  obtain ⟨after, replay, _, _⟩ := constructed which env offset fuel names
  exact replay.accepted (by simp)

theorem every_parameter (which : Variant) (n fuel : Nat) (offset : ProgramRelocation.Offsets) :
    (candidate which (ChoiceRecords.environment n) offset fuel).isSome = true :=
  accepted which _ offset fuel (ChoiceSpine.fresh n)

def certificate (which : Variant) (n fuel : Nat) (offset : ProgramRelocation.Offsets) :=
  (candidate which (ChoiceRecords.environment n) offset fuel).get
    (every_parameter which n fuel offset)

theorem emitted (which : Variant) (env : Environment) (offset : ProgramRelocation.Offsets)
    (budget fuel : Nat) (enough : (compiled which).2.budget ≤ budget) :
    GuardedTargetExecution.expand (targetFile which).gadgets budget fuel
      (CheckedExecution.targetContext (environment env))
      ((compiled which).1.instructions.map (ProgramRelocation.program offset 0)) =
        .ok ((compiled which).2.tree offset 0 (environment env)) :=
  (compiled which).2.expands offset 0 (environment env)
    (targetFile which).gadgets budget fuel enough

def zero : ProgramRelocation.Offsets := ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩

theorem names (which : Variant) : (compiled which).1.nextName = 2 := by cases which <;> rfl

theorem reservations (which : Variant) (n : Fin 3) :
    ((certificate which n.val 0 zero).after.map (fun c ↦ c.reserved)) =
      List.replicate (if which = .guarded then 3 else 2) 7 := by
  cases which <;> fin_cases n <;> rfl

theorem continuation_port (which : Variant) (n : Fin 3) :
    ((certificate which n.val 0 zero).after.map (fun c ↦ c.addressing.ancilla 4)) =
      List.replicate (if which = .guarded then 3 else 2) (some ("LogicalAncilla", 6, 0)) := by
  cases which <;> fin_cases n <;> rfl

def exportedTree (which : Variant) (n : Fin 3) :=
  (GuardedTargetExecution.expand (targetFile which).gadgets 64 0
    (CheckedExecution.targetContext (ChoiceRecords.environment n.val))
    (targetFile which).body.spine).toOption.get (by cases which <;> fin_cases n <;> rfl)

def exportedCandidate (which : Variant) (n : Fin 3) :=
  SparseReplay.certifyAll cfg.code (targetFile which).mergedDecls
    [input (ChoiceRecords.environment n.val) zero]
    (SourceExecution.expand (sourceFile which).gadgets 0 (context (ChoiceRecords.environment n.val))
      (source which)) (exportedTree which n)

theorem exported_accepted (which : Variant) (n : Fin 3) :
    (exportedCandidate which n).isSome = true := by
  cases which <;> fin_cases n <;> decide +kernel

def exportedCertificate (which : Variant) (n : Fin 3) :=
  (exportedCandidate which n).get (exported_accepted which n)

set_option maxHeartbeats 2000000 in
theorem exported_cursors (which : Variant) (n : Fin 3) :
    (exportedCertificate which n).after = (certificate which n.val 0 zero).after := by
  cases which <;> fin_cases n <;> rfl

theorem uncertain_port_refused (which : Variant) :
    (ScopedRecursiveLowering.lower cfg 1 (compiled which).1.nextName (compiled which).1.after
      (.frameP [⟨.lit 1, .x, .anc⟩])).isOk = false := by cases which <;> rfl

theorem uncertain_record_refused (which : Variant) :
    (ScopedRecursiveLowering.lower cfg 1 (compiled which).1.nextName (compiled which).1.after
      (.cond ⟨.lit 1, .c⟩ (.frameP [⟨.lit 0, .x, .q⟩]))).isOk = false := by
  cases which <;> rfl

#verify_clean initial
#verify_clean floors
#verify_clean conditions
#verify_clean constructed
#verify_clean accepted
#verify_clean every_parameter
#verify_clean certificate
#verify_clean emitted
#verify_clean names
#verify_clean reservations
#verify_clean continuation_port
#verify_clean exported_accepted
#verify_clean exportedCertificate
#verify_clean exported_cursors
#verify_clean uncertain_port_refused
#verify_clean uncertain_record_refused

end FormalRV.CompilerExportTests.ScopedRecursiveChoices
