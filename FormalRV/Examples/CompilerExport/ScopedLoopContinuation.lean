import FormalRV.Compile.Lowering.Scoped.Placed.PlacedSparseReplay
import FormalRV.Examples.CompilerExport.ScopedLoopExit
import FormalRV.Examples.CompilerExport.LoopContinuationFixture

/-! An actual parsed loop followed by preparation and measurement. The loop reserves both
slots on every trip; its continuation starts after the entire reservation, including slots
unused on skipped guard branches. No imported-below-zero premise is needed. -/
namespace FormalRV.CompilerExportTests.ScopedLoopContinuation

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)
open ScopedLoopExit (returned environment)

def continuation : QParamPPMAST :=
  match LoopContinuationFixture.source.progBody with
  | some (.app _ rest) => rest
  | _ => .nop

theorem source_shape : LoopContinuationFixture.source.progBody.getD .nop =
    .app (GuardComposition.Loop.source.progBody.getD .nop) continuation := rfl

def candidate := ScopedSequenceRecords.lowerWithScope cfg [] 1 returned continuation

theorem accepted : candidate.toOption.isSome = true := by decide +kernel

def compiled := candidate.toOption.get accepted

theorem ready (env : Environment)
    (allocated : ScopedAllocationContext.Allocated env 0 0 returned.position.bindings) :
    PlacedAllocation.Ready env offset.logical 0 returned.position.bindings := by
  apply PlacedAllocation.root allocated
  intro r member
  change r ∈ [_] at member
  obtain rfl := List.mem_singleton.mp member
  exact Nat.zero_le _

theorem conditions (env : Environment) :
    compiled.2.Conditions env offset 0 LoopContinuationFixture.target.mergedDecls := by
  change True ∧ ScopedMeasurementReplay.Conditions cfg env offset 0 _ _
  refine ⟨trivial, by decide, by decide, ?_⟩
  simp [TranslationValidation.groundTarget, LogicalRelocation.target]

def tree (env : Environment) := TargetContinuation.attach
  (ScopedLoopSyntax.tree ScopedEffectIterations.compiled.2 env offset 0 "i" (.lit 0) (.var "n"))
  (compiled.2.tree offset 0 env)

theorem replay (env : Environment) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset 0 env
      (CheckedExecution.sourceContext env) empty c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset empty c)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code LoopContinuationFixture.target.mergedDecls inputs
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext env)
        (LoopContinuationFixture.source.progBody.getD .nop))
      (DynamicPreparationMatch.spine (tree env)) after ∧
      PlacedAllocation.Ready env offset.logical 0 compiled.1.after.position.bindings ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset 0 env
        (CheckedExecution.sourceContext env) compiled.1.after c) ∧
      ∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset compiled.1.after c := by
  obtain ⟨middle, first, allocated, returnedValid⟩ :=
    ScopedLoopExit.loop_replay env inputs nonempty valid floors names fuel
  obtain ⟨after, second, outputReady, outputValid, outputFloors⟩ :=
    PlacedSparseReplay.correct compiled.2 middle (first.nonempty nonempty)
      (fun c member ↦ (returnedValid c member).1)
      (fun c member ↦ (returnedValid c member).2) (ready env allocated)
      (by decide) (by decide) (by decide) (by decide) (conditions env)
      (gadgets := []) (fuel := fuel)
  refine ⟨after, ?_, outputReady, outputValid, outputFloors⟩
  rw [source_shape, tree, TargetContinuation.spine_attach]
  simpa only [SourceComposition.expansion, SourceExecution.expandBody] using!
    SparseReplay.Derivation.seq first second

theorem certified_from_empty (n fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code LoopContinuationFixture.target.mergedDecls [{}]
        (SourceExecution.expand [] fuel (CheckedExecution.sourceContext (environment n))
          (LoopContinuationFixture.source.progBody.getD .nop)) (tree (environment n)) =
            some certificate ∧
      PlacedAllocation.Ready (environment n) offset.logical 0 compiled.1.after.position.bindings ∧
      (∀ c ∈ certificate.after, ScopedSparseReplay.Invariant cfg offset 0 (environment n)
        (CheckedExecution.sourceContext (environment n)) compiled.1.after c) ∧
      ∀ c ∈ certificate.after,
        ScopedResourceContext.Invariant cfg (environment n) offset compiled.1.after c := by
  obtain ⟨after, derivation, outputReady, outputValid, outputFloors⟩ :=
    replay (environment n) [{}] (by simp)
      (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial n)
      (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial_floors n)
      (ScopedLoopExit.initial_names n) fuel
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after derivation (by simp))
  exact ⟨certificate, accepted, outputReady, ending.symm ▸ outputValid,
    ending.symm ▸ outputFloors⟩


def instructions :=
  [ScopedLoopSyntax.program ScopedEffectIterations.compiled.1.instructions offset 0
    "i" (.lit 0) (.var "n")] ++
    compiled.1.instructions.map (ProgramRelocation.program offset 0)

def budget := ScopedEffectIterations.compiled.2.budget + 2 + compiled.2.budget

theorem emitted (env : Environment) (gadgets) (targetBudget fuel : Nat)
    (enough : budget ≤ targetBudget) :
    GuardedTargetExecution.expand gadgets targetBudget fuel (CheckedExecution.targetContext env)
      instructions = .ok (tree env) := by
  have receipt := TargetContinuation.append
    (ScopedLoopSyntax.decoding ScopedEffectIterations.compiled.2 env offset 0 "i"
      (.lit 0) (.var "n") gadgets 0)
    (compiled.2.decoding offset 0 env gadgets 0)
  exact TargetFuel.expand_le gadgets _ _ enough (Nat.zero_le fuel) receipt.expands

theorem generated_positions : ScopedEffectIterations.normalized compiled.1.after =
    (SymbolicLoopAffine.normal (.add (.mul (.var "n") (.lit 3)) (.lit 3)),
      SymbolicLoopAffine.normal (.add (.mul (.var "n") (.lit 2)) (.lit 2)),
      .lit 0, SymbolicLoopAffine.normal (.add (.mul (.var "n") (.lit 2)) (.lit 1))) := by
  decide +kernel

theorem terminal_resources (env : Environment) :
    ScopedResourceWindows.bases env offset (ScopedResourceWindows.position compiled.1.after) =
      ⟨env.eval (.var "n") * 3 + 3, env.eval (.var "n") * 2 + 2, 0,
        env.eval (.var "n") * 2 + 1⟩ := by
  have physical := congrArg (fun p ↦ env.eval p.1) generated_positions
  have record := congrArg (fun p ↦ env.eval p.2.1) generated_positions
  have syndrome := congrArg (fun p ↦ env.eval p.2.2.1) generated_positions
  have logical := congrArg (fun p ↦ env.eval p.2.2.2) generated_positions
  simp only [ScopedEffectIterations.normalized, Environment.eval,
    SymbolicLoopAffine.normal_eval, nexpr_eval]
    at physical record syndrome logical
  simp only [ScopedResourceWindows.bases, ScopedResourceWindows.position,
    ScopedRecursiveContext.entry, offset, Environment.eval, nexpr_eval,
    Nat.zero_add, physical, record, syndrome, logical]

#verify_clean emitted
#verify_clean generated_positions
#verify_clean terminal_resources

#verify_clean source_shape
#verify_clean accepted
#verify_clean ready
#verify_clean conditions
#verify_clean replay
#verify_clean certified_from_empty

end FormalRV.CompilerExportTests.ScopedLoopContinuation
