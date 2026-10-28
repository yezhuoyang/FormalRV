import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopLowering
import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveRecordSummary

/-!
# Recursive record summaries of retained loops

This module gives recursive record summaries for the actual accepted retained-loop producer (`summary`,
`execution`, `execution_context`). Initial readiness, iteration conditions, resource ordering and exact
histories are derived from the same checked lowering result. The summary records execution relative to an
actual input cursor, so it composes without inventing or supplying a measurement history.
-/

namespace FormalRV.Compile.ScopedLoopRecursiveRecords

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedLoopLowering (Result)
open ScopedLoopIterations (environment context)
open RecursiveRecordHistory (Execution)

def summary (result : Result cfg offset above depth serial caller gadgets binder lo hi source) :
    RecursiveRecordSummary.Summary :=
  .range binder lo hi
    (ScopedRecursiveRecordSummary.summary offset above result.entry result.body.after)

theorem execution_context
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (accepted : ScopedLoopLowering.lower cfg scope offset above depth serial caller gadgets
      binder lo hi source = some result)
    (env : Environment) (ctx : FormalRV.QParamPPM.Instrument.Context) (sourceLo sourceHi :
      FormalRV.Shor.Program.GateLang.GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready env offset.logical above caller.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (checked : result.admit (⟨binder, lo, hi⟩ :: scope) decls = true)
    (hygiene : ScopedLoopEnvironment.check binder hi scope = true)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env)
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      ctx caller c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset caller c) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx
        (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (result.tree env)) after ∧
      ∀ final ∈ after, ∃ initial ∈ inputs,
        Execution env (summary result) initial.records final.records := by
  have entryReady := result.initial_ready env
    (ScopedLoopLowering.lower_ledger result accepted) ready
  have iterationsReady (i : Nat) := PlacedLoopAdmission.iterations env binder lo offset.logical
    caller.position.bindings.next result.budget.logical.bound.upper above
    result.entry.position.bindings result.admission result.budget.logical.lowerFree
    result.budget.logical.initialFree result.budget.logical.bound.upper_free
    result.budget.logical.layout entryReady i
  have entryContext := fun c member ↦
    result.initial_context_for env ctx c (valid c member) (floors c member)
  have lexical := ScopedLoopEnvironment.iteration env binder lo hi scope hygiene
    result.budget.logical.lowerFree held names
  obtain ⟨cursors, origin, _, steps⟩ := ScopedEffectLoopIterations.context_histories_placed_context
    result.lowered env ctx binder (env.eval lo) (env.eval hi - env.eval lo) offset above
    result.unused result.baseFree (fun i _ ↦ iterationsReady i) result.fresh data positive rounds
    (fun i inside ↦ result.conditions checked (lexical i inside).1)
    (fun i inside ↦ (lexical i inside).2) (fun i inside ↦ result.budget.ordered env i inside)
    inputs nonempty (fun c member ↦ (entryContext c member).1)
    (fun c member ↦ (entryContext c member).2) (fuel := fuel)
  obtain ⟨input, inputMember⟩ := List.exists_mem_of_ne_nil inputs nonempty
  have callerScope := (valid input inputMember).exact.scope
  have replay := ScopedLoopSyntax.source_range_context result.lowered env ctx
    callerScope.scalars callerScope.arrays offset above binder
    sourceLo sourceHi lo hi loweredLo loweredHi gadgets fuel decls cursors
    (fun i inside ↦ (steps i inside).1)
  rw [origin] at replay
  refine ⟨cursors (env.eval hi - env.eval lo), replay, ?_⟩
  intro final member
  obtain ⟨newer, shape⟩ := result.lowered.records
  obtain ⟨nodes, initial, last, transitions⟩ := RecursiveRecordHistory.path
    (fun i ↦ environment env binder (env.eval lo) i)
    (fun _ ↦ ScopedRecursiveRecordSummary.summary offset above result.entry result.body.after)
    cursors (env.eval hi - env.eval lo) (by
      intro i inside output present
      obtain ⟨input, earlier, delta⟩ := (steps i inside).2.1 output present
      exact ⟨input, earlier, ScopedRecursiveRecordSummary.delta delta shape⟩) final member
  have executed := Execution.range env binder lo hi
    (ScopedRecursiveRecordSummary.summary offset above result.entry result.body.after)
    (fun i ↦ (nodes i).records) transitions
  dsimp only at executed
  rw [last] at executed
  exact ⟨nodes 0, by simpa only [origin] using initial, executed⟩

theorem execution
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (accepted : ScopedLoopLowering.lower cfg scope offset above depth serial caller gadgets
      binder lo hi source = some result)
    (env : Environment) (sourceLo sourceHi : FormalRV.Shor.Program.GateLang.GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready env offset.logical above caller.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (checked : result.admit (⟨binder, lo, hi⟩ :: scope) decls = true)
    (hygiene : ScopedLoopEnvironment.check binder hi scope = true)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env)
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      (CheckedExecution.sourceContext env) caller c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset caller c) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (result.tree env)) after ∧
      ∀ final ∈ after, ∃ initial ∈ inputs,
        Execution env (summary result) initial.records final.records := by
  exact execution_context result accepted env (CheckedExecution.sourceContext env) sourceLo
    sourceHi loweredLo loweredHi ready data positive rounds checked hygiene held names inputs
    nonempty valid floors

#verify_clean execution_context
#verify_clean execution

end FormalRV.Compile.ScopedLoopRecursiveRecords
