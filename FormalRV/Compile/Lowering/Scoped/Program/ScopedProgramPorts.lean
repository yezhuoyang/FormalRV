import FormalRV.Compile.Lowering.Scoped.Program.ScopedProgramRecords
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopPortHistory

/-!
# Exact active-port extensions of scoped program lowering

Accepted program lowering supplies exact active-port extensions, including retained loops. This module proves
the loop case `loop`, the whole program case `correct`, and `of_replay`, in which canonical replay identifies
the same output cursors as the existing record proof.
-/

namespace FormalRV.Compile.ScopedProgramPorts

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open FormalRV.QParamPPM
open ScopedLoopIterations (environment)
open ScopedProgramLowering (Lowered)

theorem loop (result : ScopedLoopLowering.Result cfg offset above depth serial caller gadgets
      binder lo hi source)
    (accepted : ScopedLoopLowering.lower cfg scope offset above depth serial caller gadgets
      binder lo hi source = some result)
    (env : Environment) (ctx : Instrument.Context)
    (sourceLo sourceHi : FormalRV.Shor.Program.GateLang.GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready env offset.logical above caller.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (checked : result.admit (⟨binder, lo, hi⟩ :: scope) decls = true)
    (hygiene : ScopedLoopEnvironment.check binder hi scope = true)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env)
    (inputs : List Cursor) (nonempty : inputs ≠ []) (returnDepth : Nat)
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx caller c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset caller c)
    (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (result.tree env)) after ∧
      ScopedPortHistory.Branches env offset.logical above caller.position.bindings.ports
        (result.after returnDepth).position.bindings.ports inputs after := by
  have entryContext := fun c member ↦
    result.initial_context_for env ctx c (valid c member) (floors c member)
  have lexical := ScopedLoopEnvironment.iteration env binder lo hi scope hygiene
    result.budget.logical.lowerFree held names
  have initialReady := result.initial_ready env (ScopedLoopLowering.lower_ledger result accepted)
    ready
  have iterationReady := PlacedLoopAdmission.iterations env binder lo offset.logical
    caller.position.bindings.next result.budget.logical.bound.upper above
    result.entry.position.bindings result.admission result.budget.logical.lowerFree
    result.budget.logical.initialFree result.budget.logical.bound.upper_free
    result.budget.logical.layout initialReady
  obtain ⟨cursors, origin, _, steps⟩ :=
    ScopedEffectLoopIterations.context_histories_placed_context result.lowered env ctx binder
      (env.eval lo) (env.eval hi - env.eval lo) offset above result.unused result.baseFree
      (fun i _ ↦ iterationReady i) result.fresh data positive rounds
      (fun i inside ↦ result.conditions checked (lexical i inside).1)
      (fun i inside ↦ (lexical i inside).2) (fun i inside ↦ result.budget.ordered env i inside)
      inputs nonempty (fun c member ↦ (entryContext c member).1)
      (fun c member ↦ (entryContext c member).2) (fuel := fuel)
  obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil inputs nonempty
  have replay := ScopedLoopSyntax.source_range_context result.lowered env ctx
    (valid input member).exact.scope.scalars (valid input member).exact.scope.arrays offset above
    binder sourceLo sourceHi lo hi loweredLo loweredHi gadgets fuel decls cursors
    (fun i inside ↦ (steps i inside).1)
  have ports := ScopedLoopPortHistory.returned
    (fun i ↦ environment env binder (env.eval lo) i) env result.entry result.body.after
    offset.logical above returnDepth lo hi cursors (fun i inside ↦ (steps i inside).2.2)
    caller.position.bindings.ports
  rw [origin] at replay ports
  exact ⟨_, replay, ports⟩

theorem correct (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before c)
    (ready : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env ctx output.after c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after c) ∧
      ScopedPortHistory.Branches env offset.logical above before.position.bindings.ports
        output.after.position.bindings.ports inputs after := by
  induction d generalizing inputs with
  | block body checked =>
      obtain ⟨after, replay, validAfter, floorsAfter, _, ports⟩ :=
        PlacedRecursiveHistory.correct_histories body env ctx inputs nonempty valid floors ready
          fresh data positive rounds
          (ScopedConditionAdmission.recursive_conditions body checked held) names
          (gadgets := gadgets) (fuel := fuel)
      exact ⟨after, replay, validAfter, floorsAfter, ports⟩
  | range result accepted indexedLo indexedHi checked hygiene =>
      obtain ⟨after, replay, _, returned⟩ :=
        ScopedLoopLowering.correct_scoped_context result accepted
        env ctx _ _ indexedLo indexedHi ready data positive rounds checked hygiene held names inputs
        nonempty depth (by omega) valid floors (ready.allocated fresh) (fuel := fuel)
      obtain ⟨generated, canonical, ports⟩ := loop result accepted env ctx _ _ indexedLo indexedHi
        ready data positive rounds checked hygiene held names inputs nonempty depth valid floors
        fuel
      have same : after = generated := Option.some.inj
        ((ScopedSparseReplay.producer_after replay nonempty).symm.trans
          (ScopedSparseReplay.producer_after canonical nonempty))
      exact ⟨after, replay, fun c member ↦ (returned c member).1,
        (fun c member ↦ (returned c member).2), same.symm ▸ ports⟩
  | seq left right ia ib =>
      obtain ⟨middle, leftReplay, leftValid, leftFloors, leftPorts⟩ :=
        ia inputs nonempty valid floors ready
      obtain ⟨after, rightReplay, rightValid, rightFloors, rightPorts⟩ :=
        ib middle (leftReplay.nonempty nonempty) leftValid leftFloors (left.ready env ready fresh)
      refine ⟨after, ?_, rightValid, rightFloors, leftPorts.trans rightPorts⟩
      simpa only [Lowered.tree, TargetContinuation.spine_attach, SourceComposition.expansion,
        SourceExecution.expandBody] using SparseReplay.Derivation.seq leftReplay rightReplay

theorem of_replay
    (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before c)
    (ready : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat)
    (replay : SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree env)) after) :
    ScopedPortHistory.Branches env offset.logical above before.position.bindings.ports
      output.after.position.bindings.ports inputs after := by
  obtain ⟨generated, canonical, _, _, ports⟩ := correct d env ctx inputs nonempty valid floors ready
    fresh data positive rounds held names fuel
  have same : after = generated := Option.some.inj
    ((ScopedSparseReplay.producer_after replay nonempty).symm.trans
      (ScopedSparseReplay.producer_after canonical nonempty))
  exact same.symm ▸ ports

#verify_clean loop
#verify_clean correct
#verify_clean of_replay

end FormalRV.Compile.ScopedProgramPorts
