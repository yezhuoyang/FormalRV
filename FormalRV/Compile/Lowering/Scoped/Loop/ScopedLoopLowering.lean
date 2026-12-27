import FormalRV.Compile.Lowering.Scoped.EffectLoop.ScopedEffectLoopExit
import FormalRV.Compile.Lowering.Scoped.ScopedConditionAdmission
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopEnvironment

/-!
# Retained loop bodies at generated resource positions

This module constructs a retained loop body at generated resource positions: `lower` produces a `Result`,
where a probe proposes pitches (`suggest`, `place`) and the second lowering is checked against the exact
increment and budget certificates. Only that checked second receipt supplies emitted syntax and replay
(`Result.program`, `Result.tree`, `Result.decoding`), and no probe semantics are assumed. `Result.correct`,
`Result.correct_admitted`, `correct_lowered`, `correct_scoped` and `correct_scoped_context` give the loop's
correctness.
-/

namespace FormalRV.Compile.ScopedLoopLowering

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open ScopedSequenceRecords (State)
open ScopedResourceWindows (position)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectLoopIterations (start)
open LoopBinderContext (environment context)

def zeroPosition (caller : State) : State :=
  ⟨⟨{ caller.position.bindings with next := .lit 0 }, {}⟩, caller.records⟩

def suggest (binder : String) (lo hi : IdxExpr) (after : State) :
    Option ProgramRelocation.Offsets := do
  let physical ← SymbolicBoundWalk.boundOver binder lo hi (position after).physical
  let record ← SymbolicBoundWalk.boundOver binder lo hi (position after).record
  let syndrome ← SymbolicBoundWalk.boundOver binder lo hi (position after).syndrome
  let logical ← SymbolicBoundWalk.boundOver binder lo hi after.position.bindings.next
  return ⟨ArtifactSurface.foldIndex physical, ArtifactSurface.foldIndex logical,
    ArtifactSurface.foldIndex syndrome, ArtifactSurface.foldIndex record⟩

def place (binder : String) (lo : IdxExpr) (pitches : ProgramRelocation.Offsets)
    (caller : State) : State :=
  let slot := fun base pitch ↦ ArtifactSurface.foldIndex (LoopBodySlots.index binder lo base pitch)
  ⟨⟨{ caller.position.bindings with
      next := slot caller.position.bindings.next pitches.logical },
    { caller.position.position with
      physical := slot (position caller).physical pitches.physical
      record := slot (position caller).record pitches.record
      syndrome := slot (position caller).syndrome pitches.syndrome }⟩, caller.records⟩

structure Result (cfg : LocalLowering.Config) (offset : ProgramRelocation.Offsets)
    (above depth serial : Nat) (caller : State) (gadgets : PPMGadgetEnv)
    (binder : String) (lo hi : IdxExpr) (source : QParamPPMAST) where
  positioned : State
  body : ScopedRecursiveLowering.Output
  lowered : ScopedRecursiveLowering.Lowered cfg depth serial
    (start gadgets source caller positioned) source body
  budget : ScopedLoopBudget.Certificate binder lo hi offset caller
    (start gadgets source caller positioned) body.after
  unused : ScopedLoopBinderContext.free binder offset above
    (start gadgets source caller positioned) = true
  baseFree : IndexScope.absent binder cfg.base = true
  admission : PlacedLoopAdmission.stable binder offset.logical
    (start gadgets source caller positioned).position.bindings = true
  fresh : above < depth

def lower (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth serial : Nat) (caller : State)
    (gadgets : PPMGadgetEnv) (binder : String) (lo hi : IdxExpr) (source : QParamPPMAST) :
    Option (Result cfg offset above depth serial caller gadgets binder lo hi source) := do
  let scope := ⟨binder, lo, hi⟩ :: scope
  let probe ← (ScopedLoopBodyReentry.lower cfg scope depth serial gadgets caller
    (zeroPosition caller) source).toOption
  let pitches ← suggest binder lo hi probe.1.after
  let positioned := place binder lo pitches caller
  let compiled ← (ScopedLoopBodyReentry.lower cfg scope depth serial gadgets caller
    positioned source).toOption
  let budget ← ScopedLoopBudget.generate binder lo hi offset caller
    (start gadgets source caller positioned) compiled.1.after
  if unused : ScopedLoopBinderContext.free binder offset above
      (start gadgets source caller positioned) = true then
    if baseFree : IndexScope.absent binder cfg.base = true then
      if admission : PlacedLoopAdmission.stable binder offset.logical
          (start gadgets source caller positioned).position.bindings = true then
        if fresh : above < depth then
          return ⟨positioned, compiled.1, compiled.2, budget, unused, baseFree, admission, fresh⟩
        else none
      else none
    else none
  else none

def Result.entry
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source) :=
  start gadgets source caller result.positioned

def Result.after (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (returnDepth : Nat) : State :=
  ScopedLoopExitState.close binder lo hi result.budget.logical.bound.upper offset above depth
    returnDepth caller result.entry result.body.after

theorem lower_ledger
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (accepted : lower cfg scope offset above depth serial caller gadgets binder lo hi source =
      some result) :
    result.entry.position.bindings.ledger = caller.position.bindings.ledger := by
  unfold lower at accepted
  obtain ⟨probe, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨pitches, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨compiled, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨budget, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  cases Option.some.inj accepted
  rfl

theorem Result.initial_context_for
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (env : Environment) (ctx : Instrument.Context) (cursor : Cursor)
    (valid : ScopedSparseReplay.Invariant cfg offset above env
      ctx caller cursor)
    (floors : ScopedResourceContext.Invariant cfg env offset caller cursor) :
    ScopedSparseReplay.Invariant cfg offset above
      (EnvironmentTransport.bind env binder (env.eval lo))
      (LoopSourceContext.bind ctx binder (env.eval lo))
      result.entry cursor ∧
      ScopedResourceContext.Invariant cfg (EnvironmentTransport.bind env binder (env.eval lo))
        offset result.entry cursor := by
  have masked := ScopedLoopBodyReentry.initial cfg env ctx
    gadgets source offset above caller caller cursor valid floors
    (ReservationTraversal.Ordered.refl _)
  apply ScopedLoopBinderContext.enter_context env ctx binder (env.eval lo) cfg offset above
    (start gadgets source caller caller) result.entry cursor rfl rfl
    result.unused result.baseFree masked.1 masked.2
  unfold Result.entry
  rw [result.budget.initial env]
  exact ReservationTraversal.Ordered.refl _

theorem Result.initial_context
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (env : Environment) (cursor : Cursor)
    (valid : ScopedSparseReplay.Invariant cfg offset above env
      (CheckedExecution.sourceContext env) caller cursor)
    (floors : ScopedResourceContext.Invariant cfg env offset caller cursor) :
    ScopedSparseReplay.Invariant cfg offset above
      (EnvironmentTransport.bind env binder (env.eval lo))
      (CheckedExecution.sourceContext (EnvironmentTransport.bind env binder (env.eval lo)))
      result.entry cursor ∧
      ScopedResourceContext.Invariant cfg (EnvironmentTransport.bind env binder (env.eval lo))
        offset result.entry cursor := by
  exact result.initial_context_for env (CheckedExecution.sourceContext env) cursor valid floors

theorem Result.initial_ready
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (env : Environment)
    (ledger : result.entry.position.bindings.ledger = caller.position.bindings.ledger)
    (ready : PlacedAllocation.Ready env offset.logical above caller.position.bindings) :
    PlacedAllocation.Ready (EnvironmentTransport.bind env binder (env.eval lo))
      offset.logical above result.entry.position.bindings := by
  let masked := start gadgets source caller caller
  have maskedReady : PlacedAllocation.Ready env offset.logical above
      masked.position.bindings := ScopedEffectLoopEntry.ready ready (newer := []) rfl result.fresh
  have stable : PlacedLoopAdmission.stable binder offset.logical masked.position.bindings =
      true := by
    have stable : PlacedLoopAdmission.stable binder offset.logical
        result.entry.position.bindings = true := result.admission
    unfold PlacedLoopAdmission.stable at stable ⊢
    simpa only [ledger] using! stable
  have entered := PlacedLoopAdmission.enter env binder (env.eval lo) offset.logical above
    masked.position.bindings stable result.budget.logical.initialFree maskedReady
  refine ⟨?_, ?_, ?_⟩
  · simpa only [OriginAllocationLedger.Covers, ledger] using! entered.covered
  · simpa only [ledger] using! entered.separated
  · intro r member
    have room := entered.room r (by simpa only [ledger] using! member)
    unfold Result.entry
    rw [result.budget.logical.initial env]
    change (EnvironmentTransport.bind env binder (env.eval lo)).eval r.band.hi ≤
      (EnvironmentTransport.bind env binder (env.eval lo)).eval offset.logical +
        (EnvironmentTransport.bind env binder (env.eval lo)).eval caller.position.bindings.next
      at room
    simpa only [LoopBinderContext.eval_free env binder _ caller.position.bindings.next
      result.budget.logical.initialFree] using! room

def Result.program
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source) :=
  ScopedLoopSyntax.program result.body.instructions offset above binder lo hi

def Result.tree (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (env : Environment) :=
  ScopedLoopSyntax.tree result.lowered env offset above binder lo hi

def Result.admit
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (available : List SymbolicSelectorRange.Bound) (decls : List (String × String × Nat)) : Bool :=
  ScopedConditionAdmission.admit available decls
    (ScopedConditionPlan.recursive result.lowered offset above)

theorem Result.conditions
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (checked : result.admit available decls = true)
    (held : SymbolicSelectorRange.Holds env available) :
    result.lowered.Conditions env offset above decls :=
  ScopedConditionAdmission.recursive_conditions result.lowered checked held

theorem Result.correct
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (env : Environment) (sourceLo sourceHi : FormalRV.Shor.Program.GateLang.GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready (EnvironmentTransport.bind env binder (env.eval lo))
      offset.logical above result.entry.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ∀ i < env.eval hi - env.eval lo,
      result.lowered.Conditions (environment env binder (env.eval lo) i) offset above decls)
    (names : ∀ i < env.eval hi - env.eval lo,
      ChoiceSpine.Fresh (environment env binder (env.eval lo) i))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above
      (environment env binder (env.eval lo) 0) (context env binder (env.eval lo) 0) result.entry c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env binder (env.eval lo) 0) offset result.entry c)
    (returnDepth : Nat) (depths : returnDepth ≤ depth)
    (callerValid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      (CheckedExecution.sourceContext env) caller c)
    (callerAllocated : ScopedAllocationContext.Allocated env above returnDepth
      caller.position.bindings) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (result.tree env)) after ∧
      ScopedAllocationContext.Allocated env above returnDepth
        (result.after returnDepth).position.bindings ∧
      ∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env
        (CheckedExecution.sourceContext env) (result.after returnDepth) c ∧
        ScopedResourceContext.Invariant cfg env offset (result.after returnDepth) c :=
  ScopedEffectLoopIterations.exit_budgeted result.lowered env binder lo hi sourceLo sourceHi
    loweredLo loweredHi offset above caller result.budget result.unused result.baseFree
    result.admission ready result.fresh data positive rounds conditions names inputs nonempty
    valid floors returnDepth depths callerValid callerAllocated

theorem Result.correct_admitted
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (env : Environment) (sourceLo sourceHi : FormalRV.Shor.Program.GateLang.GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready (EnvironmentTransport.bind env binder (env.eval lo))
      offset.logical above result.entry.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (available : List SymbolicSelectorRange.Bound)
    (checked : result.admit available decls = true)
    (scopes : ∀ i < env.eval hi - env.eval lo,
      SymbolicSelectorRange.Holds (environment env binder (env.eval lo) i) available)
    (names : ∀ i < env.eval hi - env.eval lo,
      ChoiceSpine.Fresh (environment env binder (env.eval lo) i))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above
      (environment env binder (env.eval lo) 0) (context env binder (env.eval lo) 0) result.entry c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env binder (env.eval lo) 0) offset result.entry c)
    (returnDepth : Nat) (depths : returnDepth ≤ depth)
    (callerValid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      (CheckedExecution.sourceContext env) caller c)
    (callerAllocated : ScopedAllocationContext.Allocated env above returnDepth
      caller.position.bindings) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (result.tree env)) after ∧
      ScopedAllocationContext.Allocated env above returnDepth
        (result.after returnDepth).position.bindings ∧
      ∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env
        (CheckedExecution.sourceContext env) (result.after returnDepth) c ∧
        ScopedResourceContext.Invariant cfg env offset (result.after returnDepth) c :=
  result.correct env sourceLo sourceHi loweredLo loweredHi ready data positive rounds
    (fun i inside ↦ result.conditions checked (scopes i inside)) names inputs nonempty
    valid floors returnDepth depths callerValid callerAllocated

theorem correct_lowered
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (accepted : lower cfg scope offset above depth serial caller gadgets binder lo hi source =
      some result)
    (env : Environment) (sourceLo sourceHi : FormalRV.Shor.Program.GateLang.GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready env offset.logical above caller.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (available : List SymbolicSelectorRange.Bound)
    (checked : result.admit available decls = true)
    (scopes : ∀ i < env.eval hi - env.eval lo,
      SymbolicSelectorRange.Holds (environment env binder (env.eval lo) i) available)
    (names : ∀ i < env.eval hi - env.eval lo,
      ChoiceSpine.Fresh (environment env binder (env.eval lo) i))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (returnDepth : Nat) (depths : returnDepth ≤ depth)
    (callerValid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      (CheckedExecution.sourceContext env) caller c)
    (callerFloors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset caller c)
    (callerAllocated : ScopedAllocationContext.Allocated env above returnDepth
      caller.position.bindings) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (result.tree env)) after ∧
      ScopedAllocationContext.Allocated env above returnDepth
        (result.after returnDepth).position.bindings ∧
      ∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env
        (CheckedExecution.sourceContext env) (result.after returnDepth) c ∧
        ScopedResourceContext.Invariant cfg env offset (result.after returnDepth) c := by
  have entryContext := fun c member ↦
    result.initial_context env c (callerValid c member) (callerFloors c member)
  exact result.correct_admitted env sourceLo sourceHi loweredLo loweredHi
    (result.initial_ready env (lower_ledger result accepted) ready) data positive rounds
    available checked scopes names inputs nonempty
    (fun c member ↦ (entryContext c member).1) (fun c member ↦ (entryContext c member).2)
    returnDepth depths callerValid callerAllocated

theorem correct_scoped_context
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (accepted : lower cfg scope offset above depth serial caller gadgets binder lo hi source =
      some result)
    (env : Environment) (ctx : Instrument.Context) (sourceLo sourceHi :
      FormalRV.Shor.Program.GateLang.GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready env offset.logical above caller.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (checked : result.admit (⟨binder, lo, hi⟩ :: scope) decls = true)
    (hygiene : ScopedLoopEnvironment.check binder hi scope = true)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env)
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (returnDepth : Nat) (depths : returnDepth ≤ depth)
    (callerValid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      ctx caller c)
    (callerFloors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset caller c)
    (callerAllocated : ScopedAllocationContext.Allocated env above returnDepth
      caller.position.bindings) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx
        (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (result.tree env)) after ∧
      ScopedAllocationContext.Allocated env above returnDepth
        (result.after returnDepth).position.bindings ∧
      ∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env
        ctx (result.after returnDepth) c ∧
        ScopedResourceContext.Invariant cfg env offset (result.after returnDepth) c := by
  have lexical := ScopedLoopEnvironment.iteration env binder lo hi scope hygiene
    result.budget.logical.lowerFree held names
  have entryContext := fun c member ↦
    result.initial_context_for env ctx c (callerValid c member) (callerFloors c member)
  exact ScopedEffectLoopIterations.exit_budgeted_context result.lowered env ctx binder lo hi
    sourceLo sourceHi loweredLo loweredHi offset above caller result.budget result.unused
    result.baseFree result.admission (result.initial_ready env (lower_ledger result accepted) ready)
    result.fresh data positive rounds
    (fun i inside ↦ result.conditions checked (lexical i inside).1)
    (fun i inside ↦ (lexical i inside).2) inputs nonempty
    (fun c member ↦ (entryContext c member).1) (fun c member ↦ (entryContext c member).2)
    returnDepth depths callerValid callerAllocated

theorem correct_scoped
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (accepted : lower cfg scope offset above depth serial caller gadgets binder lo hi source =
      some result)
    (env : Environment) (sourceLo sourceHi : FormalRV.Shor.Program.GateLang.GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready env offset.logical above caller.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (checked : result.admit (⟨binder, lo, hi⟩ :: scope) decls = true)
    (hygiene : ScopedLoopEnvironment.check binder hi scope = true)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env)
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (returnDepth : Nat) (depths : returnDepth ≤ depth)
    (callerValid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      (CheckedExecution.sourceContext env) caller c)
    (callerFloors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset caller c)
    (callerAllocated : ScopedAllocationContext.Allocated env above returnDepth
      caller.position.bindings) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (result.tree env)) after ∧
      ScopedAllocationContext.Allocated env above returnDepth
        (result.after returnDepth).position.bindings ∧
      ∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env
        (CheckedExecution.sourceContext env) (result.after returnDepth) c ∧
        ScopedResourceContext.Invariant cfg env offset (result.after returnDepth) c := by
  exact correct_scoped_context result accepted env (CheckedExecution.sourceContext env) sourceLo
    sourceHi loweredLo loweredHi ready data positive rounds checked hygiene held names inputs
    nonempty returnDepth depths callerValid callerFloors callerAllocated

noncomputable def Result.decoding
    (result : Result cfg offset above depth serial caller gadgets binder lo hi source)
    (env : Environment) (targetGadgets : List FormalRV.QParamQEC.Syntax.Gadget) (fuel : Nat) :
    TargetComposition.Derivation targetGadgets (result.lowered.budget + 2) fuel
      (CheckedExecution.targetContext env) [result.program] (result.tree env) :=
  ScopedLoopSyntax.decoding result.lowered env offset above binder lo hi targetGadgets fuel

#verify_clean lower
#verify_clean lower_ledger
#verify_clean Result.initial_context_for
#verify_clean correct_scoped_context
#verify_clean Result.initial_context
#verify_clean Result.initial_ready
#verify_clean Result.conditions
#verify_clean Result.correct
#verify_clean Result.correct_admitted
#verify_clean correct_lowered
#verify_clean correct_scoped
#verify_clean Result.decoding

end FormalRV.Compile.ScopedLoopLowering
