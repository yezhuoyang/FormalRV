import FormalRV.Compile.Lowering.RecordCompiler.ScopedCounterBudget
import FormalRV.Compile.Lowering.RecordCompiler.PlacedPairAdmission
import FormalRV.Compile.Lowering.RecordCompiler.Counter.RecordCompilerCounterExecution

/-!
# Lowering of an emitted descending counter loop

This module constructs both body passes, two-binder admission, resource bounds and the returned record summary
for an emitted descending counter loop: `lower` produces a `Result`, with `Result.entry`,
`Result.initial_context`, `Result.initial_ready`, `Result.iteration_ready` and `Result.lexical`. The body
callback is the common recursive compiler, and no per-trip semantic conditions or histories are supplied to
this constructor.
-/

namespace FormalRV.Compile.RecordCompilerCounterLowering

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordContextLowering (State Output)
open RecordCompilerCertificate (Receipt)
open RecordContextLoopReentry (entry)
open ScopedResourceWindows (bases position)
open EnvironmentTransport (bind)
open LoopPairContext (environment context)

def require (p : Prop) [Decidable p] : Option (PLift p) := if h : p then some ⟨h⟩ else none

structure Result (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth serial : Nat) (caller : State)
    (decls : List (String × String × Nat)) (counter binder : String) (hi : IdxExpr)
    (source : QParamPPMAST) where
  positioned : ScopedSequenceRecords.State
  body : Output
  lowered : Receipt cfg (⟨binder, .lit 0, hi⟩ :: ⟨counter, .lit 0, hi⟩ :: scope)
    offset above depth [] decls serial
    (RecordContextLoopReentry.entry [] source caller positioned) source body
  budget : ScopedCounterBudget.Certificate counter binder hi offset caller.core
    (RecordContextLoopReentry.entry [] source caller positioned).core body.after.core
  history : CounterRecordSummary.Certificate counter binder hi
    (RecursiveRecordExtension.since
      (RecordContextLoopReentry.entry [] source caller positioned).records body.after.records)
  unused : ScopedLoopBinderContext.free binder offset above
    (RecordContextLoopReentry.entry [] source caller positioned).core = true
  counterUnused : ScopedLoopBinderContext.free counter offset above
    (RecordContextLoopReentry.entry [] source caller positioned).core = true
  recordFree : RecursiveRecordBinderContext.free binder
    (RecordContextLoopReentry.entry [] source caller positioned).records = true
  counterRecords : RecursiveRecordBinderContext.free counter
    (RecordContextLoopReentry.entry [] source caller positioned).records = true
  baseFree : IndexScope.absent binder cfg.base = true
  counterBase : IndexScope.absent counter cfg.base = true
  admission : PlacedLoopAdmission.stable binder offset.logical
    (RecordContextLoopReentry.entry [] source caller positioned).core.position.bindings = true
  counterAdmission : PlacedLoopAdmission.stable counter offset.logical
    (RecordContextLoopReentry.entry [] source caller positioned).core.position.bindings = true
  hygiene : ScopedLoopEnvironment.check binder hi (⟨counter, .lit 0, hi⟩ :: scope) = true
  counterHygiene : ScopedLoopEnvironment.check counter hi scope = true
  sourceFree : counter ∉ source.scalarNames
  fresh : above < depth
  ledger :
    (RecordContextLoopReentry.entry [] source caller positioned).core.position.bindings.ledger =
    caller.core.position.bindings.ledger

def lower (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth serial : Nat) (caller : State)
    (decls : List (String × String × Nat)) (counter binder : String) (hi : IdxExpr)
    (source : QParamPPMAST)
    (compileBody : (before : State) → Option (Σ output,
      Receipt cfg (⟨binder, .lit 0, hi⟩ :: ⟨counter, .lit 0, hi⟩ :: scope) offset above depth
        [] decls serial before source output)) :
    Option (Result cfg scope offset above depth serial caller decls counter binder hi source) := do
  let probe ← compileBody (RecordContextLoopReentry.entry [] source caller
    (ScopedLoopLowering.zeroPosition caller.core))
  let pitches ← ScopedLoopLowering.suggest binder (.lit 0) hi probe.1.after.core
  let positioned := ScopedLoopLowering.place counter (.lit 0) pitches caller.core
  let before := RecordContextLoopReentry.entry [] source caller positioned
  let compiled ← compileBody before
  let budget ← ScopedCounterBudget.generate counter binder hi offset caller.core before.core
    compiled.1.after.core
  let history ← CounterRecordSummary.generate counter binder hi
    (RecursiveRecordExtension.since before.records compiled.1.after.records)
  let unused ← require (ScopedLoopBinderContext.free binder offset above before.core = true)
  let counterUnused ← require (ScopedLoopBinderContext.free counter offset above before.core = true)
  let recordFree ← require (RecursiveRecordBinderContext.free binder before.records = true)
  let counterRecords ← require (RecursiveRecordBinderContext.free counter before.records = true)
  let baseFree ← require (IndexScope.absent binder cfg.base = true)
  let counterBase ← require (IndexScope.absent counter cfg.base = true)
  let admission ← require
    (PlacedLoopAdmission.stable binder offset.logical before.core.position.bindings = true)
  let counterAdmission ← require
    (PlacedLoopAdmission.stable counter offset.logical before.core.position.bindings = true)
  let hygiene ← require
    (ScopedLoopEnvironment.check binder hi (⟨counter, .lit 0, hi⟩ :: scope) = true)
  let counterHygiene ← require (ScopedLoopEnvironment.check counter hi scope = true)
  let sourceFree ← require (counter ∉ source.scalarNames)
  let fresh ← require (above < depth)
  return ⟨positioned, compiled.1, compiled.2, budget, history.down, unused.down,
    counterUnused.down, recordFree.down, counterRecords.down, baseFree.down, counterBase.down,
    admission.down, counterAdmission.down, hygiene.down, counterHygiene.down, sourceFree.down,
    fresh.down, rfl⟩

def Result.entry (r : Result cfg scope offset above depth serial caller decls counter binder hi
    source) := RecordContextLoopReentry.entry [] source caller r.positioned

theorem Result.initial_context
    (r : Result cfg scope offset above depth serial caller decls counter binder hi source)
    (env : Environment) (ctx : Instrument.Context) (cursor : Cursor)
    (valid : ScopedSparseReplay.Invariant cfg offset above env ctx caller.core cursor)
    (floors : ScopedResourceContext.Invariant cfg env offset caller.core cursor)
    (tracked : RecursiveRecordSummary.Tracks env caller.records cursor.records) :
    ScopedSparseReplay.Invariant cfg offset above
      (environment env counter binder 0 (env.eval hi - 1))
      (context ctx counter binder 0 (env.eval hi - 1)) r.entry.core cursor ∧
      ScopedResourceContext.Invariant cfg (environment env counter binder 0 (env.eval hi - 1))
        offset r.entry.core cursor ∧
      RecursiveRecordSummary.Tracks (environment env counter binder 0 (env.eval hi - 1))
        r.entry.records cursor.records := by
  let masked := RecordContextLoopReentry.entry [] source caller caller.core
  obtain ⟨maskedValid, maskedFloors, maskedTracked⟩ := RecordContextLoopReentry.initial cfg env ctx
    [] source offset above caller caller.core cursor valid floors tracked
    (ReservationTraversal.Ordered.refl _)
  obtain ⟨counterValid, counterFloors⟩ := ScopedLoopBinderContext.enter_context env ctx counter 0
    cfg offset above masked.core masked.core cursor rfl rfl r.counterUnused r.counterBase
    maskedValid maskedFloors (by
      change ReservationTraversal.Ordered (bases env offset (position caller.core))
        (bases (bind env counter 0) offset (position caller.core))
      rw [CounterResourceSubstitution.fixed env counter 0 offset caller.core r.budget.offsetFree
        r.budget.callerFree]
      exact ReservationTraversal.Ordered.refl _)
  obtain ⟨entered, resources⟩ := ScopedLoopBinderContext.enter_context (bind env counter 0)
    (LoopSourceContext.bind ctx counter 0) binder (env.eval hi - 1) cfg offset above masked.core
    r.entry.core cursor rfl rfl r.unused r.baseFree counterValid counterFloors (by
      change ReservationTraversal.Ordered (bases (bind env counter 0) offset (position caller.core))
        (bases (environment env counter binder 0 (env.eval hi - 1)) offset (position r.entry.core))
      unfold Result.entry
      rw [r.budget.initial env, CounterResourceSubstitution.fixed env counter 0 offset caller.core
        r.budget.offsetFree r.budget.callerFree]
      exact ReservationTraversal.Ordered.refl _)
  exact ⟨entered, resources,
    (LoopPairContext.tracks env counter binder 0 (env.eval hi - 1) r.entry.records
      r.counterRecords r.recordFree).mpr maskedTracked⟩

theorem Result.initial_ready
    (r : Result cfg scope offset above depth serial caller decls counter binder hi source)
    (env : Environment)
    (ready : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings) :
    PlacedAllocation.Ready (environment env counter binder 0 (env.eval hi - 1)) offset.logical above
      r.entry.core.position.bindings := by
  let masked := (RecordContextLoopReentry.entry [] source caller caller.core).core
  have maskedReady : PlacedAllocation.Ready env offset.logical above masked.position.bindings :=
    ScopedEffectLoopEntry.ready ready (newer := []) rfl r.fresh
  have counterNext : IndexScope.absent counter caller.core.position.bindings.next = true :=
    (Bool.and_eq_true_iff.mp r.budget.callerFree).2
  have counterStable : PlacedLoopAdmission.stable counter offset.logical
      masked.position.bindings = true := by
    have checked := r.counterAdmission
    unfold PlacedLoopAdmission.stable at checked ⊢
    simpa only [r.ledger] using! checked
  have binderStable : PlacedLoopAdmission.stable binder offset.logical
      masked.position.bindings = true := by
    have checked := r.admission
    unfold PlacedLoopAdmission.stable at checked ⊢
    simpa only [r.ledger] using! checked
  have entered := PlacedLoopAdmission.enter env counter 0 offset.logical above
    masked.position.bindings
    counterStable counterNext maskedReady
  have final := PlacedLoopAdmission.enter (bind env counter 0) binder (env.eval hi - 1)
    offset.logical above masked.position.bindings binderStable r.budget.bound.logical.initialFree
    entered
  unfold Result.entry
  refine ⟨?_, ?_, ?_⟩
  · simpa only [OriginAllocationLedger.Covers, r.ledger] using! final.covered
  · simpa only [r.ledger] using! final.separated
  intro reservation member
  have room := final.room reservation (by simpa only [r.ledger] using! member)
  change _ ≤ (environment env counter binder 0 (env.eval hi - 1)).eval offset.logical +
    (environment env counter binder 0 (env.eval hi - 1)).eval
      caller.core.position.bindings.next at room
  rw [PlacedPairAdmission.fixed env counter binder 0 (env.eval hi - 1) _ counterNext
    r.budget.bound.logical.initialFree] at room
  rw [r.budget.logical_initial env]
  exact room

theorem Result.iteration_ready
    (r : Result cfg scope offset above depth serial caller decls counter binder hi source)
    (env : Environment)
    (ready : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings)
    (i : Nat) (inside : i < env.eval hi) :
    PlacedAllocation.Ready (environment env counter binder i (env.eval hi - 1 - i)) offset.logical
      above r.entry.core.position.bindings := by
  apply PlacedPairAdmission.transfer env counter binder 0 i (env.eval hi - 1)
    (env.eval hi - 1 - i) offset.logical above r.entry.core.position.bindings r.counterAdmission
    r.admission (r.initial_ready env ready)
  unfold Result.entry
  rw [r.budget.logical_initial env, r.budget.logical_iteration env i inside]
  omega

theorem Result.lexical
    (r : Result cfg scope offset above depth serial caller decls counter binder hi source)
    (env : Environment) (held : SymbolicSelectorRange.Holds env scope)
    (names : ChoiceSpine.Fresh env) (i : Nat) (inside : i < env.eval hi) :
    SymbolicSelectorRange.Holds (environment env counter binder i (env.eval hi - 1 - i))
      (⟨binder, .lit 0, hi⟩ :: ⟨counter, .lit 0, hi⟩ :: scope) ∧
      ChoiceSpine.Fresh (environment env counter binder i (env.eval hi - 1 - i)) := by
  have counterStep := ScopedLoopEnvironment.iteration env counter (.lit 0) hi scope
    r.counterHygiene rfl held names i (by simpa [Environment.eval, nexpr_eval] using! inside)
  simp only [Environment.eval, nexpr_eval, Nat.zero_add] at counterStep
  have inner : env.eval hi - 1 - i < (bind env counter i).eval hi -
      (bind env counter i).eval (.lit 0) := by
    rw [LoopBinderContext.eval_free env counter i hi r.budget.upperFree]
    change env.eval hi - 1 - i < env.eval hi - 0
    omega
  simpa only [Environment.eval, nexpr_eval, Nat.zero_add, environment] using!
    ScopedLoopEnvironment.iteration (bind env counter i) binder (.lit 0) hi
      (⟨counter, .lit 0, hi⟩ :: scope) r.hygiene rfl counterStep.1 counterStep.2
      (env.eval hi - 1 - i) inner

#verify_clean lower
#verify_clean Result.initial_context
#verify_clean Result.initial_ready
#verify_clean Result.iteration_ready
#verify_clean Result.lexical

end FormalRV.Compile.RecordCompilerCounterLowering
