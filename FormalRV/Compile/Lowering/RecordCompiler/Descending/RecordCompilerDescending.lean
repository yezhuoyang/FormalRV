import FormalRV.Compile.Lowering.RecordCompiler.RecordCompilerSchedule
import FormalRV.Compile.Lowering.Scoped.ScopedDescendingBudget

/-!
# Descending-binder loop bodies at ascending resource positions

This module constructs a decreasing-binder body at increasing resource positions: `lower` produces a `Result`
placed by `place`, and the second pass is checked against its own emitted cursor increments (`Result.entry`,
`Result.initial_context`, `Result.initial_ready`, `Result.iteration_ready`, `Result.lexical`). It constructs
source execution histories; target counter lowering and caller record-summary packaging are separate
interfaces.
-/

namespace FormalRV.Compile.RecordCompilerDescending

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordContextLowering (State Output)
open RecordCompilerCertificate (Receipt)
open RecordContextLoopReentry (entry)
open RecordContextLoopReturn (core positions tracked_ports)
open LoopBinderContext (environment)
open RecursiveRecordSummary (Tracks)
open ScopedResourceWindows (bases position)
open EnvironmentTransport (bind)

def place (binder : String) (hi : IdxExpr) (pitches : ProgramRelocation.Offsets)
    (caller : ScopedSequenceRecords.State) : ScopedSequenceRecords.State :=
  let slot := fun base pitch ↦ ArtifactSurface.foldIndex
    (BoundedDescendingSlot.index binder hi base pitch)
  ⟨⟨{ caller.position.bindings with
      next := slot caller.position.bindings.next pitches.logical },
    { caller.position.position with
      physical := slot (position caller).physical pitches.physical
      record := slot (position caller).record pitches.record
      syndrome := slot (position caller).syndrome pitches.syndrome }⟩, caller.records⟩

structure Result (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth serial : Nat) (caller : State)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat))
    (binder : String) (hi : IdxExpr) (source : QParamPPMAST) where
  positioned : ScopedSequenceRecords.State
  body : Output
  lowered : Receipt cfg (⟨binder, .lit 0, hi⟩ :: scope) offset above depth gadgets decls serial
    (entry gadgets source caller positioned) source body
  budget : ScopedDescendingBudget.Certificate binder hi offset caller.core
    (entry gadgets source caller positioned).core body.after.core
  unused : ScopedLoopBinderContext.free binder offset above
    (entry gadgets source caller positioned).core = true
  recordFree : RecursiveRecordBinderContext.free binder
    (entry gadgets source caller positioned).records = true
  baseFree : IndexScope.absent binder cfg.base = true
  admission : PlacedLoopAdmission.stable binder offset.logical
    (entry gadgets source caller positioned).core.position.bindings = true
  fresh : above < depth
  hygiene : ScopedLoopEnvironment.check binder hi scope = true
  ledger : (entry gadgets source caller positioned).core.position.bindings.ledger =
    caller.core.position.bindings.ledger

def lower (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth serial : Nat) (caller : State)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat))
    (binder : String) (hi : IdxExpr) (source : QParamPPMAST)
    (compileBody : (before : State) → Option (Σ output,
      Receipt cfg (⟨binder, .lit 0, hi⟩ :: scope) offset above depth gadgets decls serial
        before source output)) :
    Option (Result cfg scope offset above depth serial caller gadgets decls binder hi source) :=
    do
  let probe ← compileBody
    (entry gadgets source caller (ScopedLoopLowering.zeroPosition caller.core))
  let pitches ← ScopedLoopLowering.suggest binder (.lit 0) hi probe.1.after.core
  let positioned := place binder hi pitches caller.core
  let compiled ← compileBody (entry gadgets source caller positioned)
  let budget ← ScopedDescendingBudget.generate binder hi offset caller.core
    (entry gadgets source caller positioned).core compiled.1.after.core
  if unused : ScopedLoopBinderContext.free binder offset above
      (entry gadgets source caller positioned).core = true then
    if recordFree : RecursiveRecordBinderContext.free binder
        (entry gadgets source caller positioned).records = true then
      if baseFree : IndexScope.absent binder cfg.base = true then
        if admission : PlacedLoopAdmission.stable binder offset.logical
            (entry gadgets source caller positioned).core.position.bindings = true then
          if fresh : above < depth then
            if hygiene : ScopedLoopEnvironment.check binder hi scope = true then
              return ⟨positioned, compiled.1, compiled.2, budget, unused, recordFree, baseFree,
                admission, fresh, hygiene, rfl⟩
            else none
          else none
        else none
      else none
    else none
  else none

def Result.entry (result :
    Result cfg scope offset above depth serial caller gadgets decls binder hi source) :=
  RecordContextLoopReentry.entry gadgets source caller result.positioned

theorem Result.initial_context
    (result : Result cfg scope offset above depth serial caller gadgets decls binder hi source)
    (env : Environment) (ctx : Instrument.Context) (cursor : Cursor)
    (valid : ScopedSparseReplay.Invariant cfg offset above env ctx caller.core cursor)
    (floors : ScopedResourceContext.Invariant cfg env offset caller.core cursor)
    (tracked : Tracks env caller.records cursor.records) :
    ScopedSparseReplay.Invariant cfg offset above (bind env binder (env.eval hi - 1))
      (LoopSourceContext.bind ctx binder (env.eval hi - 1)) result.entry.core cursor ∧
      ScopedResourceContext.Invariant cfg (bind env binder (env.eval hi - 1)) offset
        result.entry.core cursor ∧
      Tracks (bind env binder (env.eval hi - 1)) result.entry.records cursor.records := by
  obtain ⟨masked, resources, retained⟩ := RecordContextLoopReentry.initial cfg env ctx gadgets
    source offset above caller caller.core cursor valid floors tracked
    (ReservationTraversal.Ordered.refl _)
  have entered := ScopedLoopBinderContext.enter_context env ctx binder (env.eval hi - 1) cfg offset
    above (RecordContextLoopReentry.entry gadgets source caller caller.core).core result.entry.core
    cursor rfl rfl
    result.unused result.baseFree masked resources (by
      unfold Result.entry
      rw [result.budget.initial env]
      exact ReservationTraversal.Ordered.refl _)
  exact ⟨entered.1, entered.2,
    (RecursiveRecordBinderContext.tracks env binder (env.eval hi - 1) _ result.recordFree).mpr
      retained⟩

theorem Result.initial_ready
    (result : Result cfg scope offset above depth serial caller gadgets decls binder hi source)
    (env : Environment)
    (ready : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings) :
    PlacedAllocation.Ready (bind env binder (env.eval hi - 1)) offset.logical above
      result.entry.core.position.bindings := by
  let masked := (RecordContextLoopReentry.entry gadgets source caller caller.core).core
  have maskedReady : PlacedAllocation.Ready env offset.logical above masked.position.bindings :=
    ScopedEffectLoopEntry.ready ready (newer := []) rfl result.fresh
  have stable : PlacedLoopAdmission.stable binder offset.logical masked.position.bindings =
      true := by
    have stable := result.admission
    unfold PlacedLoopAdmission.stable at stable ⊢
    simpa only [result.ledger] using! stable
  have entered := PlacedLoopAdmission.enter env binder (env.eval hi - 1) offset.logical above
    masked.position.bindings stable result.budget.logical.initialFree maskedReady
  have ledger : result.entry.core.position.bindings.ledger = masked.position.bindings.ledger :=
    result.ledger
  refine ⟨?_, ?_, ?_⟩
  · simpa only [OriginAllocationLedger.Covers, ledger] using! entered.covered
  · simpa only [ledger] using! entered.separated
  · intro r member
    have room := entered.room r (by simpa only [ledger] using! member)
    unfold Result.entry
    rw [result.budget.logical.initial env]
    change (bind env binder (env.eval hi - 1)).eval r.band.hi ≤
      (bind env binder (env.eval hi - 1)).eval offset.logical +
        (bind env binder (env.eval hi - 1)).eval caller.core.position.bindings.next at room
    simpa only [LoopBinderContext.eval_free env binder _ caller.core.position.bindings.next
      result.budget.logical.initialFree] using! room

theorem Result.iteration_ready
    (result : Result cfg scope offset above depth serial caller gadgets decls binder hi source)
    (env : Environment)
    (ready : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings)
    (i : Nat) (inside : i < env.eval hi) :
    PlacedAllocation.Ready (bind env binder (env.eval hi - 1 - i)) offset.logical above
      result.entry.core.position.bindings := by
  apply PlacedLoopAdmission.transfer env binder (env.eval hi - 1) (env.eval hi - 1 - i)
    offset.logical above result.entry.core.position.bindings result.admission
    (result.initial_ready env ready)
  unfold Result.entry
  rw [result.budget.logical.initial env, result.budget.logical.at_iteration env i inside]
  omega

theorem Result.lexical
    (result : Result cfg scope offset above depth serial caller gadgets decls binder hi source)
    (env : Environment) (held : SymbolicSelectorRange.Holds env scope)
    (names : ChoiceSpine.Fresh env) (i : Nat) (inside : i < env.eval hi) :
    SymbolicSelectorRange.Holds (bind env binder (env.eval hi - 1 - i))
      (⟨binder, .lit 0, hi⟩ :: scope) ∧
      ChoiceSpine.Fresh (bind env binder (env.eval hi - 1 - i)) := by
  simpa only [Environment.eval, nexpr_eval, Nat.zero_add, Nat.sub_zero] using!
    ScopedLoopEnvironment.iteration env binder (.lit 0) hi scope result.hygiene rfl held names
      (env.eval hi - 1 - i) (by change env.eval hi - 1 - i < env.eval hi - 0; omega)

#verify_clean lower
#verify_clean Result.initial_context
#verify_clean Result.initial_ready
#verify_clean Result.iteration_ready
#verify_clean Result.lexical

end FormalRV.Compile.RecordCompilerDescending
