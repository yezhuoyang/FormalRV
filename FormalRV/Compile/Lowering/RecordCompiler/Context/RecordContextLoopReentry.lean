import FormalRV.Compile.Lowering.RecordCompiler.Context.RecordContextLowering
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordMask
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordBinderContext

/-!
# Loop reentry for recursive record-context bodies

This module proves that accepted recursive body lowering supplies loop reentry and exact new record histories
(`initial`, `correct`, `step`). The entry mask `entry` retains the shape of imported ranges and optional
branches and is idempotent (`entry_twice`). Reentry uses the source effects proved from the actual replay
rather than assuming an output history.
-/

namespace FormalRV.Compile.RecordContextLoopReentry

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordContextLowering (State Output Lowered)
open ScopedSparseReplay (Invariant)
open ScopedLoopBodyReentry (effects)
open RecursiveRecordSummary (Tracks)
open ScopedResourceWindows (bases position)

def entry (gadgets : PPMGadgetEnv) (source : QParamPPMAST) (imports : State)
    (position : ScopedSequenceRecords.State) : State :=
  ⟨ScopedEffectLoopEntry.entry (effects gadgets source) imports.core position,
    RecursiveRecordMask.mask (effects gadgets source) imports.records⟩

theorem entry_twice (gadgets : PPMGadgetEnv) (source : QParamPPMAST) (imports : State)
    (first second : ScopedSequenceRecords.State) :
    entry gadgets source (entry gadgets source imports first) second =
      entry gadgets source imports second := by
  simp only [entry, ScopedEffectLoopEntry.entry_idempotent, RecursiveRecordMask.mask_twice]

theorem initial (cfg : LocalLowering.Config) (env : Environment) (ctx : Instrument.Context)
    (gadgets : PPMGadgetEnv) (source : QParamPPMAST) (offset : ProgramRelocation.Offsets)
    (above : Nat) (imports : State) (position : ScopedSequenceRecords.State) (cursor : Cursor)
    (valid : Invariant cfg offset above env ctx imports.core cursor)
    (floors : ScopedResourceContext.Invariant cfg env offset imports.core cursor)
    (tracked : Tracks env imports.records cursor.records)
    (ordered : ReservationTraversal.Ordered (bases env offset (ScopedResourceWindows.position
      imports.core)) (bases env offset (ScopedResourceWindows.position position))) :
    Invariant cfg offset above env ctx (entry gadgets source imports position).core cursor ∧
      ScopedResourceContext.Invariant cfg env offset (entry gadgets source imports position).core
        cursor ∧ Tracks env (entry gadgets source imports position).records cursor.records := by
  obtain ⟨valid, floors⟩ := ScopedLoopBodyReentry.initial cfg env ctx gadgets source offset above
    imports.core position cursor valid floors ordered
  exact ⟨valid, floors, RecursiveRecordMask.reenter env (effects gadgets source) imports.records
    cursor cursor (SourceEffects.Keeps.refl _ _) tracked⟩

theorem correct (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    let returned := entry gadgets source before output.after.core
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree env)) after ∧
      PlacedAllocation.Ready env offset.logical above returned.core.position.bindings ∧
      (∀ c ∈ after,
        Invariant cfg offset above env ctx output.after.core c ∧
        ScopedResourceContext.Invariant cfg env offset output.after.core c ∧
        Invariant cfg offset above env ctx returned.core c ∧
        ScopedResourceContext.Invariant cfg env offset returned.core c ∧
        Tracks env returned.records c.records) ∧
      ∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension env before.records output.after.records
          initial.records final.records := by
  obtain ⟨after, replay, exiting, resources, histories⟩ := d.correct_histories_context env ctx
    inputs nonempty valid floors tracked ready fresh data positive rounds held names fuel
  have branches := SparseSourceEffects.inferred replay
  obtain ⟨newer, shape⟩ := d.ports
  refine ⟨after, replay, ScopedEffectLoopEntry.ready (d.ready env ready fresh) shape fresh,
    ?_, histories⟩
  intro c member
  obtain ⟨input, inputMember, kept⟩ := branches c member
  have returned := ScopedEffectLoopEntry.restore cfg env ctx (effects gadgets source) offset above
    before.core output.after.core output.after.core input c (valid input inputMember)
    (exiting c member) (resources c member) kept (ReservationTraversal.Ordered.refl _)
  exact ⟨exiting c member, resources c member, returned.1, returned.2,
    RecursiveRecordMask.reenter env (effects gadgets source) before.records input c kept
      (tracked input inputMember)⟩

theorem step {initial : ScopedSequenceRecords.State}
    (d : Lowered cfg scope offset above depth gadgets decls serial
      (entry gadgets source imports initial) source output)
    (env : Environment) (ctx : Instrument.Context) (binder : String) (first second : Nat)
    (unused : ScopedLoopBinderContext.free binder offset above
      (entry gadgets source imports initial).core = true)
    (recordFree : RecursiveRecordBinderContext.free binder
      (entry gadgets source imports initial).records = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above (EnvironmentTransport.bind env binder first)
      (LoopSourceContext.bind ctx binder first) (entry gadgets source imports initial).core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (EnvironmentTransport.bind env binder first) offset
        (entry gadgets source imports initial).core c)
    (tracked : ∀ c ∈ inputs, Tracks (EnvironmentTransport.bind env binder first)
      (entry gadgets source imports initial).records c.records)
    (ready : PlacedAllocation.Ready (EnvironmentTransport.bind env binder first) offset.logical
      above (entry gadgets source imports initial).core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds (EnvironmentTransport.bind env binder first) scope)
    (names : ChoiceSpine.Fresh (EnvironmentTransport.bind env binder first)) (fuel : Nat)
    (ordered : ReservationTraversal.Ordered
      (bases (EnvironmentTransport.bind env binder first) offset (position output.after.core))
      (bases (EnvironmentTransport.bind env binder second) offset
        (position (entry gadgets source imports initial).core))) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel (LoopSourceContext.bind ctx binder first) source)
      (DynamicPreparationMatch.spine (d.tree (EnvironmentTransport.bind env binder first))) after ∧
      (∀ c ∈ after,
        Invariant cfg offset above (EnvironmentTransport.bind env binder second)
          (LoopSourceContext.bind ctx binder second) (entry gadgets source imports initial).core c ∧
        ScopedResourceContext.Invariant cfg (EnvironmentTransport.bind env binder second) offset
          (entry gadgets source imports initial).core c ∧
        Tracks (EnvironmentTransport.bind env binder second)
          (entry gadgets source imports initial).records c.records) ∧
      ∀ final ∈ after, ∃ before ∈ inputs,
        RecursiveRecordHistory.Execution (EnvironmentTransport.bind env binder first)
          (RecursiveRecordExtension.since (entry gadgets source imports initial).records
            output.after.records) before.records final.records := by
  obtain ⟨after, replay, _, reentered, histories⟩ := correct d
    (EnvironmentTransport.bind env binder first) (LoopSourceContext.bind ctx binder first) inputs
    nonempty valid floors tracked ready fresh data positive rounds held names fuel
  simp only [entry_twice] at reentered
  refine ⟨after, replay, ?_, ?_⟩
  · intro c member
    obtain ⟨_, _, current, resources, records⟩ := reentered c member
    have next := ScopedLoopBinderContext.transfer_context env ctx binder first second cfg offset
      above (entry gadgets source imports output.after.core).core
      (entry gadgets source imports initial).core c rfl rfl unused baseFree current resources
      ordered
    exact ⟨next.1, next.2, (RecursiveRecordBinderContext.tracks env binder second _ recordFree).mpr
      ((RecursiveRecordBinderContext.tracks env binder first _ recordFree).mp records)⟩
  · intro final member
    obtain ⟨before, present, extension⟩ := histories final member
    exact ⟨before, present, extension.execution⟩

#verify_clean entry_twice
#verify_clean initial
#verify_clean correct
#verify_clean step

end FormalRV.Compile.RecordContextLoopReentry
