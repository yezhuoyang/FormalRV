import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopReservation
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopFamilyOrigins
import FormalRV.Compile.Lowering.Loops.LoopExitPosition
import FormalRV.Compile.Lowering.Loops.LoopBodySlots

/-!
# Scoped state returned by a loop

This module defines the one dependent scoped state a loop returns (`close`): caller-depth allocation
reservations, port barriers, an origin-tagged record family and terminal resource positions. The
checked logical `layout` ties its reservation envelope to the body entry cursor (`offsetFree`,
`logical`, `positions`, `allocated`), and `leave` and `leave_context` show that terminal
substitution restores the caller's scalar environment without forgetting either branch-dependent
context.
-/

namespace FormalRV.Compile.ScopedLoopExitState

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open ScopedSequenceRecords (State)
open ScopedResourceWindows (bases position)
open GuardedPreparationCursor (Cursor)

def offsetFree (binder : String) (offset : ProgramRelocation.Offsets) : Bool :=
  IndexScope.absent binder offset.physical && IndexScope.absent binder offset.record &&
    IndexScope.absent binder offset.syndrome && IndexScope.absent binder offset.logical

def layout (binder : String) (lo pitch : IdxExpr) (caller before : State) : Bool :=
  IndexScope.absent binder lo && IndexScope.absent binder caller.position.bindings.next &&
    IndexScope.absent binder pitch &&
      decide (ArtifactSurface.foldIndex before.position.bindings.next =
        ArtifactSurface.foldIndex
          (LoopBodySlots.index binder lo caller.position.bindings.next pitch))

def close (binder : String) (lo hi pitch : IdxExpr) (offset : ProgramRelocation.Offsets)
    (above depth returnDepth : Nat) (caller before after : State) : State :=
  let records := ScopedLoopFamilyOrigins.context binder lo hi offset above depth returnDepth
    before after caller.records
  let allocation := ScopedLoopReservation.close caller.position.bindings returnDepth lo hi pitch
    before after
  let returned := { allocation with records :=
    (ScopedLoopFamilyOrigins.origin binder lo hi offset above depth returnDepth before after).entry
      :: caller.position.bindings.records }
  ⟨⟨returned, { LoopExitPosition.close binder lo hi (position before) with
    serial := after.position.position.serial }⟩, records⟩

theorem logical (env : Environment) (binder : String) (lo hi pitch : IdxExpr)
    (caller before : State) (accepted : layout binder lo pitch caller before = true) :
    env.eval (ScopedLoopReservation.next caller.position.bindings lo hi pitch) =
      (EnvironmentTransport.bind env binder (env.eval lo + (env.eval hi - env.eval lo))).eval
        before.position.bindings.next := by
  obtain ⟨head, equal⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨head, pitchFree⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨loFree, baseFree⟩ := Bool.and_eq_true_iff.mp head
  have folded := of_decide_eq_true equal
  let inside := EnvironmentTransport.bind env binder (env.eval lo + (env.eval hi - env.eval lo))
  have first := ArtifactSurface.foldIndex_correct before.position.bindings.next
    (fun name ↦ (inside.vars.lookup name).getD 0) inside.arrays
  have second := ArtifactSurface.foldIndex_correct
    (LoopBodySlots.index binder lo caller.position.bindings.next pitch)
    (fun name ↦ (inside.vars.lookup name).getD 0) inside.arrays
  rw [folded] at first
  have same : inside.eval before.position.bindings.next = inside.eval
      (LoopBodySlots.index binder lo caller.position.bindings.next pitch) := first.symm.trans second
  rw [same, LoopBodySlots.index_eval env binder lo caller.position.bindings.next pitch
    loFree baseFree pitchFree]
  rfl

theorem positions (env : Environment) (binder : String) (lo hi pitch : IdxExpr)
    (offset : ProgramRelocation.Offsets) (above depth returnDepth : Nat)
    (caller before after : State) (free : offsetFree binder offset = true)
    (accepted : layout binder lo pitch caller before = true) :
    bases env offset (position (close binder lo hi pitch offset above depth returnDepth
      caller before after)) =
    bases (EnvironmentTransport.bind env binder (env.eval lo + (env.eval hi - env.eval lo)))
      offset (position before) := by
  obtain ⟨head, logicalFree⟩ := Bool.and_eq_true_iff.mp free
  obtain ⟨head, syndromeFree⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨physicalFree, recordFree⟩ := Bool.and_eq_true_iff.mp head
  simp only [bases, position, close, ScopedRecursiveContext.entry, LoopExitPosition.close,
    ScopedLoopReservation.close, LoopExitPosition.evaluated,
    logical env binder lo hi pitch caller before accepted,
    LoopBinderContext.eval_free env binder _ offset.physical physicalFree,
    LoopBinderContext.eval_free env binder _ offset.record recordFree,
    LoopBinderContext.eval_free env binder _ offset.syndrome syndromeFree,
    LoopBinderContext.eval_free env binder _ offset.logical logicalFree]

theorem allocated (valid : ScopedAllocationContext.Allocated env above returnDepth
      caller.position.bindings) (binder : String) (lo hi pitch : IdxExpr)
    (offset : ProgramRelocation.Offsets) (depth : Nat) (before after : State) :
    ScopedAllocationContext.Allocated env above returnDepth
      (close binder lo hi pitch offset above depth returnDepth caller
        before after).position.bindings :=
  let allocated := ScopedLoopReservation.allocated valid lo hi pitch before after
  ⟨allocated.covered, allocated.separated, allocated.room⟩

theorem leave_context (env : Environment) (ctx : FormalRV.QParamPPM.Instrument.Context)
    (scalars : LoopSourceContext.Scalars env ctx) (arrays : ctx.aenv = env.arrays)
    (binder : String) (lo hi pitch : IdxExpr)
    (offset : ProgramRelocation.Offsets) (above depth returnDepth : Nat)
    (caller before after : State) (cursor : Cursor) (free : offsetFree binder offset = true)
    (accepted : layout binder lo pitch caller before = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (valid : ScopedSparseReplay.Invariant cfg offset above
      (EnvironmentTransport.bind env binder (env.eval lo + (env.eval hi - env.eval lo)))
      (LoopSourceContext.bind ctx binder (env.eval lo + (env.eval hi - env.eval lo)))
      before cursor)
    (floors : ScopedResourceContext.Invariant cfg
      (EnvironmentTransport.bind env binder (env.eval lo + (env.eval hi - env.eval lo)))
      offset before cursor)
    (ports : SymbolicPorts.Tracks env cursor.family
      (ScopedLoopBinderContext.ports offset above
        (close binder lo hi pitch offset above depth returnDepth caller before after))
      cursor.addressing.ancilla)
    (records : ScopedRecordContext.Tracks env offset.record above
      (close binder lo hi pitch offset above depth returnDepth caller before after).records
      cursor.records) :
    ScopedSparseReplay.Invariant cfg offset above env ctx
      (close binder lo hi pitch offset above depth returnDepth caller before after) cursor ∧
    ScopedResourceContext.Invariant cfg env offset
      (close binder lo hi pitch offset above depth returnDepth caller before after) cursor := by
  have same := positions env binder lo hi pitch offset above depth returnDepth caller before after
    free accepted
  have bound := congrArg ReservationTraversal.Bases.logical same
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact valid.bound.trans (le_of_eq bound.symm)
  · refine ⟨⟨scalars, arrays, ?_, ports⟩, records, rfl, valid.exact.family, valid.exact.data⟩
    · simpa only [LoopBinderContext.eval_free env binder _ cfg.base baseFree] using!
        valid.exact.scope.placement
  · have physical := congrArg ReservationTraversal.Bases.physical same
    have record := congrArg ReservationTraversal.Bases.record same
    have syndrome := congrArg ReservationTraversal.Bases.syndrome same
    exact ⟨fun pair member ↦ record.symm ▸ floors.recordCeiling pair member,
      fun pair member ↦ physical.symm ▸ floors.physicalFloor pair member,
      fun pair member ↦ record.symm ▸ floors.recordFloor pair member,
      fun pair member ↦ syndrome.symm ▸ floors.syndromeFloor pair member, floors.names⟩

theorem leave (env : Environment) (binder : String) (lo hi pitch : IdxExpr)
    (offset : ProgramRelocation.Offsets) (above depth returnDepth : Nat)
    (caller before after : State) (cursor : Cursor) (free : offsetFree binder offset = true)
    (accepted : layout binder lo pitch caller before = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (valid : ScopedSparseReplay.Invariant cfg offset above
      (EnvironmentTransport.bind env binder (env.eval lo + (env.eval hi - env.eval lo)))
      (CheckedExecution.sourceContext
        (EnvironmentTransport.bind env binder (env.eval lo + (env.eval hi - env.eval lo))))
      before cursor)
    (floors : ScopedResourceContext.Invariant cfg
      (EnvironmentTransport.bind env binder (env.eval lo + (env.eval hi - env.eval lo)))
      offset before cursor)
    (ports : SymbolicPorts.Tracks env cursor.family
      (ScopedLoopBinderContext.ports offset above
        (close binder lo hi pitch offset above depth returnDepth caller before after))
      cursor.addressing.ancilla)
    (records : ScopedRecordContext.Tracks env offset.record above
      (close binder lo hi pitch offset above depth returnDepth caller before after).records
      cursor.records) :
    ScopedSparseReplay.Invariant cfg offset above env (CheckedExecution.sourceContext env)
      (close binder lo hi pitch offset above depth returnDepth caller before after) cursor ∧
    ScopedResourceContext.Invariant cfg env offset
      (close binder lo hi pitch offset above depth returnDepth caller before after) cursor := by
  exact leave_context env (CheckedExecution.sourceContext env)
    (funext (SourceScope.scalar_lookup _)) rfl binder lo hi pitch offset above depth returnDepth
    caller before after cursor free accepted baseFree valid floors ports records

#verify_clean close
#verify_clean logical
#verify_clean positions
#verify_clean allocated
#verify_clean leave_context
#verify_clean leave

end FormalRV.Compile.ScopedLoopExitState
