import FormalRV.Compile.Lowering.Scoped.EffectLoop.ScopedEffectLoopIterations

/-!
# Record and port histories of every effect-loop iteration

This module proves exact record and active-port histories for every iteration of an accepted common body
(`context_histories`, `context_histories_placed`, `context_histories_placed_context`). It reuses the reentry
induction, and canonical producer determinism fixes all output cursors before both histories are attached,
including skipped preparation branches.
-/

namespace FormalRV.Compile.ScopedEffectLoopIterations

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSparseReplay (Invariant)
open ScopedResourceWindows (bases position)
open ScopedLoopBinderContext (ports records free)
open ScopedLoopIterations (environment context)

theorem context_histories_placed_context (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (ctx : FormalRV.QParamPPM.Instrument.Context) (binder : String) (lower count
      : Nat)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (unused : free binder offset above (start gadgets source imports initial) = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (ready : ∀ i < count, PlacedAllocation.Ready (environment env binder lower i)
      offset.logical above (start gadgets source imports initial).position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ∀ i < count,
      d.Conditions (environment env binder lower i) offset above decls)
    (names : ∀ i < count, ChoiceSpine.Fresh (environment env binder lower i))
    (ordered : ∀ i < count, ReservationTraversal.Ordered
      (bases (environment env binder lower i) offset (position output.after))
      (bases (environment env binder lower (i + 1)) offset
        (position (start gadgets source imports initial))))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above (environment env binder lower 0)
      (LoopSourceContext.iteration ctx binder lower 0) (start gadgets source imports initial) c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env binder lower 0) offset (start gadgets source imports initial) c) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ count, cursors i ≠ [] ∧ ∀ c ∈ cursors i,
        Invariant cfg offset above (environment env binder lower i)
          (LoopSourceContext.iteration ctx binder lower i) (start gadgets source imports initial) c
            ∧
        ScopedResourceContext.Invariant cfg (environment env binder lower i) offset
          (start gadgets source imports initial) c) ∧
      ∀ i < count, SparseReplay.Derivation cfg.code decls (cursors i)
        (SourceExecution.expand gadgets fuel (LoopSourceContext.iteration ctx binder lower i)
          source)
        (DynamicPreparationMatch.spine (d.tree offset above (environment env binder lower i)))
        (cursors (i + 1)) ∧
        ScopedRecordHistory.Branches (environment env binder lower i) offset.record above
          (start gadgets source imports initial).records.exports output.after.records.exports
          (cursors i) (cursors (i + 1)) ∧
        ScopedPortHistory.Branches (environment env binder lower i) offset.logical above
          (start gadgets source imports initial).position.bindings.ports
          output.after.position.bindings.ports (cursors i) (cursors (i + 1)) := by
  obtain ⟨cursors, origin, invariants, steps⟩ :=
    histories_placed_context d env ctx binder lower count offset above
    unused baseFree ready fresh data positive rounds conditions names ordered
    inputs nonempty valid floors (fuel := fuel)
  refine ⟨cursors, origin, invariants, ?_⟩
  intro i inside
  have current := invariants i (Nat.le_of_lt inside)
  exact ⟨steps i inside, PlacedRecursiveHistory.histories_of_replay d
    (environment env binder lower i)
    (LoopSourceContext.iteration ctx binder lower i) (cursors i) current.1
    (fun c member ↦ (current.2 c member).1) (fun c member ↦ (current.2 c member).2)
    (ready i inside) fresh data positive rounds
    (conditions i inside) (names i inside) (steps i inside)⟩

theorem context_histories_placed (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (binder : String) (lower count : Nat)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (unused : free binder offset above (start gadgets source imports initial) = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (ready : ∀ i < count, PlacedAllocation.Ready (environment env binder lower i)
      offset.logical above (start gadgets source imports initial).position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ∀ i < count,
      d.Conditions (environment env binder lower i) offset above decls)
    (names : ∀ i < count, ChoiceSpine.Fresh (environment env binder lower i))
    (ordered : ∀ i < count, ReservationTraversal.Ordered
      (bases (environment env binder lower i) offset (position output.after))
      (bases (environment env binder lower (i + 1)) offset
        (position (start gadgets source imports initial))))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above (environment env binder lower 0)
      (context env binder lower 0) (start gadgets source imports initial) c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env binder lower 0) offset (start gadgets source imports initial) c) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ count, cursors i ≠ [] ∧ ∀ c ∈ cursors i,
        Invariant cfg offset above (environment env binder lower i)
          (context env binder lower i) (start gadgets source imports initial) c ∧
        ScopedResourceContext.Invariant cfg (environment env binder lower i) offset
          (start gadgets source imports initial) c) ∧
      ∀ i < count, SparseReplay.Derivation cfg.code decls (cursors i)
        (SourceExecution.expand gadgets fuel (context env binder lower i) source)
        (DynamicPreparationMatch.spine (d.tree offset above (environment env binder lower i)))
        (cursors (i + 1)) ∧
        ScopedRecordHistory.Branches (environment env binder lower i) offset.record above
          (start gadgets source imports initial).records.exports output.after.records.exports
          (cursors i) (cursors (i + 1)) ∧
        ScopedPortHistory.Branches (environment env binder lower i) offset.logical above
          (start gadgets source imports initial).position.bindings.ports
          output.after.position.bindings.ports (cursors i) (cursors (i + 1)) := by
  exact context_histories_placed_context d env (CheckedExecution.sourceContext env) binder lower
    count offset above unused baseFree ready fresh data positive rounds conditions names ordered
    inputs nonempty valid floors

theorem context_histories (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (binder : String) (lower count : Nat)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (unused : free binder offset above (start gadgets source imports initial) = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (allocated : ∀ i < count, ScopedAllocationContext.Allocated (environment env binder lower i)
      above depth (start gadgets source imports initial).position.bindings)
    (imported : ∀ i < count, OriginAllocationLedger.Imports (environment env binder lower i) above
      offset.logical (start gadgets source imports initial).position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ∀ i < count,
      d.Conditions (environment env binder lower i) offset above decls)
    (names : ∀ i < count, ChoiceSpine.Fresh (environment env binder lower i))
    (ordered : ∀ i < count, ReservationTraversal.Ordered
      (bases (environment env binder lower i) offset (position output.after))
      (bases (environment env binder lower (i + 1)) offset
        (position (start gadgets source imports initial))))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above (environment env binder lower 0)
      (context env binder lower 0) (start gadgets source imports initial) c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env binder lower 0) offset (start gadgets source imports initial) c) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ count, cursors i ≠ [] ∧ ∀ c ∈ cursors i,
        Invariant cfg offset above (environment env binder lower i)
          (context env binder lower i) (start gadgets source imports initial) c ∧
        ScopedResourceContext.Invariant cfg (environment env binder lower i) offset
          (start gadgets source imports initial) c) ∧
      ∀ i < count, SparseReplay.Derivation cfg.code decls (cursors i)
        (SourceExecution.expand gadgets fuel (context env binder lower i) source)
        (DynamicPreparationMatch.spine (d.tree offset above (environment env binder lower i)))
        (cursors (i + 1)) ∧
        ScopedRecordHistory.Branches (environment env binder lower i) offset.record above
          (start gadgets source imports initial).records.exports output.after.records.exports
          (cursors i) (cursors (i + 1)) ∧
        ScopedPortHistory.Branches (environment env binder lower i) offset.logical above
          (start gadgets source imports initial).position.bindings.ports
          output.after.position.bindings.ports (cursors i) (cursors (i + 1)) := by
  exact context_histories_placed d env binder lower count offset above unused baseFree
    (fun i inside ↦ PlacedAllocation.of_scoped (allocated i inside) (imported i inside) fresh)
    fresh data positive rounds conditions names ordered inputs nonempty valid floors

#verify_clean context_histories_placed_context
#verify_clean context_histories_placed
#verify_clean context_histories

end FormalRV.Compile.ScopedEffectLoopIterations
