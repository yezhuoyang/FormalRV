import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopRecordReturn

/-!
# Escaping record family of an effect loop

This module proves `record_exports`: accepted effect-based body lowering constructs every iteration, the exact
write history and the escaping record family. All family rows and intermediate predecessor paths are derived.
-/

namespace FormalRV.Compile.ScopedEffectLoopIterations

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSparseReplay (Invariant)
open ScopedResourceWindows (bases position)
open ScopedLoopBinderContext (free)
open ScopedLoopIterations (environment context)

theorem record_exports (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (binder : String) (lo hi : FormalRV.QEC.Parametric.IdxExpr)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (unused : free binder offset above (start gadgets source imports initial) = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (allocated : ∀ i < (env.eval hi - env.eval lo), ScopedAllocationContext.Allocated
        (environment env binder (env.eval lo) i)
      above depth (start gadgets source imports initial).position.bindings)
    (imported : ∀ i < (env.eval hi - env.eval lo), OriginAllocationLedger.Imports
      (environment env binder (env.eval lo) i) above
      offset.logical (start gadgets source imports initial).position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ∀ i < (env.eval hi - env.eval lo),
      d.Conditions (environment env binder (env.eval lo) i) offset above decls)
    (names : ∀ i < (env.eval hi - env.eval lo),
      ChoiceSpine.Fresh (environment env binder (env.eval lo) i))
    (ordered : ∀ i < (env.eval hi - env.eval lo), ReservationTraversal.Ordered
      (bases (environment env binder (env.eval lo) i) offset (position output.after))
      (bases (environment env binder (env.eval lo) (i + 1)) offset
        (position (start gadgets source imports initial))))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above (environment env binder (env.eval lo) 0)
      (context env binder (env.eval lo) 0) (start gadgets source imports initial) c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env binder (env.eval lo) 0) offset (start gadgets source imports initial) c)
    (exports : List RecordFamilies.Export)
    (tracked : ∀ c ∈ inputs, RecordFamilies.Tracks env exports c.records) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ (env.eval hi - env.eval lo), cursors i ≠ [] ∧ ∀ c ∈ cursors i,
        Invariant cfg offset above (environment env binder (env.eval lo) i)
          (context env binder (env.eval lo) i) (start gadgets source imports initial) c ∧
        ScopedResourceContext.Invariant cfg (environment env binder (env.eval lo) i) offset
          (start gadgets source imports initial) c) ∧
      (∀ i < (env.eval hi - env.eval lo), SparseReplay.Derivation cfg.code decls (cursors i)
        (SourceExecution.expand gadgets fuel (context env binder (env.eval lo) i) source)
        (DynamicPreparationMatch.spine
          (d.tree offset above (environment env binder (env.eval lo) i)))
        (cursors (i + 1)) ∧
        ScopedRecordHistory.Branches (environment env binder (env.eval lo) i) offset.record above
          (start gadgets source imports initial).records.exports output.after.records.exports
          (cursors i) (cursors (i + 1))) ∧
      ∀ c ∈ cursors (env.eval hi - env.eval lo), RecordFamilies.Tracks env
        (.loop (ScopedLoopRecordReturn.family binder lo hi offset above depth
          (start gadgets source imports initial) output.after) :: exports) c.records := by
  obtain ⟨cursors, origin, invariants, steps⟩ := record_histories d env binder (env.eval lo)
    (env.eval hi - env.eval lo) offset above unused baseFree allocated imported fresh data
    positive rounds conditions names ordered inputs nonempty valid floors (fuel := fuel)
  refine ⟨cursors, origin, invariants, steps, ?_⟩
  exact ScopedLoopRecordReturn.returned d env binder lo hi offset above cursors
    (fun i hi ↦ (steps i hi).2) exports (by simpa only [origin] using tracked)

#verify_clean record_exports

end FormalRV.Compile.ScopedEffectLoopIterations
