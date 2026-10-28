import FormalRV.Compile.Lowering.Scoped.EffectLoop.ScopedEffectLoopIterations

/-!
# Iteration record histories of an effect loop

This module proves `record_histories`: exact iteration histories follow from the common compiler and canonical
replay. It reuses the reentry induction, and producer determinism attaches its precise new writes without an
independent cursor path or an assumed record-store extension.
-/

namespace FormalRV.Compile.ScopedEffectLoopIterations

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSparseReplay (Invariant)
open ScopedResourceWindows (bases position)
open ScopedLoopBinderContext (ports records free)
open ScopedLoopIterations (environment context)

theorem record_histories (d : ScopedRecursiveLowering.Lowered cfg depth serial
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
          (cursors i) (cursors (i + 1)) := by
  obtain ⟨cursors, origin, invariants, steps⟩ := histories d env binder lower count offset above
    unused baseFree allocated imported fresh data positive rounds conditions names ordered
    inputs nonempty valid floors (fuel := fuel)
  refine ⟨cursors, origin, invariants, ?_⟩
  intro i inside
  have current := invariants i (Nat.le_of_lt inside)
  exact ⟨steps i inside, d.records_of_replay (environment env binder lower i)
    (context env binder lower i) (cursors i) current.1
    (fun c member ↦ (current.2 c member).1) (fun c member ↦ (current.2 c member).2)
    (allocated i inside) (imported i inside) fresh data positive rounds
    (conditions i inside) (names i inside) (steps i inside)⟩

#verify_clean record_histories

end FormalRV.Compile.ScopedEffectLoopIterations
