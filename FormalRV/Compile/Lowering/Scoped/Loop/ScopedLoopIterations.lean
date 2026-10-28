import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopBinderContext
import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveCorrect

/-!
# Iteration cursors of recursive scoped loop bodies

This module proves that accepted recursive scoped bodies construct their iteration cursors (`environment`,
`context`, `step`, `histories`). This reentry path handles bodies that preserve imported ports and record
exports; writes that need an effect-based return context use a separate obligation. Runtime guards may branch
the actual cursors.
-/

namespace FormalRV.Compile.ScopedLoopIterations

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSparseReplay (Invariant)
open ScopedResourceWindows (bases position)
open ScopedLoopBinderContext (ports records free)

def environment (env : Environment) (binder : String) (lower iteration : Nat) :=
  EnvironmentTransport.bind env binder (lower + iteration)

def context (env : Environment) (binder : String) (lower iteration : Nat) :=
  CheckedExecution.sourceContext (environment env binder lower iteration)

theorem step (d : ScopedRecursiveLowering.Lowered cfg depth serial before source output)
    (env : Environment) (binder : String) (lower i : Nat)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (samePorts : ports offset above output.after = ports offset above before)
    (sameRecords : records offset above output.after = records offset above before)
    (unused : free binder offset above before = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (allocated : ScopedAllocationContext.Allocated (environment env binder lower i)
      above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports (environment env binder lower i) above
      offset.logical before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions (environment env binder lower i) offset above decls)
    (names : ChoiceSpine.Fresh (environment env binder lower i))
    (ordered : ReservationTraversal.Ordered
      (bases (environment env binder lower i) offset (position output.after))
      (bases (environment env binder lower (i + 1)) offset (position before)))
    (cursors : List Cursor) (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above (environment env binder lower i)
      (context env binder lower i) before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg
      (environment env binder lower i) offset before c) :
    ∃ after, SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel (context env binder lower i) source)
      (DynamicPreparationMatch.spine (d.tree offset above (environment env binder lower i)))
      after ∧ ∀ c ∈ after,
        Invariant cfg offset above (environment env binder lower (i + 1))
          (context env binder lower (i + 1)) before c ∧
        ScopedResourceContext.Invariant cfg
          (environment env binder lower (i + 1)) offset before c := by
    obtain ⟨after, replay, exiting, resources⟩ := d.correct (environment env binder lower i)
      (context env binder lower i) cursors nonempty valid floors allocated imports fresh data
      positive rounds conditions names
    refine ⟨after, replay, ?_⟩
    intro c member
    apply ScopedLoopBinderContext.transfer env binder (lower + i) (lower + (i + 1))
      cfg offset above output.after before c samePorts.symm sameRecords.symm
      (by simpa only [free, samePorts, sameRecords] using unused) baseFree
      (exiting c member) (resources c member) ordered

theorem histories (d : ScopedRecursiveLowering.Lowered cfg depth serial before source output)
    (env : Environment) (binder : String) (lower count : Nat)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (samePorts : ports offset above output.after = ports offset above before)
    (sameRecords : records offset above output.after = records offset above before)
    (unused : free binder offset above before = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (allocated : ∀ i < count, ScopedAllocationContext.Allocated (environment env binder lower i)
      above depth before.position.bindings)
    (imports : ∀ i < count, OriginAllocationLedger.Imports (environment env binder lower i) above
      offset.logical before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : ∀ i < count,
      d.Conditions (environment env binder lower i) offset above decls)
    (names : ∀ i < count, ChoiceSpine.Fresh (environment env binder lower i))
    (ordered : ∀ i < count, ReservationTraversal.Ordered
      (bases (environment env binder lower i) offset (position output.after))
      (bases (environment env binder lower (i + 1)) offset (position before)))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above (environment env binder lower 0)
      (context env binder lower 0) before c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env binder lower 0) offset before c) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ count, cursors i ≠ [] ∧ ∀ c ∈ cursors i,
        Invariant cfg offset above (environment env binder lower i)
          (context env binder lower i) before c ∧
        ScopedResourceContext.Invariant cfg (environment env binder lower i) offset before c) ∧
      ∀ i < count, SparseReplay.Derivation cfg.code decls (cursors i)
        (SourceExecution.expand gadgets fuel (context env binder lower i) source)
        (DynamicPreparationMatch.spine (d.tree offset above (environment env binder lower i)))
        (cursors (i + 1)) := by
  induction count with
  | zero =>
      refine ⟨fun _ ↦ inputs, rfl, ?_, ?_⟩
      · intro i inside
        have equal : i = 0 := by omega
        subst i
        exact ⟨nonempty, fun c member ↦ ⟨valid c member, floors c member⟩⟩
      · intro i inside
        omega
  | succ count ih =>
      obtain ⟨cursors, initial, invariants, steps⟩ :=
        ih (fun i inside ↦ allocated i (by omega)) (fun i inside ↦ imports i (by omega))
          (fun i inside ↦ conditions i (by omega)) (fun i inside ↦ names i (by omega))
          (fun i inside ↦ ordered i (by omega))
      obtain ⟨after, replay, reentered⟩ := step d env binder lower count offset above samePorts
        sameRecords unused baseFree (allocated count (by omega)) (imports count (by omega))
        fresh data positive rounds (conditions count (by omega)) (names count (by omega))
        (ordered count (by omega)) (cursors count) (invariants count le_rfl).1
        (fun c member ↦ ((invariants count le_rfl).2 c member).1)
        (fun c member ↦ ((invariants count le_rfl).2 c member).2)
      refine ⟨Function.update cursors (count + 1) after, ?_, ?_, ?_⟩
      · simpa using initial
      · intro i inside
        by_cases last : i = count + 1
        · subst i
          simpa using And.intro (replay.nonempty (invariants count le_rfl).1) reentered
        · have earlier : i ≤ count := by omega
          simpa [Function.update_of_ne last] using invariants i earlier
      · intro i inside
        by_cases last : i = count
        · subst i
          simpa using replay
        · have earlier : i < count := by omega
          have unequal : i ≠ count + 1 := by omega
          have successor : i + 1 ≠ count + 1 := by omega
          simpa [Function.update_of_ne unequal, Function.update_of_ne successor] using
            steps i earlier

#verify_clean step
#verify_clean histories

end FormalRV.Compile.ScopedLoopIterations
