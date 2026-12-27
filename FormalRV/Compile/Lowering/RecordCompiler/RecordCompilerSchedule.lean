import FormalRV.Compile.Lowering.RecordCompiler.RecordCompilerIteration

/-!
# Receipt iteration along a binder schedule

This module iterates a compositional receipt along an arbitrary binder schedule (`through`, `complete`).
Reentry is needed only between actual trips, and the final body is replayed directly, without requiring an
artificial terminal binder to denote a fresh allocation slot.
-/

namespace FormalRV.Compile.RecordCompilerSchedule

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordCompilerCertificate (Receipt)
open RecordContextLoopReentry (entry entry_twice)
open ScopedSparseReplay (Invariant)
open EffectInference (effects)
open ScopedResourceWindows (bases position)
open RecursiveRecordSummary (Tracks)

theorem through (d : Receipt cfg scope offset above depth gadgets decls serial
      (entry gadgets source imports initial) source output)
    (env : Environment) (ctx : Instrument.Context) (binder : String)
    (values : Nat → Nat) (count : Nat)
    (unused : ScopedLoopBinderContext.free binder offset above
      (entry gadgets source imports initial).core = true)
    (recordFree : RecursiveRecordBinderContext.free binder
      (entry gadgets source imports initial).records = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (ready : ∀ i < count, PlacedAllocation.Ready
      (EnvironmentTransport.bind env binder (values i)) offset.logical above
        (entry gadgets source imports initial).core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : ∀ i < count, SymbolicSelectorRange.Holds
      (EnvironmentTransport.bind env binder (values i)) scope)
    (names : ∀ i < count, ChoiceSpine.Fresh (EnvironmentTransport.bind env binder (values i)))
    (fuel : Nat)
    (ordered : ∀ i < count, ReservationTraversal.Ordered
      (bases (EnvironmentTransport.bind env binder (values i)) offset (position output.after.core))
      (bases (EnvironmentTransport.bind env binder (values (i + 1))) offset
        (position (entry gadgets source imports initial).core)))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above
      (EnvironmentTransport.bind env binder (values 0))
      (LoopSourceContext.bind ctx binder (values 0))
      (entry gadgets source imports initial).core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (EnvironmentTransport.bind env binder (values 0)) offset
        (entry gadgets source imports initial).core c)
    (tracked : ∀ c ∈ inputs, Tracks (EnvironmentTransport.bind env binder (values 0))
      (entry gadgets source imports initial).records c.records) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ count, cursors i ≠ [] ∧ ∀ c ∈ cursors i,
        Invariant cfg offset above (EnvironmentTransport.bind env binder (values i))
          (LoopSourceContext.bind ctx binder (values i))
          (entry gadgets source imports initial).core c ∧
        ScopedResourceContext.Invariant cfg (EnvironmentTransport.bind env binder (values i)) offset
          (entry gadgets source imports initial).core c ∧
        Tracks (EnvironmentTransport.bind env binder (values i))
          (entry gadgets source imports initial).records c.records) ∧
      ∀ i < count,
        SparseReplay.Derivation cfg.code decls (cursors i)
          (SourceExecution.expand gadgets fuel (LoopSourceContext.bind ctx binder (values i))
            source)
          (DynamicPreparationMatch.spine (d.tree (EnvironmentTransport.bind env binder (values i))))
          (cursors (i + 1)) ∧
        ∀ final ∈ cursors (i + 1), ∃ before ∈ cursors i,
          RecursiveRecordHistory.Execution (EnvironmentTransport.bind env binder (values i))
            (RecursiveRecordExtension.since (entry gadgets source imports initial).records
              output.after.records) before.records final.records := by
  induction count with
  | zero =>
      refine ⟨fun _ ↦ inputs, rfl, ?_, by intros; omega⟩
      intro i inside
      have equal : i = 0 := by omega
      subst i
      exact ⟨nonempty, fun c member ↦ ⟨valid c member, floors c member, tracked c member⟩⟩
  | succ count ih =>
      obtain ⟨cursors, origin, invariants, steps⟩ :=
        ih (fun i inside ↦ ready i (by omega)) (fun i inside ↦ held i (by omega))
          (fun i inside ↦ names i (by omega)) (fun i inside ↦ ordered i (by omega))
      obtain ⟨after, replay, reentered, exactHistory⟩ := RecordCompilerIteration.step d env ctx
        binder (values count) (values (count + 1)) unused recordFree baseFree (cursors count)
        (invariants count le_rfl).1
        (fun c member ↦ ((invariants count le_rfl).2 c member).1)
        (fun c member ↦ ((invariants count le_rfl).2 c member).2.1)
        (fun c member ↦ ((invariants count le_rfl).2 c member).2.2)
        (ready count (by omega)) fresh data positive rounds (held count (by omega))
        (names count (by omega)) fuel (ordered count (by omega))
      refine ⟨Function.update cursors (count + 1) after, by simpa using! origin, ?_, ?_⟩
      · intro i inside
        by_cases last : i = count + 1
        · subst i
          simpa using! And.intro (replay.nonempty (invariants count le_rfl).1) reentered
        · have earlier : i ≤ count := by omega
          simpa [Function.update_of_ne last] using! invariants i earlier
      · intro i inside
        by_cases last : i = count
        · subst i
          simpa using! And.intro replay exactHistory
        · have earlier : i < count := by omega
          have unequal : i ≠ count + 1 := by omega
          have successor : i + 1 ≠ count + 1 := by omega
          simpa [Function.update_of_ne unequal, Function.update_of_ne successor] using!
            steps i earlier

theorem complete (d : Receipt cfg scope offset above depth gadgets decls serial
      (entry gadgets source imports initial) source output)
    (env : Environment) (ctx : Instrument.Context) (binder : String)
    (values : Nat → Nat) (count : Nat)
    (unused : ScopedLoopBinderContext.free binder offset above
      (entry gadgets source imports initial).core = true)
    (recordFree : RecursiveRecordBinderContext.free binder
      (entry gadgets source imports initial).records = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (ready : ∀ i < count, PlacedAllocation.Ready
      (EnvironmentTransport.bind env binder (values i)) offset.logical above
        (entry gadgets source imports initial).core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : ∀ i < count, SymbolicSelectorRange.Holds
      (EnvironmentTransport.bind env binder (values i)) scope)
    (names : ∀ i < count, ChoiceSpine.Fresh (EnvironmentTransport.bind env binder (values i)))
    (fuel : Nat)
    (ordered : ∀ i, i + 1 < count → ReservationTraversal.Ordered
      (bases (EnvironmentTransport.bind env binder (values i)) offset (position output.after.core))
      (bases (EnvironmentTransport.bind env binder (values (i + 1))) offset
        (position (entry gadgets source imports initial).core)))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above
      (EnvironmentTransport.bind env binder (values 0))
      (LoopSourceContext.bind ctx binder (values 0))
      (entry gadgets source imports initial).core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (EnvironmentTransport.bind env binder (values 0)) offset
        (entry gadgets source imports initial).core c)
    (tracked : ∀ c ∈ inputs, Tracks (EnvironmentTransport.bind env binder (values 0))
      (entry gadgets source imports initial).records c.records) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ count, cursors i ≠ []) ∧
      (∀ i < count, ∀ c ∈ cursors i,
        Invariant cfg offset above (EnvironmentTransport.bind env binder (values i))
          (LoopSourceContext.bind ctx binder (values i))
          (entry gadgets source imports initial).core c ∧
        ScopedResourceContext.Invariant cfg (EnvironmentTransport.bind env binder (values i)) offset
          (entry gadgets source imports initial).core c ∧
        Tracks (EnvironmentTransport.bind env binder (values i))
          (entry gadgets source imports initial).records c.records) ∧
      (∀ i < count,
        SparseReplay.Derivation cfg.code decls (cursors i)
          (SourceExecution.expand gadgets fuel
            (LoopSourceContext.bind ctx binder (values i)) source)
          (DynamicPreparationMatch.spine (d.tree (EnvironmentTransport.bind env binder (values i))))
          (cursors (i + 1)) ∧
        ∀ final ∈ cursors (i + 1), ∃ before ∈ cursors i,
          RecursiveRecordHistory.Execution (EnvironmentTransport.bind env binder (values i))
            (RecursiveRecordExtension.since (entry gadgets source imports initial).records
              output.after.records) before.records final.records) ∧
      (0 < count → ∀ c ∈ cursors count,
        Invariant cfg offset above (EnvironmentTransport.bind env binder (values (count - 1)))
          (LoopSourceContext.bind ctx binder (values (count - 1))) output.after.core c ∧
        ScopedResourceContext.Invariant cfg
          (EnvironmentTransport.bind env binder (values (count - 1))) offset
            output.after.core c) := by
  cases count with
  | zero =>
      exact ⟨fun _ ↦ inputs, rfl, fun _ _ ↦ nonempty,
        by intros; omega, by intros; omega, by intros; omega⟩
  | succ count =>
      obtain ⟨cursors, origin, invariants, steps⟩ := through d env ctx binder values count
        unused recordFree baseFree (fun i inside ↦ ready i (by omega)) fresh data positive rounds
        (fun i inside ↦ held i (by omega)) (fun i inside ↦ names i (by omega)) fuel
        (fun i inside ↦ ordered i (by omega)) inputs nonempty valid floors tracked
      obtain ⟨after, replay, finalValid, finalFloors, histories⟩ := d.correct_histories_context
        (EnvironmentTransport.bind env binder (values count))
        (LoopSourceContext.bind ctx binder (values count)) (cursors count)
        (invariants count le_rfl).1
        (fun c member ↦ ((invariants count le_rfl).2 c member).1)
        (fun c member ↦ ((invariants count le_rfl).2 c member).2.1)
        (fun c member ↦ ((invariants count le_rfl).2 c member).2.2)
        (ready count (by omega)) fresh data positive rounds (held count (by omega))
        (names count (by omega)) fuel
      refine ⟨Function.update cursors (count + 1) after, by simpa using! origin, ?_, ?_, ?_, ?_⟩
      · intro i inside
        by_cases last : i = count + 1
        · subst i
          simpa using! replay.nonempty (invariants count le_rfl).1
        · simpa [Function.update_of_ne last] using! (invariants i (by omega)).1
      · intro i inside c member
        have unequal : i ≠ count + 1 := by omega
        simp only [Function.update_of_ne unequal] at member
        exact (invariants i (by omega)).2 c member
      · intro i inside
        by_cases last : i = count
        · subst i
          simp only [Function.update_self, Function.update_of_ne (by omega : count ≠ count + 1)]
          refine ⟨replay, ?_⟩
          intro final member
          obtain ⟨before, present, history⟩ := histories final member
          exact ⟨before, present, history.execution⟩
        · have earlier : i < count := by omega
          have unequal : i ≠ count + 1 := by omega
          have successor : i + 1 ≠ count + 1 := by omega
          simpa [Function.update_of_ne unequal, Function.update_of_ne successor] using!
            steps i earlier
      · intro _ c member
        simp only [Function.update_self] at member
        exact ⟨finalValid c member, finalFloors c member⟩

#verify_clean through
#verify_clean complete

end FormalRV.Compile.RecordCompilerSchedule
