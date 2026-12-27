import FormalRV.Compile.Lowering.RecordCompiler.LoopPairContext

/-!
# Receipt iteration with counter and iterator changing together

This module constructs cursor and record histories from an accepted body receipt when both the allocation
counter and the source iterator change (`step`, `through`, `complete`). No intermediate histories are caller
inputs; only checked scope independence and allocation frontier inequalities are needed between actual trips.
-/

namespace FormalRV.Compile.RecordCompilerPairSchedule

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordCompilerCertificate (Receipt)
open RecordContextLoopReentry (entry entry_twice)
open ScopedSparseReplay (Invariant)
open ScopedResourceWindows (bases position)
open RecursiveRecordSummary (Tracks)
open LoopPairContext (environment context)

theorem step {initial : ScopedSequenceRecords.State}
    (d : Receipt cfg scope offset above depth gadgets decls serial
      (entry gadgets source imports initial) source output)
    (env : Environment) (ctx : Instrument.Context) (counter binder : String)
    (i j first second : Nat)
    (scalars : LoopSourceContext.Scalars env ctx)
    (unused : ScopedLoopBinderContext.free binder offset above
      (entry gadgets source imports initial).core = true)
    (counterUnused : ScopedLoopBinderContext.free counter offset above
      (entry gadgets source imports initial).core = true)
    (counterRecords : RecursiveRecordBinderContext.free counter
      (entry gadgets source imports initial).records = true)
    (counterBase : IndexScope.absent counter cfg.base = true)
    (recordFree : RecursiveRecordBinderContext.free binder
      (entry gadgets source imports initial).records = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above (environment env counter binder i first)
      (context ctx counter binder i first) (entry gadgets source imports initial).core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env counter binder i first) offset
        (entry gadgets source imports initial).core c)
    (tracked : ∀ c ∈ inputs, Tracks (environment env counter binder i first)
      (entry gadgets source imports initial).records c.records)
    (ready : PlacedAllocation.Ready (environment env counter binder i first) offset.logical
      above (entry gadgets source imports initial).core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds (environment env counter binder i first) scope)
    (names : ChoiceSpine.Fresh (environment env counter binder i first)) (fuel : Nat)
    (ordered : ReservationTraversal.Ordered
      (bases (environment env counter binder i first) offset (position output.after.core))
      (bases (environment env counter binder j second) offset
        (position (entry gadgets source imports initial).core))) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel (context ctx counter binder i first) source)
      (DynamicPreparationMatch.spine (d.tree (environment env counter binder i first))) after ∧
      (∀ c ∈ after,
        Invariant cfg offset above (environment env counter binder j second)
          (context ctx counter binder j second) (entry gadgets source imports initial).core c ∧
        ScopedResourceContext.Invariant cfg (environment env counter binder j second) offset
          (entry gadgets source imports initial).core c ∧
        Tracks (environment env counter binder j second)
          (entry gadgets source imports initial).records c.records) ∧
      ∀ final ∈ after, ∃ before ∈ inputs,
        RecursiveRecordHistory.Execution (environment env counter binder i first)
          (RecursiveRecordExtension.since (entry gadgets source imports initial).records
            output.after.records) before.records final.records := by
  obtain ⟨after, replay, _, reentered, histories⟩ := RecordCompilerIteration.correct d
    (environment env counter binder i first) (context ctx counter binder i first) inputs
    nonempty valid floors tracked ready fresh data positive rounds held names fuel
  simp only [entry_twice] at reentered
  refine ⟨after, replay, ?_, ?_⟩
  · intro c member
    obtain ⟨_, _, current, resources, records⟩ := reentered c member
    have next := LoopPairContext.transfer env ctx counter binder i j first second scalars cfg offset
      above (entry gadgets source imports output.after.core).core
      (entry gadgets source imports initial).core c rfl rfl counterUnused unused
      counterBase baseFree
      current resources
      ordered
    exact ⟨next.1, next.2,
      (LoopPairContext.tracks env counter binder j second _ counterRecords recordFree).mpr
      ((LoopPairContext.tracks env counter binder i first _ counterRecords recordFree).mp records)⟩
  · intro final member
    obtain ⟨before, present, extension⟩ := histories final member
    exact ⟨before, present, extension.execution⟩

theorem through (d : Receipt cfg scope offset above depth gadgets decls serial
      (entry gadgets source imports initial) source output)
    (env : Environment) (ctx : Instrument.Context) (counter binder : String)
    (scalars : LoopSourceContext.Scalars env ctx)
    (values : Nat → Nat) (count : Nat)
    (unused : ScopedLoopBinderContext.free binder offset above
      (entry gadgets source imports initial).core = true)
    (counterUnused : ScopedLoopBinderContext.free counter offset above
      (entry gadgets source imports initial).core = true)
    (counterRecords : RecursiveRecordBinderContext.free counter
      (entry gadgets source imports initial).records = true)
    (counterBase : IndexScope.absent counter cfg.base = true)
    (recordFree : RecursiveRecordBinderContext.free binder
      (entry gadgets source imports initial).records = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (ready : ∀ i < count, PlacedAllocation.Ready
      (environment env counter binder i (values i)) offset.logical above
        (entry gadgets source imports initial).core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : ∀ i < count, SymbolicSelectorRange.Holds
      (environment env counter binder i (values i)) scope)
    (names : ∀ i < count, ChoiceSpine.Fresh (environment env counter binder i (values i)))
    (fuel : Nat)
    (ordered : ∀ i < count, ReservationTraversal.Ordered
      (bases (environment env counter binder i (values i)) offset (position output.after.core))
      (bases (environment env counter binder (i + 1) (values (i + 1))) offset
        (position (entry gadgets source imports initial).core)))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above
      (environment env counter binder 0 (values 0))
      (context ctx counter binder 0 (values 0))
      (entry gadgets source imports initial).core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env counter binder 0 (values 0)) offset
        (entry gadgets source imports initial).core c)
    (tracked : ∀ c ∈ inputs, Tracks (environment env counter binder 0 (values 0))
      (entry gadgets source imports initial).records c.records) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ count, cursors i ≠ [] ∧ ∀ c ∈ cursors i,
        Invariant cfg offset above (environment env counter binder i (values i))
          (context ctx counter binder i (values i))
          (entry gadgets source imports initial).core c ∧
        ScopedResourceContext.Invariant cfg (environment env counter binder i (values i)) offset
          (entry gadgets source imports initial).core c ∧
        Tracks (environment env counter binder i (values i))
          (entry gadgets source imports initial).records c.records) ∧
      ∀ i < count,
        SparseReplay.Derivation cfg.code decls (cursors i)
          (SourceExecution.expand gadgets fuel (context ctx counter binder i (values i))
            source)
          (DynamicPreparationMatch.spine (d.tree (environment env counter binder i (values i))))
          (cursors (i + 1)) ∧
        ∀ final ∈ cursors (i + 1), ∃ before ∈ cursors i,
          RecursiveRecordHistory.Execution (environment env counter binder i (values i))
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
      obtain ⟨after, replay, reentered, exactHistory⟩ := step d env ctx
        counter binder count (count + 1) (values count) (values (count + 1)) scalars unused
        counterUnused counterRecords counterBase recordFree baseFree (cursors count)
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
    (env : Environment) (ctx : Instrument.Context) (counter binder : String)
    (scalars : LoopSourceContext.Scalars env ctx)
    (values : Nat → Nat) (count : Nat)
    (unused : ScopedLoopBinderContext.free binder offset above
      (entry gadgets source imports initial).core = true)
    (counterUnused : ScopedLoopBinderContext.free counter offset above
      (entry gadgets source imports initial).core = true)
    (counterRecords : RecursiveRecordBinderContext.free counter
      (entry gadgets source imports initial).records = true)
    (counterBase : IndexScope.absent counter cfg.base = true)
    (recordFree : RecursiveRecordBinderContext.free binder
      (entry gadgets source imports initial).records = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (ready : ∀ i < count, PlacedAllocation.Ready
      (environment env counter binder i (values i)) offset.logical above
        (entry gadgets source imports initial).core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : ∀ i < count, SymbolicSelectorRange.Holds
      (environment env counter binder i (values i)) scope)
    (names : ∀ i < count, ChoiceSpine.Fresh (environment env counter binder i (values i)))
    (fuel : Nat)
    (ordered : ∀ i, i + 1 < count → ReservationTraversal.Ordered
      (bases (environment env counter binder i (values i)) offset (position output.after.core))
      (bases (environment env counter binder (i + 1) (values (i + 1))) offset
        (position (entry gadgets source imports initial).core)))
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, Invariant cfg offset above
      (environment env counter binder 0 (values 0))
      (context ctx counter binder 0 (values 0))
      (entry gadgets source imports initial).core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg
      (environment env counter binder 0 (values 0)) offset
        (entry gadgets source imports initial).core c)
    (tracked : ∀ c ∈ inputs, Tracks (environment env counter binder 0 (values 0))
      (entry gadgets source imports initial).records c.records) :
    ∃ cursors : Nat → List Cursor, cursors 0 = inputs ∧
      (∀ i ≤ count, cursors i ≠ []) ∧
      (∀ i < count, ∀ c ∈ cursors i,
        Invariant cfg offset above (environment env counter binder i (values i))
          (context ctx counter binder i (values i))
          (entry gadgets source imports initial).core c ∧
        ScopedResourceContext.Invariant cfg (environment env counter binder i (values i)) offset
          (entry gadgets source imports initial).core c ∧
        Tracks (environment env counter binder i (values i))
          (entry gadgets source imports initial).records c.records) ∧
      (∀ i < count,
        SparseReplay.Derivation cfg.code decls (cursors i)
          (SourceExecution.expand gadgets fuel
            (context ctx counter binder i (values i)) source)
          (DynamicPreparationMatch.spine (d.tree (environment env counter binder i (values i))))
          (cursors (i + 1)) ∧
        ∀ final ∈ cursors (i + 1), ∃ before ∈ cursors i,
          RecursiveRecordHistory.Execution (environment env counter binder i (values i))
            (RecursiveRecordExtension.since (entry gadgets source imports initial).records
              output.after.records) before.records final.records) ∧
      (0 < count → ∀ c ∈ cursors count,
        Invariant cfg offset above (environment env counter binder (count - 1) (values (count - 1)))
          (context ctx counter binder (count - 1) (values (count - 1))) output.after.core c ∧
        ScopedResourceContext.Invariant cfg
          (environment env counter binder (count - 1) (values (count - 1))) offset
            output.after.core c) := by
  cases count with
  | zero =>
      exact ⟨fun _ ↦ inputs, rfl, fun _ _ ↦ nonempty,
        by intros; omega, by intros; omega, by intros; omega⟩
  | succ count =>
      obtain ⟨cursors, origin, invariants, steps⟩ :=
        through d env ctx counter binder scalars values count
        unused counterUnused counterRecords counterBase recordFree baseFree
        (fun i inside ↦ ready i (by omega)) fresh data positive rounds
        (fun i inside ↦ held i (by omega)) (fun i inside ↦ names i (by omega)) fuel
        (fun i inside ↦ ordered i (by omega)) inputs nonempty valid floors tracked
      obtain ⟨after, replay, finalValid, finalFloors, histories⟩ := d.correct_histories_context
        (environment env counter binder count (values count))
        (context ctx counter binder count (values count)) (cursors count)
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

#verify_clean step
#verify_clean through
#verify_clean complete

end FormalRV.Compile.RecordCompilerPairSchedule
