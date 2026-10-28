import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopBodyReentry
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopBinderContext
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopIterations

/-!
# Iterations of writing and preparing scoped loop bodies

This module lets writing and preparing scoped loop bodies reenter through their inferred effect mask: the
accepted body constructs every exit branch (`step`, `histories`), idempotent masking restores the next body's
imports (`start`, `ports_restored`, `records_restored`), and resource ordering advances the iteration without
losing active cursor history. `step_placed`, `step_placed_context`, `histories_placed` and
`histories_placed_context` are the placed variants.
-/

namespace FormalRV.Compile.ScopedEffectLoopIterations

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSparseReplay (Invariant)
open ScopedResourceWindows (bases position)
open ScopedLoopBinderContext (ports records free)
open ScopedLoopIterations (environment context)
open ScopedLoopBodyReentry (effects)
open ScopedEffectLoopEntry (entry)

def start (gadgets : FormalRV.QParamPPM.PPMGadgetEnv) (source : FormalRV.QParamPPM.QParamPPMAST)
    (imports position : ScopedSequenceRecords.State) :=
  entry (effects gadgets source) imports position

theorem ports_restored (gadgets : FormalRV.QParamPPM.PPMGadgetEnv)
    (source : FormalRV.QParamPPM.QParamPPMAST) (imports initial final : ScopedSequenceRecords.State)
    (offset : ProgramRelocation.Offsets) (above : Nat) :
    ports offset above
      (entry (effects gadgets source) (start gadgets source imports initial) final) =
      ports offset above (start gadgets source imports initial) := by
  change ports offset above (entry _ (entry _ _ _) _) = _
  rw [ScopedEffectLoopEntry.entry_idempotent]
  rfl

theorem records_restored (gadgets : FormalRV.QParamPPM.PPMGadgetEnv)
    (source : FormalRV.QParamPPM.QParamPPMAST) (imports initial final : ScopedSequenceRecords.State)
    (offset : ProgramRelocation.Offsets) (above : Nat) :
    records offset above
      (entry (effects gadgets source) (start gadgets source imports initial) final) =
      records offset above (start gadgets source imports initial) := by
  change records offset above (entry _ (entry _ _ _) _) = _
  rw [ScopedEffectLoopEntry.entry_idempotent]
  rfl

theorem step_placed_context (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (ctx : FormalRV.QParamPPM.Instrument.Context) (binder : String) (lower i :
      Nat)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (unused : free binder offset above (start gadgets source imports initial) = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (ready : PlacedAllocation.Ready (environment env binder lower i) offset.logical above
      (start gadgets source imports initial).position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions (environment env binder lower i) offset above decls)
    (names : ChoiceSpine.Fresh (environment env binder lower i))
    (ordered : ReservationTraversal.Ordered
      (bases (environment env binder lower i) offset (position output.after))
      (bases (environment env binder lower (i + 1)) offset
        (position (start gadgets source imports initial))))
    (cursors : List Cursor) (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above (environment env binder lower i)
      (LoopSourceContext.iteration ctx binder lower i) (start gadgets source imports initial) c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg
      (environment env binder lower i) offset (start gadgets source imports initial) c) :
    ∃ after, SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel (LoopSourceContext.iteration ctx binder lower i) source)
      (DynamicPreparationMatch.spine (d.tree offset above (environment env binder lower i))) after ∧
      ∀ c ∈ after,
        Invariant cfg offset above (environment env binder lower (i + 1))
          (LoopSourceContext.iteration ctx binder lower (i + 1)) (start gadgets source imports
            initial) c ∧
        ScopedResourceContext.Invariant cfg (environment env binder lower (i + 1)) offset
          (start gadgets source imports initial) c := by
  obtain ⟨after, replay, _, _, reentered⟩ := ScopedLoopBodyReentry.correct_placed d
    (environment env binder lower i) (LoopSourceContext.iteration ctx binder lower i) gadgets fuel
      offset above
    cursors nonempty valid floors ready fresh data positive rounds conditions names
  refine ⟨after, replay, ?_⟩
  intro c member
  apply ScopedLoopBinderContext.transfer_context env ctx binder (lower + i) (lower + (i + 1)) cfg
    offset above
    (entry (effects gadgets source) (start gadgets source imports initial) output.after)
    (start gadgets source imports initial) c
    (ports_restored _ _ _ _ _ _ _).symm (records_restored _ _ _ _ _ _ _).symm
    (by simpa only [free, ports_restored, records_restored] using unused) baseFree
    ((reentered c member).2.2.1) ((reentered c member).2.2.2) ordered

theorem step_placed (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (binder : String) (lower i : Nat)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (unused : free binder offset above (start gadgets source imports initial) = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (ready : PlacedAllocation.Ready (environment env binder lower i) offset.logical above
      (start gadgets source imports initial).position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions (environment env binder lower i) offset above decls)
    (names : ChoiceSpine.Fresh (environment env binder lower i))
    (ordered : ReservationTraversal.Ordered
      (bases (environment env binder lower i) offset (position output.after))
      (bases (environment env binder lower (i + 1)) offset
        (position (start gadgets source imports initial))))
    (cursors : List Cursor) (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above (environment env binder lower i)
      (context env binder lower i) (start gadgets source imports initial) c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg
      (environment env binder lower i) offset (start gadgets source imports initial) c) :
    ∃ after, SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel (context env binder lower i) source)
      (DynamicPreparationMatch.spine (d.tree offset above (environment env binder lower i))) after ∧
      ∀ c ∈ after,
        Invariant cfg offset above (environment env binder lower (i + 1))
          (context env binder lower (i + 1)) (start gadgets source imports initial) c ∧
        ScopedResourceContext.Invariant cfg (environment env binder lower (i + 1)) offset
          (start gadgets source imports initial) c := by
  exact step_placed_context d env (CheckedExecution.sourceContext env) binder lower i offset above
    unused baseFree ready fresh data positive rounds conditions names ordered cursors nonempty
    valid floors

theorem step (d : ScopedRecursiveLowering.Lowered cfg depth serial
      (start gadgets source imports initial) source output)
    (env : Environment) (binder : String) (lower i : Nat)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (unused : free binder offset above (start gadgets source imports initial) = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (allocated : ScopedAllocationContext.Allocated (environment env binder lower i) above depth
      (start gadgets source imports initial).position.bindings)
    (imported : OriginAllocationLedger.Imports (environment env binder lower i) above
      offset.logical (start gadgets source imports initial).position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions (environment env binder lower i) offset above decls)
    (names : ChoiceSpine.Fresh (environment env binder lower i))
    (ordered : ReservationTraversal.Ordered
      (bases (environment env binder lower i) offset (position output.after))
      (bases (environment env binder lower (i + 1)) offset
        (position (start gadgets source imports initial))))
    (cursors : List Cursor) (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above (environment env binder lower i)
      (context env binder lower i) (start gadgets source imports initial) c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg
      (environment env binder lower i) offset (start gadgets source imports initial) c) :
    ∃ after, SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel (context env binder lower i) source)
      (DynamicPreparationMatch.spine (d.tree offset above (environment env binder lower i))) after ∧
      ∀ c ∈ after,
        Invariant cfg offset above (environment env binder lower (i + 1))
          (context env binder lower (i + 1)) (start gadgets source imports initial) c ∧
        ScopedResourceContext.Invariant cfg (environment env binder lower (i + 1)) offset
          (start gadgets source imports initial) c := by
  exact step_placed d env binder lower i offset above unused baseFree
    (PlacedAllocation.of_scoped allocated imported fresh) fresh data positive rounds conditions
    names ordered cursors nonempty valid floors

theorem histories_placed_context (d : ScopedRecursiveLowering.Lowered cfg depth serial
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
        ih (fun i inside ↦ ready i (by omega))
          (fun i inside ↦ conditions i (by omega)) (fun i inside ↦ names i (by omega))
          (fun i inside ↦ ordered i (by omega))
      obtain ⟨after, replay, reentered⟩ := step_placed_context d env ctx binder lower count offset
        above
        unused baseFree
        (ready count (by omega))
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

theorem histories_placed (d : ScopedRecursiveLowering.Lowered cfg depth serial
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
        (cursors (i + 1)) := by
  exact histories_placed_context d env (CheckedExecution.sourceContext env) binder lower count
    offset above unused baseFree ready fresh data positive rounds conditions names ordered inputs
    nonempty valid floors

theorem histories (d : ScopedRecursiveLowering.Lowered cfg depth serial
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
        (cursors (i + 1)) := by
  exact histories_placed d env binder lower count offset above unused baseFree
    (fun i inside ↦ PlacedAllocation.of_scoped (allocated i inside) (imported i inside) fresh)
    fresh data positive rounds conditions names ordered inputs nonempty valid floors

#verify_clean step_placed_context
#verify_clean histories_placed_context
#verify_clean histories_placed
#verify_clean histories

#verify_clean ports_restored
#verify_clean records_restored
#verify_clean step_placed
#verify_clean step

end FormalRV.Compile.ScopedEffectLoopIterations
