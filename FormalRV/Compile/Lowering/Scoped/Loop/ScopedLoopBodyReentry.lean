import FormalRV.Compile.Lowering.Scoped.EffectLoop.ScopedEffectLoopEntry
import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveCorrect
import FormalRV.Compile.Lowering.Scoped.Placed.PlacedRecursiveHistory
import FormalRV.Compile.Lowering.Walk.SparseSourceEffects

/-!
# Safe body reentry from inferred source effects

This module constructs safe body reentry from inferred source `effects` and accepted common scoped lowering:
the executable entry `lower` masks imports before lowering. `initial`, `correct` and `correct_placed` derive
the exit branches, effect preservation, returned contexts and allocation coverage from that same receipt.
-/

namespace FormalRV.Compile.ScopedLoopBodyReentry

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSequenceRecords (State)
open ScopedSparseReplay (Invariant)
open ScopedEffectLoopEntry (entry)

def effects (gadgets : PPMGadgetEnv) (source : QParamPPMAST) : SourceEffects.Flags :=
  SourceEffects.body (EffectInference.lookup (EffectInference.infer gadgets)) source

def lower (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (depth serial : Nat) (gadgets : PPMGadgetEnv) (imports position : State)
    (source : QParamPPMAST) :
    Except Unit (Σ output : ScopedRecursiveLowering.Output,
      ScopedRecursiveLowering.Lowered cfg depth serial
        (entry (effects gadgets source) imports position) source output) :=
  ScopedRecursiveLowering.lowerWithScope cfg scope depth serial
    (entry (effects gadgets source) imports position) source

theorem initial (cfg : LocalLowering.Config) (env : Environment) (ctx : Instrument.Context)
    (gadgets : PPMGadgetEnv) (source : QParamPPMAST)
    (offset : ProgramRelocation.Offsets) (above : Nat) (imports position : State) (cursor : Cursor)
    (valid : Invariant cfg offset above env ctx imports cursor)
    (floors : ScopedResourceContext.Invariant cfg env offset imports cursor)
    (ordered : ReservationTraversal.Ordered
      (ScopedResourceWindows.bases env offset (ScopedResourceWindows.position imports))
      (ScopedResourceWindows.bases env offset (ScopedResourceWindows.position position))) :
    Invariant cfg offset above env ctx (entry (effects gadgets source) imports position) cursor ∧
      ScopedResourceContext.Invariant cfg env offset
        (entry (effects gadgets source) imports position) cursor :=
  ScopedEffectLoopEntry.restore cfg env ctx (effects gadgets source) offset above imports imports
    position cursor cursor valid valid floors (SourceEffects.Keeps.refl _ _) ordered

theorem correct_placed (d : ScopedRecursiveLowering.Lowered cfg depth serial before source output)
    (env : Environment) (ctx : Instrument.Context) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (offset : ProgramRelocation.Offsets) (above : Nat) (cursors : List Cursor)
    (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (ready : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) (names : ChoiceSpine.Fresh env) :
    let returned := entry (effects gadgets source) before output.after
    ∃ after, SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree offset above env)) after ∧
      PlacedAllocation.Ready env offset.logical above output.after.position.bindings ∧
      PlacedAllocation.Ready env offset.logical above returned.position.bindings ∧
      ∀ c ∈ after,
        Invariant cfg offset above env ctx output.after c ∧
        ScopedResourceContext.Invariant cfg env offset output.after c ∧
        Invariant cfg offset above env ctx returned c ∧
        ScopedResourceContext.Invariant cfg env offset returned c := by
  obtain ⟨after, replay, exiting, resources, _⟩ :=
    PlacedRecursiveHistory.correct_histories d env ctx cursors nonempty valid floors ready fresh
      data positive rounds conditions names
    (gadgets := gadgets) (fuel := fuel)
  have branches := SparseSourceEffects.inferred replay
  obtain ⟨newer, shape⟩ := d.ports
  have readyAfter := PlacedRecursiveAllocation.ready d ready fresh
  refine ⟨after, replay, readyAfter, ScopedEffectLoopEntry.ready readyAfter shape fresh, ?_⟩
  intro c member
  obtain ⟨input, inputMember, kept⟩ := branches c member
  have returned := ScopedEffectLoopEntry.restore cfg env ctx (effects gadgets source) offset above
    before output.after output.after input c (valid input inputMember) (exiting c member)
    (resources c member) kept (ReservationTraversal.Ordered.refl _)
  exact ⟨exiting c member, resources c member, returned⟩

theorem correct (d : ScopedRecursiveLowering.Lowered cfg depth serial before source output)
    (env : Environment) (ctx : Instrument.Context) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (offset : ProgramRelocation.Offsets) (above : Nat) (cursors : List Cursor)
    (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) (names : ChoiceSpine.Fresh env) :
    let returned := entry (effects gadgets source) before output.after
    ∃ after, SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree offset above env)) after ∧
      ScopedAllocationContext.Allocated env above depth returned.position.bindings ∧
      OriginAllocationLedger.Imports env above offset.logical returned.position.bindings.ledger ∧
      ∀ c ∈ after,
        Invariant cfg offset above env ctx output.after c ∧
        ScopedResourceContext.Invariant cfg env offset output.after c ∧
        Invariant cfg offset above env ctx returned c ∧
        ScopedResourceContext.Invariant cfg env offset returned c := by
  obtain ⟨after, replay, _, returned, branches⟩ := correct_placed d env ctx gadgets fuel
    offset above cursors nonempty valid floors (PlacedAllocation.of_scoped allocated imports fresh)
    fresh data positive rounds conditions names
  exact ⟨after, replay, returned.allocated fresh, d.imports imports fresh, branches⟩

#verify_clean lower
#verify_clean initial
#verify_clean correct_placed
#verify_clean correct

end FormalRV.Compile.ScopedLoopBodyReentry
