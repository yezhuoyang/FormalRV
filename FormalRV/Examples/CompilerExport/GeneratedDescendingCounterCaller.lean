import FormalRV.Examples.CompilerExport.GeneratedDescendingCounterReplay

/-! Complete source replay and emitted decoding for a generated program matching the saved
fixture's surface. The body receipt uses the real ascending allocation counter. Magic delivery,
loop return and the record-reading caller are composed without intermediate-state assumptions.
The independent exporter/raw-text association remains a separate boundary. -/
namespace FormalRV.CompilerExportTests.GeneratedDescendingCounterCaller

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)
open DescendingReturnFixture (target)
open CheckedDescendingReturn (source)
open GeneratedDescendingCaller (first hi continuation)
open GeneratedDescendingCounter (compiled rendered)
open GeneratedDescendingCounterReplay (returned)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

def following := RecursiveRecordCompiler.lower cfg [] offset 0 1 compiled.1.nextName
  returned [] target.mergedDecls continuation

theorem continuation_accepted : following.isSome = true := by decide +kernel

def next := following.get continuation_accepted

def instructions := first.1.instructions ++
  ([DescendingCounterSyntax.program compiled.1.instructions "rv_d0" "i" hi] ++ next.1.instructions)

def targetTree (env : Environment) := TargetContinuation.attach (first.2.tree env)
  (TargetContinuation.attach (DescendingCounterSyntax.tree compiled.2 env "rv_d0" "i" hi)
    (next.2.tree env))

theorem emitted_surface : rendered (ScopedControlLowering.pack instructions) =
    rendered target.body := by decide +kernel

noncomputable def decoding (env : Environment) (fuel : Nat) :
    TargetComposition.Derivation target.gadgets
      (first.2.budget + (compiled.2.budget + 3 + next.2.budget)) fuel
      (RelocatedSurgerySyntax.context env) instructions (targetTree env) :=
  TargetContinuation.append (first.2.decoding env target.gadgets fuel)
    (TargetContinuation.append (GeneratedDescendingCounter.decoding env fuel)
      (next.2.decoding env target.gadgets fuel))

theorem certified (n fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code target.mergedDecls [{}]
        (SourceExecution.expand [] fuel
          (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) source)
        (targetTree (ScopedLoopExit.environment n)) = some certificate ∧
      (∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks (ScopedLoopExit.environment n)
        next.1.after.records c.records) := by
  let env := ScopedLoopExit.environment n
  have initial := ScopedLoopExit.initial n
  have initialFloors := ScopedLoopExit.initial_floors n
  have initialTracked := RecordContextLowering.initial_tracked initial
  have allocation : PlacedAllocation.Ready env offset.logical 0 empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  obtain ⟨entered, prefixReplay, entryValid, entryFloors, entryTracked, _⟩ :=
    first.2.correct_context env (CheckedExecution.sourceContext env) [{}] (by simp)
      (fun c member ↦ List.mem_singleton.mp member ▸ initial)
      (fun c member ↦ List.mem_singleton.mp member ▸ initialFloors)
      (fun c member ↦ List.mem_singleton.mp member ▸ initialTracked)
      allocation (by decide) (by decide) (by decide) (by decide)
      (by simp [SymbolicSelectorRange.Holds]) (ScopedLoopExit.initial_names n) fuel
  have entryReady := first.2.ready env allocation (by decide)
  obtain ⟨middle, loopReplay, middleRecords, middleValid, middleFloors⟩ :=
    GeneratedDescendingCounterReplay.replay env entered (prefixReplay.nonempty (by simp))
      entryValid entryFloors entryTracked (ScopedLoopExit.initial_names n) fuel
  have returnedReady := GeneratedDescendingCounterReplay.returned_ready env
  have middleTracked (c : Cursor) (member : c ∈ middle) :
      RecursiveRecordSummary.Tracks env returned.records c.records := by
    obtain ⟨before, present, history⟩ := middleRecords c member
    exact history.tracks (entryTracked before present)
  obtain ⟨outputs, nextReplay, _, _, nextRecords, _⟩ := next.2.correct_context env
    (CheckedExecution.sourceContext env) middle
    (loopReplay.nonempty (prefixReplay.nonempty (by simp)))
    middleValid middleFloors middleTracked returnedReady (by decide) (by decide) (by decide)
    (by decide) (by simp [SymbolicSelectorRange.Holds]) (ScopedLoopExit.initial_names n) fuel
  have combined : SparseReplay.Derivation cfg.code target.mergedDecls [{}]
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext env) source)
      (DynamicPreparationMatch.spine (targetTree env)) outputs := by
    simpa only [targetTree, TargetContinuation.spine_attach, SourceComposition.expansion,
      SourceExecution.expandBody] using
      SparseReplay.Derivation.seq prefixReplay (SparseReplay.Derivation.seq loopReplay nextReplay)
  obtain ⟨certificate, checked, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after combined (by simp))
  exact ⟨certificate, checked, ending.symm ▸ nextRecords⟩

/-- One endpoint ties the source checker to decoding of the same generated instruction list. -/
theorem certified_emitted (n sourceFuel targetFuel : Nat) :
    ∃ certificate,
      GuardedTargetExecution.expand target.gadgets
        (first.2.budget + (compiled.2.budget + 3 + next.2.budget)) targetFuel
        (RelocatedSurgerySyntax.context (ScopedLoopExit.environment n)) instructions =
          .ok (targetTree (ScopedLoopExit.environment n)) ∧
      SparseReplay.certifyAll cfg.code target.mergedDecls [{}]
        (SourceExecution.expand [] sourceFuel
          (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) source)
        (targetTree (ScopedLoopExit.environment n)) = some certificate ∧
      (∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks (ScopedLoopExit.environment n)
        next.1.after.records c.records) := by
  obtain ⟨certificate, checked, tracked⟩ := certified n sourceFuel
  exact ⟨certificate, (decoding (ScopedLoopExit.environment n) targetFuel).expands,
    checked, tracked⟩

#verify_clean continuation_accepted
#verify_clean emitted_surface
#verify_clean decoding
#verify_clean certified
#verify_clean certified_emitted

end FormalRV.CompilerExportTests.GeneratedDescendingCounterCaller
