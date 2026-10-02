import FormalRV.Compile.RecordCompilerDescendingReturn
import FormalRV.Examples.CompilerExport.GeneratedDescendingResources

/-! Whole-source replay for the actual descending-resource fixture, including its continuation.
The descending caller return and following compiler receipt are constructed automatically.
The emitted loop decoder remains a separate obligation; this is not a whole-file quantum proof. -/
namespace FormalRV.CompilerExportTests.GeneratedDescendingReturn

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)
open DescendingResourcesFixture (target)
open GeneratedDescendingResources (source body start)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 200000

def candidate := RecordCompilerDescendingReturn.lower cfg [] offset 0 2 0 start []
  target.mergedDecls "i" (.var "n") body (fun before ↦ RecursiveRecordCompiler.lower cfg
    [⟨"i", .lit 0, .var "n"⟩] offset 0 2 0 before [] target.mergedDecls body)

theorem accepted : candidate.isSome = true := by decide +kernel

def compiled := candidate.get accepted

def continuation : QParamPPMAST := match source with
  | .app _ following => following
  | _ => .nop

def returned := RecordCompilerDescendingReturn.after compiled 1

def following := RecursiveRecordCompiler.lower cfg [] offset 0 1 compiled.body.body.nextName
  returned [] target.mergedDecls continuation

theorem continuation_accepted : following.isSome = true := by decide +kernel

def next := following.get continuation_accepted

def targetTree (env : Environment) := TargetContinuation.attach
  (RecordCompilerDescendingExecution.tree compiled.body.lowered env "i" (.var "n"))
  (next.2.tree env)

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
  obtain ⟨middle, loopReplay, middleValid, middleFloors, middleRecords, _⟩ :=
    RecordCompilerDescendingReturn.correct compiled env (CheckedExecution.sourceContext env)
      (.var "n") rfl allocation (by decide) (by decide) (by decide)
      (by simp [SymbolicSelectorRange.Holds]) (ScopedLoopExit.initial_names n) [{}] (by simp)
      (fun c member ↦ List.mem_singleton.mp member ▸ initial)
      (fun c member ↦ List.mem_singleton.mp member ▸ initialFloors)
      (fun c member ↦ List.mem_singleton.mp member ▸ initialTracked) fuel 1
  have returnedReady := RecordCompilerDescendingReturn.ready compiled 1 env (by decide) allocation
  have middleTracked (c : Cursor) (member : c ∈ middle) :
      RecursiveRecordSummary.Tracks env returned.records c.records := by
    obtain ⟨before, present, history⟩ := middleRecords c member
    exact history.tracks (List.mem_singleton.mp present ▸ initialTracked)
  obtain ⟨outputs, nextReplay, _, _, nextRecords, _⟩ := next.2.correct_context env
    (CheckedExecution.sourceContext env) middle (loopReplay.nonempty (by simp))
    middleValid middleFloors middleTracked returnedReady (by decide) (by decide) (by decide)
    (by decide) (by simp [SymbolicSelectorRange.Holds]) (ScopedLoopExit.initial_names n) fuel
  have combined : SparseReplay.Derivation cfg.code target.mergedDecls [{}]
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext env) source)
      (DynamicPreparationMatch.spine (targetTree env)) outputs := by
    simpa only [targetTree, TargetContinuation.spine_attach, SourceComposition.expansion,
      SourceExecution.expandBody] using SparseReplay.Derivation.seq loopReplay nextReplay
  obtain ⟨certificate, checked, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after combined (by simp))
  exact ⟨certificate, checked, ending.symm ▸ nextRecords⟩

#verify_clean accepted
#verify_clean continuation_accepted
#verify_clean certified

end FormalRV.CompilerExportTests.GeneratedDescendingReturn
