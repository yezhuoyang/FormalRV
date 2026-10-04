import FormalRV.Compile.Target.SparseReplayFuel
import FormalRV.Examples.CompilerExport.GeneratedRetainedCallLink
import FormalRV.Examples.CompilerExport.GeneratedRetainedSourceLink

/-! The original retained wrapper suffix inherits the compiler-generated final state and
histories. Target decoding and replay matching are both conclusions, uniformly in i and at
all sufficient source and target call depths. -/
namespace FormalRV.CompilerExportTests.GeneratedRetainedCallReplay

open FormalRV.Compile
open CallReturnFixture (source target)
open CallReturnCorrect (env context before)
open GeneratedCallEntry (cfg offset)
open GeneratedCallContinuation (compiled initial)
open GeneratedRetainedSourceLink (suffix)
open GeneratedRetainedCallLink (certificate emitted)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem histories (n : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code target.mergedDecls [before n]
      (SourceExecution.expand source.gadgets 2 (context n) suffix)
      (DynamicPreparationMatch.spine (certificate n).tree) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset 0 (env n) (context n)
        (compiled n).output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg (env n) offset
        (compiled n).output.after.core c) ∧
      (∀ c ∈ after, RecursiveRecordSummary.Tracks (env n)
        (compiled n).output.after.records c.records) := by
  obtain ⟨after, replay, valid, floors, extensions, _⟩ := (compiled n).histories
    (context n) [before n] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ GeneratedCallEntry.prefix_valid n)
    (fun c member ↦ List.mem_singleton.mp member ▸ GeneratedCallEntry.prefix_floors n)
    (fun c member ↦ List.mem_singleton.mp member ▸
      RecordContextLowering.initial_tracked (GeneratedCallEntry.prefix_valid n))
    (GeneratedCallContinuation.prefix_ready n) (by decide) (by decide) (by decide) (by decide)
    (GeneratedCallEntry.caller_names n) 0
  have actualSource := SourceReplayTransport.replay (GeneratedRetainedSourceLink.related n) replay
  refine ⟨after, TargetReplayTransport.replay actualSource
    (GeneratedRetainedCallLink.compatible n), valid, floors, ?_⟩
  intro c member
  obtain ⟨original, present, extension⟩ := extensions c member
  have same := List.mem_singleton.mp present
  subst original
  exact extension.tracks
    (RecordContextLowering.initial_tracked (GeneratedCallEntry.prefix_valid n))

theorem certifies (n sourceFuel : Nat) (enough : 2 ≤ sourceFuel) :
    ∃ replay, SparseReplay.certifyAll cfg.code target.mergedDecls [before n]
      (SourceExecution.expand source.gadgets sourceFuel (context n) suffix)
      (certificate n).tree = some replay ∧
      (∀ c ∈ replay.after, ScopedSparseReplay.Invariant cfg offset 0 (env n) (context n)
        (compiled n).output.after.core c) ∧
      (∀ c ∈ replay.after, ScopedResourceContext.Invariant cfg (env n) offset
        (compiled n).output.after.core c) ∧
      (∀ c ∈ replay.after, RecursiveRecordSummary.Tracks (env n)
        (compiled n).output.after.records c.records) ∧
      ∀ budget calls, 16 ≤ budget → 2 ≤ calls →
        GuardedTargetExecution.expand target.gadgets budget calls
          (GeneratedCallFrames.context n) emitted = .ok (certificate n).tree := by
  obtain ⟨after, matched, valid, floors, records⟩ := histories n
  have stable := SourceFuel.expand_le source.gadgets (context n) suffix
    (SparseReplayFuel.replay matched (by simp)) enough
  have larger := stable.symm ▸ matched
  obtain ⟨replay, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after larger (by simp))
  exact ⟨replay, accepted, ending.symm ▸ valid, ending.symm ▸ floors,
    ending.symm ▸ records, fun budget calls enoughBudget enoughCalls ↦
      TargetFuel.expand_le _ _ _ enoughBudget enoughCalls (certificate n).expands⟩

#verify_clean histories
#verify_clean certifies

end FormalRV.CompilerExportTests.GeneratedRetainedCallReplay
