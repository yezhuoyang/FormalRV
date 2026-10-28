import FormalRV.Compile.Lowering.RecordCompiler.Call.CallBodyContinuation
import FormalRV.Examples.CompilerExport.GeneratedCallEntry

/-! Resume compilation of the actual CallReturn continuation after constructing refresh's
returned caller state. The nested wrapper itself remains the separate retained-call gate. -/
namespace FormalRV.CompilerExportTests.GeneratedCallContinuation

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (idxVar)
open GuardedPreparationCursor (Cursor)
open GeneratedCallEntry (cfg offset compiledPrefix args callerRecords)
open CallReturnCorrect (env context before)
open CallReturnFixture (source target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def initial : RecordContextLowering.State :=
  RecordContextLowering.initial offset 0 compiledPrefix.1.after

def rest : QParamPPMAST := match source.progBody with
  | some (.app _ (.app _ (.app _ tail))) => tail
  | _ => .nop

def callCandidate (n : Nat) := CallBodyStateReturn.generate cfg offset 0 2 0 (env n)
  initial.core source.gadgets target.mergedDecls "refresh" args

theorem call_accepted (n : Nat) : (callCandidate n).isSome = true := rfl

#verify_clean call_accepted

def call (n : Nat) := (callCandidate n).get (call_accepted n)

def returned (n : Nat) := CallBodyStateReturn.returned (call n).result initial.records

theorem returned_same (n : Nat) : returned n = returned 0 := rfl

#verify_clean returned_same

def continuationCandidate (n : Nat) := RecursiveRecordCompiler.lower cfg [] offset 0 2
  1 (returned n) source.gadgets target.mergedDecls rest

theorem continuation_accepted (n : Nat) : (continuationCandidate n).isSome = true := by
  rw [continuationCandidate, returned_same]
  decide +kernel

#verify_clean continuation_accepted

def continuation (n : Nat) := (continuationCandidate n).get (continuation_accepted n)

def compiled (n : Nat) : CallBodyContinuation.Result cfg offset 0 2 0 (env n) initial
    source.gadgets target.mergedDecls "refresh" args rest :=
  ⟨call n, (continuation n).1, (continuation n).2⟩

theorem combined_accepted (n : Nat) :
    (CallBodyContinuation.generate cfg offset 0 2 0 (env n) initial source.gadgets
      target.mergedDecls "refresh" args rest).isSome = true := by
  have generated := CallBodyContinuation.generate_some (before := initial) (call n)
    (continuation n) (Option.some_get (call_accepted n)).symm
      (Option.some_get (continuation_accepted n)).symm
  rw [generated]
  rfl

#verify_clean combined_accepted

theorem output_same (n : Nat) : (continuation n).1 = (continuation 0).1 := by
  simp only [continuation, continuationCandidate, returned_same]

#verify_clean output_same

theorem returned_counters (n : Nat) :
    ScopedResourceWindows.bases (env n) offset (ScopedResourceWindows.position (returned n).core) =
      ⟨6, 4, 0, 4⟩ := by
  rw [returned_same]
  rfl

#verify_clean returned_counters

theorem rendered_continuation :
    (compiled 0).output.instructions.flatMap (ArtifactSurface.program 0) =
      (target.body.spine.drop 11).flatMap (ArtifactSurface.program 0) := by
  decide +kernel

#verify_clean rendered_continuation

theorem prefix_ready (n : Nat) : PlacedAllocation.Ready (env n) offset.logical 0
    compiledPrefix.1.after.position.bindings :=
  PlacedSequenceReplay.ready compiledPrefix.2 (CallEntryState.ready (env n) offset 0) (by decide)

#verify_clean prefix_ready

theorem certifies (n fuel : Nat) :
    PlacedAllocation.Ready (env n) offset.logical 0
      (compiled n).output.after.core.position.bindings ∧
    ∃ certificate, SparseReplay.certifyAll cfg.code target.mergedDecls [before n]
      (SourceExecution.expand source.gadgets (fuel + 1) (context n)
        (.app (.call "refresh" args (.gen (.var idxVar))) rest)) (compiled n).tree =
          some certificate ∧
      (∀ c ∈ certificate.after, ScopedSparseReplay.Invariant cfg offset 0 (env n) (context n)
        (compiled n).output.after.core c) ∧
      (∀ c ∈ certificate.after, ScopedResourceContext.Invariant cfg (env n) offset
        (compiled n).output.after.core c) ∧
      (∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks (env n)
        (compiled n).output.after.records c.records) :=
  (compiled n).certifies (context n) [before n] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ GeneratedCallEntry.prefix_valid n)
    (fun c member ↦ List.mem_singleton.mp member ▸ GeneratedCallEntry.prefix_floors n)
    (fun c member ↦ List.mem_singleton.mp member ▸
      RecordContextLowering.initial_tracked (GeneratedCallEntry.prefix_valid n))
    (prefix_ready n) (by decide) (by decide) (by decide) (by decide)
    (GeneratedCallEntry.caller_names n) fuel

#verify_clean certifies

end FormalRV.CompilerExportTests.GeneratedCallContinuation
