import FormalRV.Compile.Lowering.Loops.CompiledLoopExit
import FormalRV.Examples.CompilerExport.ConstructedPreparationLoop

/-! The actual LoopGap body returns to its enclosing scalar scope with a generated allocation
state. Its two branch-local preparations remain uncertainty barriers. Caller-read controls
exercise unrelated slots, overwritten slots, statically empty loops and folded CCZ offsets. -/
namespace FormalRV.CompilerExportTests.ConstructedLoopExit

open FormalRV.Compile
open GuardedPreparationCursor (Cursor)
open ConstructedPreparationLoop (cfg environment body position start result bodyEnv bodyCtx)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def after := LoopExitPosition.close "i" (.lit 0) (.var "n") start

def barriers (older : List SymbolicPorts.Export) :=
  LoopPortReturn.summary (.lit 0) (.var "n") start result.after older

/-- The generated caller state is proved valid for every parameter and source fuel. -/
theorem enclosing (n fuel : Nat) : ∃ outputs,
    SparseReplay.Derivation cfg.code LoopGapFixture.target.mergedDecls [({} : Cursor)]
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext (environment n))
        (.forRange "i" (.lit 0) (.var "n") body))
      (DynamicPreparationMatch.spine
        (CompiledLoopSyntax.tree cfg (environment n) "i" (.lit 0) (.var "n") result.output))
      outputs ∧ ∀ c ∈ outputs, HierarchicalLowering.SparseInvariant cfg (environment n)
        (CheckedExecution.sourceContext (environment n)) after c := by
  have proof := CompiledLoopExit.correct cfg (environment n) "i" (.lit 0) (.var "n")
    (.lit 0) (.var "n") rfl rfl [] body {} position 0 fuel LoopGapFixture.target.mergedDecls
    result ConstructedPreparationLoop.lowered rfl rfl (by decide +kernel) (by decide +kernel)
    (fun i _ ↦ ConstructedPreparationLoop.conditions n i)
    (fun i _ ↦ ConstructedPreparationLoop.fresh n i)
    (fun i _ ↦ ConstructedPreparationLoop.room n i) [({} : Cursor)] (by simp)
    (by intro c member; obtain rfl := List.mem_singleton.mp member
        exact ConstructedPreparationLoop.initial n)
    [] (by intro c _; exact RecordFamilies.Tracks.empty _ _)
    (by intro c _; exact SymbolicPorts.Tracks.empty _ _ _)
  obtain ⟨outputs, replay, valid, records, ports⟩ := proof
  exact ⟨outputs, replay, valid⟩

theorem reserved (n : Nat) : (environment n).eval after.bindings.next = n * 2 := by
  rfl

theorem branch_barriers : barriers [] =
    [.barrier (some (.lit 0)), .barrier (some (.lit 0))] := rfl

theorem unaffected_import : SymbolicPorts.resolve (.lit 9)
    (barriers [.prepared (.lit 9) (.lit 7)]) = .ok (.lit 7) := by decide +kernel

theorem stale_import_refused : SymbolicPorts.resolve (.lit 0)
    (barriers [.prepared (.lit 0) (.lit 7)]) = .error () := rfl

theorem definite_replacement : SymbolicPorts.resolve (.lit 0)
    (.prepared (.lit 0) (.lit 9) :: barriers [.prepared (.lit 0) (.lit 7)]) =
      .ok (.lit 9) := rfl

theorem statically_empty : LoopPortReturn.summary (.lit 0) (.lit 0) start result.after
    [.prepared (.lit 0) (.lit 7)] = [.prepared (.lit 0) (.lit 7)] := rfl

theorem folded_offset : LoopPortReturn.escape
    (.prepared (.add (.lit 1) (.lit 1)) (.lit 8)) = .barrier (some (.lit 2)) := rfl

theorem symbolic_slot_refused : SymbolicPorts.resolve (.lit 9)
    [LoopPortReturn.escape (.prepared (.var "i") (.lit 8)),
      .prepared (.lit 9) (.lit 7)] = .error () := rfl

theorem skipped_preparation : SymbolicPorts.Represents (environment 0) "LogicalAncilla"
    (.barrier (some (.lit 0))) [] := by simp [SymbolicPorts.Represents]

theorem reversed_terminal :
    ArtifactSurface.foldIndex (LoopExitPosition.terminal (.lit 5) (.lit 2)) = .lit 5 := rfl

#verify_clean enclosing
#verify_clean reserved
#verify_clean branch_barriers
#verify_clean unaffected_import
#verify_clean stale_import_refused
#verify_clean definite_replacement
#verify_clean statically_empty
#verify_clean folded_offset
#verify_clean symbolic_slot_refused
#verify_clean skipped_preparation
#verify_clean reversed_terminal

end FormalRV.CompilerExportTests.ConstructedLoopExit