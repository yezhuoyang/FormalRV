import FormalRV.Compile.Lowering.Loops.CompiledLoopContext
import FormalRV.Examples.CompilerExport.ConstructedLoopExit
import FormalRV.Examples.CompilerExport.ConstructedRecordLoop

/-! Actual LoopGap and MixedLoopRecords bodies return a joint context for arbitrary parameters.
The returned family supplies later source record reads; port compression keeps overlapping
writes and unrelated imported bindings exact. -/
namespace FormalRV.CompilerExportTests.ConstructedLoopContext

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open GuardedPreparationCursor (Cursor)
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace Preparation
open ConstructedPreparationLoop (cfg environment body position start result)

def state := CompiledLoopContext.close "i" (.lit 0) (.var "n") start result.after [] []

theorem enclosing (n fuel : Nat) : ∃ outputs,
    SparseReplay.Derivation cfg.code LoopGapFixture.target.mergedDecls [({} : Cursor)]
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext (environment n))
        (.forRange "i" (.lit 0) (.var "n") body))
      (DynamicPreparationMatch.spine
        (CompiledLoopSyntax.tree cfg (environment n) "i" (.lit 0) (.var "n") result.output))
      outputs ∧ ∀ c ∈ outputs, FamilySparseContext.Invariant cfg (environment n)
        (CheckedExecution.sourceContext (environment n)) state c := by
  have proof := CompiledLoopContext.correct cfg (environment n) "i" (.lit 0) (.var "n")
    (.lit 0) (.var "n") rfl rfl [] body {} position 0 fuel LoopGapFixture.target.mergedDecls
    result ConstructedPreparationLoop.lowered rfl rfl (by decide +kernel) (by decide +kernel)
    (fun i _ ↦ ConstructedPreparationLoop.conditions n i)
    (fun i _ ↦ ConstructedPreparationLoop.fresh n i)
    (fun i _ ↦ ConstructedPreparationLoop.room n i) [({} : Cursor)] (by simp)
    (by intro c member; obtain rfl := List.mem_singleton.mp member
        exact ConstructedPreparationLoop.initial n)
    [] (by intro c _; exact RecordFamilies.Tracks.empty _ _)
    (by intro c _; exact SymbolicPorts.Tracks.empty _ _ _)
  exact proof

theorem reserved (n : Nat) : (environment n).eval state.bindings.next = n * 2 := rfl

theorem returned_ports : state.bindings.ports =
    [.barrier (some (.lit 0)), .barrier (some (.lit 0))] := rfl

#verify_clean enclosing
#verify_clean reserved
#verify_clean returned_ports
end Preparation

namespace Records
open MixedLoopRecords (cfg environment oldM oldC producerBody)
open ConstructedRecordLoop (imports position start result lowered imports_free conditions
  computed_room initial prefix_family)

def state := CompiledLoopContext.close "i" (.lit 1) (.add (.var "n") (.lit 1))
  start result.after imports.bindings.ports [.scalar oldC, .scalar oldM]

theorem summarized (n fuel : Nat) : ∃ outputs,
    SparseReplay.Derivation cfg.code MixedLoopRecordsFixture.target.mergedDecls
      [LoopRecordReentry.after]
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext (environment n))
        (.forRange "i" (.lit 1) (.add (.var "n") (.lit 1)) producerBody))
      (DynamicPreparationMatch.spine (CompiledLoopSyntax.tree cfg (environment n) "i" (.lit 1)
        (.add (.var "n") (.lit 1)) result.output)) outputs ∧
    ∀ c ∈ outputs, FamilySparseContext.Invariant cfg (environment n)
      (CheckedExecution.sourceContext (environment n)) state c := by
  have proof := CompiledLoopContext.correct cfg (environment n) "i" (.lit 1)
    (.add (.var "n") (.lit 1)) (.lit 1) (.add (.var "n") (.lit 1)) rfl rfl [] producerBody
    imports position 0 fuel MixedLoopRecordsFixture.target.mergedDecls result lowered imports_free
    rfl (by decide +kernel) (by decide +kernel) (fun i _ ↦ conditions n i)
    (fun i _ ↦ LoopRecordReentry.body_fresh n i)
    (fun i hi ↦ computed_room n i (by simpa using! hi)) [LoopRecordReentry.after]
    (by simp) (by intro c member; obtain rfl := List.mem_singleton.mp member; exact initial n)
    [.scalar oldC, .scalar oldM]
    (by intro c member; obtain rfl := List.mem_singleton.mp member; exact prefix_family n)
    (by intro c _; exact SymbolicPorts.Tracks.empty _ _ _)
  exact proof

theorem family_preserves_m (n : Nat) :
    SymbolicLoopRecords.resolve
      (ConstructedRecordLoop.returnedFamily.context (environment n))
      ConstructedRecordLoop.returnedFamily.sites ConstructedRecordLoop.returnedFamily.entry
      .m 0 = .ok none := by
  change (if n = 0 then .ok none else if n = 1 then .ok none else .ok none :
    Except Unit (Option TargetExecution.Pair)) = _
  split
  · rfl
  · split <;> rfl

theorem selector_m (n : Nat) :
    RecordFamilies.resolve (environment n) .m (.lit 0) state.bindings.records =
      .ok (some (0, 2)) := by
  change (do
    let selected ← RecordFamilies.readOne (environment n) .m (.lit 0)
      (.loop ConstructedRecordLoop.returnedFamily)
    match selected with
    | some pair => .ok (some pair)
    | none =>
        RecordFamilies.resolve (environment n) .m (.lit 0) [.scalar oldC, .scalar oldM]) = _
  have zero : (environment n).eval (.lit 0) = 0 := rfl
  simp only [RecordFamilies.readOne, zero, family_preserves_m, Except.bind, Bind.bind,
    Except.pure, Pure.pure, Option.map_none]
  rfl

theorem caller_read (n : Nat) (cursor : Cursor)
    (valid : FamilySparseContext.Invariant cfg (environment n)
      (CheckedExecution.sourceContext (environment n)) state cursor) :
    cursor.records.lookup .m 0 = some (0, 2) :=
  valid.selector .m (.lit 0) oldM.band (selector_m n)

theorem newest_record : ∀ n : Fin 4,
    RecordFamilies.resolve (environment n) .c (.lit 3) state.bindings.records =
      .ok (some (if n.val = 0 then (2, 4) else (4, 6))) := by decide +kernel

#verify_clean summarized
#verify_clean family_preserves_m
#verify_clean selector_m
#verify_clean caller_read
#verify_clean newest_record
end Records

namespace Overlap

def writes : List PortHistory.Write :=
  [⟨1, "LogicalAncilla", 8, 0⟩, ⟨0, "LogicalAncilla", 7, 0⟩,
    ⟨1, "LogicalAncilla", 6, 0⟩]

def markers : List (Option IdxExpr) := [some (.lit 0), some (.lit 1), some (.lit 0)]

theorem exact_map (initial : PortHistory.Map) :
    PortHistory.apply (SymbolicPorts.history (PortBarrierCollapse.pack {} markers writes)) initial =
      PortHistory.apply writes initial := by
  apply PortBarrierCollapse.pack_exact
  simp [writes, markers, PortBarrierCollapse.accepts, TranslationValidation.Environment.eval,
    nexpr_eval]

theorem newest_wins (initial : PortHistory.Map) :
    PortHistory.apply (SymbolicPorts.history (PortBarrierCollapse.pack {} markers writes))
      initial 1 =
      some ("LogicalAncilla", 8, 0) := by rw [exact_map]; rfl

theorem unrelated (initial : PortHistory.Map) :
    PortHistory.apply (SymbolicPorts.history (PortBarrierCollapse.pack {} markers writes))
      initial 9 =
      initial 9 := by rw [exact_map]; rfl

#verify_clean exact_map
#verify_clean newest_wins
#verify_clean unrelated
end Overlap

end FormalRV.CompilerExportTests.ConstructedLoopContext
