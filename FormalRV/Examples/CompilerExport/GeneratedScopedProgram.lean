import FormalRV.Compile.Lowering.Scoped.Program.ScopedProgramLowering
import FormalRV.Compile.Lowering.Scoped.Program.ScopedProgramRecords
import FormalRV.Examples.CompilerExport.ScopedLoopExit
import FormalRV.Examples.CompilerExport.LoopChoiceContinuationFixture
import FormalRV.Examples.CompilerExport.LoopContinuationFixture
import FormalRV.Examples.CompilerExport.AffineLoopRecordsFixture

/-! Compile the entire actual parsed loop-and-choice continuation through one checked
dispatcher. The proof supplies only the initial state: no manually selected continuation,
loop return state, intermediate ledger or per-block semantic condition is an input. -/
namespace FormalRV.CompilerExportTests.GeneratedScopedProgram

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)

set_option Elab.async false

def source := LoopChoiceContinuationFixture.source.progBody.getD .nop

def candidate := ScopedProgramLowering.lower cfg [] offset 0 1 0 empty []
  LoopChoiceContinuationFixture.target.mergedDecls source

theorem accepted : candidate.isSome = true := by decide +kernel

def compiled := candidate.get accepted

theorem replay (env : Environment) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset 0 env
      (CheckedExecution.sourceContext env) empty c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset empty c)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code LoopChoiceContinuationFixture.target.mergedDecls
      inputs (SourceExecution.expand [] fuel (CheckedExecution.sourceContext env) source)
      (DynamicPreparationMatch.spine (compiled.2.tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset 0 env
        (CheckedExecution.sourceContext env) compiled.1.after c) ∧
      ∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset compiled.1.after c := by
  have ready : PlacedAllocation.Ready env offset.logical 0 empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  exact compiled.2.correct env inputs nonempty valid floors ready (by decide) (by decide)
    (by decide) (by decide) (by simp [SymbolicSelectorRange.Holds]) names fuel

theorem certified_from_empty (n fuel : Nat) :
    (SparseReplay.certifyAll cfg.code LoopChoiceContinuationFixture.target.mergedDecls [{}]
      (SourceExecution.expand [] fuel
        (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) source)
      (compiled.2.tree (ScopedLoopExit.environment n))).isSome = true := by
  obtain ⟨_, replay, _⟩ := replay (ScopedLoopExit.environment n) [{}] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial n)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial_floors n)
    (ScopedLoopExit.initial_names n) fuel
  exact replay.accepted (by simp)

theorem certified_records_from_empty (n fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code LoopChoiceContinuationFixture.target.mergedDecls [{}]
        (SourceExecution.expand [] fuel
          (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) source)
        (compiled.2.tree (ScopedLoopExit.environment n)) = some certificate ∧
      ∀ final ∈ certificate.after, RecursiveRecordHistory.Execution (ScopedLoopExit.environment n)
        (ScopedProgramRecords.summary compiled.2) {} final.records := by
  have ready : PlacedAllocation.Ready (ScopedLoopExit.environment n) offset.logical 0
      empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  obtain ⟨certificate, accepted, _, _, _, histories, _⟩ := ScopedProgramRecords.certifies
    compiled.2 (ScopedLoopExit.environment n) [{}] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial n)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial_floors n)
    ready (by decide) (by decide) (by decide) (by decide)
    (by simp [SymbolicSelectorRange.Holds]) (ScopedLoopExit.initial_names n) fuel
  refine ⟨certificate, accepted, ?_⟩
  intro final member
  obtain ⟨initial, present, executed⟩ := histories final member
  obtain rfl := List.mem_singleton.mp present
  exact executed

theorem emitted (env : Environment) (gadgets) (budget fuel : Nat)
    (enough : compiled.2.budget ≤ budget) :
    GuardedTargetExecution.expand gadgets budget fuel (CheckedExecution.targetContext env)
      compiled.1.instructions = .ok (compiled.2.tree env) :=
  TargetFuel.expand_le gadgets _ _ enough (Nat.zero_le fuel)
    (compiled.2.decoding env gadgets 0).expands

theorem generated_positions : ScopedEffectIterations.normalized compiled.1.after =
    (SymbolicLoopAffine.normal (.add (.mul (.var "n") (.lit 3)) (.lit 6)),
      SymbolicLoopAffine.normal (.add (.mul (.var "n") (.lit 2)) (.lit 4)),
      .lit 0, SymbolicLoopAffine.normal (.add (.mul (.var "n") (.lit 2)) (.lit 5))) := by
  decide +kernel

theorem missing_declaration_refused :
    (ScopedProgramLowering.lower cfg [] offset 0 1 0 empty [] [] source).isSome = false := by
  decide +kernel

theorem uncertain_port_refused :
    (ScopedProgramLowering.lower cfg [] offset 0 1 compiled.1.nextName compiled.1.after []
      LoopChoiceContinuationFixture.target.mergedDecls
      (.frameP [⟨.lit 2, .x, .anc⟩])).isSome = false := by decide +kernel

theorem restored_port_accepted :
    (ScopedProgramLowering.lower cfg [] offset 0 1 compiled.1.nextName compiled.1.after []
      LoopChoiceContinuationFixture.target.mergedDecls
      (.frameP [⟨.lit 1, .x, .anc⟩])).isSome = true := by decide +kernel

#verify_clean missing_declaration_refused
#verify_clean uncertain_port_refused
#verify_clean restored_port_accepted
#verify_clean accepted
#verify_clean replay
#verify_clean certified_from_empty
#verify_clean certified_records_from_empty
#verify_clean emitted
#verify_clean generated_positions

namespace Plain

def source := LoopContinuationFixture.source.progBody.getD .nop

def candidate := ScopedProgramLowering.lower cfg [] offset 0 1 0 empty []
  LoopContinuationFixture.target.mergedDecls source

theorem accepted : candidate.isSome = true := by decide +kernel

def compiled := candidate.get accepted

theorem certified_from_empty (n fuel : Nat) :
    (SparseReplay.certifyAll cfg.code LoopContinuationFixture.target.mergedDecls [{}]
      (SourceExecution.expand [] fuel
        (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) source)
      (compiled.2.tree (ScopedLoopExit.environment n))).isSome = true := by
  have ready : PlacedAllocation.Ready (ScopedLoopExit.environment n) offset.logical 0
      empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  obtain ⟨certificate, certified, _⟩ := compiled.2.certifies (ScopedLoopExit.environment n)
    [{}] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial n)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial_floors n)
    ready (by decide) (by decide) (by decide) (by decide)
    (by simp [SymbolicSelectorRange.Holds]) (ScopedLoopExit.initial_names n) fuel
  rw [certified]
  rfl

theorem emitted (env : Environment) (gadgets) (budget fuel : Nat)
    (enough : compiled.2.budget ≤ budget) :
    GuardedTargetExecution.expand gadgets budget fuel (CheckedExecution.targetContext env)
      compiled.1.instructions = .ok (compiled.2.tree env) :=
  TargetFuel.expand_le gadgets _ _ enough (Nat.zero_le fuel)
    (compiled.2.decoding env gadgets 0).expands

#verify_clean accepted
#verify_clean certified_from_empty
#verify_clean emitted

end Plain

namespace Affine

def source := AffineLoopRecordsFixture.source.progBody.getD .nop

def candidate := ScopedProgramLowering.lower cfg [] offset 0 1 0 empty []
  AffineLoopRecordsFixture.target.mergedDecls source

theorem accepted : candidate.isSome = true := by decide +kernel

def compiled := candidate.get accepted

theorem certified_from_empty (n fuel : Nat) :
    (SparseReplay.certifyAll cfg.code AffineLoopRecordsFixture.target.mergedDecls [{}]
      (SourceExecution.expand [] fuel
        (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) source)
      (compiled.2.tree (ScopedLoopExit.environment n))).isSome = true := by
  have ready : PlacedAllocation.Ready (ScopedLoopExit.environment n) offset.logical 0
      empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  obtain ⟨certificate, certified, _⟩ := compiled.2.certifies (ScopedLoopExit.environment n)
    [{}] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial n)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial_floors n)
    ready (by decide) (by decide) (by decide) (by decide)
    (by simp [SymbolicSelectorRange.Holds]) (ScopedLoopExit.initial_names n) fuel
  rw [certified]
  rfl

theorem emitted (env : Environment) (gadgets) (budget fuel : Nat)
    (enough : compiled.2.budget ≤ budget) :
    GuardedTargetExecution.expand gadgets budget fuel (CheckedExecution.targetContext env)
      compiled.1.instructions = .ok (compiled.2.tree env) :=
  TargetFuel.expand_le gadgets _ _ enough (Nat.zero_le fuel)
    (compiled.2.decoding env gadgets 0).expands

#verify_clean accepted
#verify_clean certified_from_empty
#verify_clean emitted

def widerConsumer : QParamPPMAST := match source with
  | .app producer (.app (.forRange binder lo hi body) rest) =>
      .app producer (.app (.forRange binder lo (.add hi (.lit 1)) body) rest)
  | other => other

def shiftedConsumer : QParamPPMAST := match source with
  | .app producer (.app (.forRange binder lo hi (.cond site body)) rest) =>
      .app producer (.app (.forRange binder lo hi
        (.cond { site with idx := .add site.idx (.lit 1) } body)) rest)
  | other => other

theorem wider_reader_refused :
    (ScopedProgramLowering.lower cfg [] offset 0 1 0 empty []
      AffineLoopRecordsFixture.target.mergedDecls widerConsumer).isSome = false := by
  decide +kernel

theorem shifted_reader_refused :
    (ScopedProgramLowering.lower cfg [] offset 0 1 0 empty []
      AffineLoopRecordsFixture.target.mergedDecls shiftedConsumer).isSome = false := by
  decide +kernel

#verify_clean wider_reader_refused
#verify_clean shifted_reader_refused

end Affine

end FormalRV.CompilerExportTests.GeneratedScopedProgram
