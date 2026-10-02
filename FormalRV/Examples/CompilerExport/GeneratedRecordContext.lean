import FormalRV.Compile.RecordContextLowering
import FormalRV.Compile.ArtifactText
import FormalRV.Examples.CompilerExport.ScopedLoopExit
import FormalRV.Examples.CompilerExport.RecursiveRecordConsumerFixture

/-! An actual parsed producer/consumer program uses the accumulated recursive record context.
The dispatcher selects the first strided loop writer, emits its conditional frame, and continues
with a measurement. Its replay, returned context and syntax decoding are uniform in n and fuel. -/
namespace FormalRV.CompilerExportTests.GeneratedRecordContext

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)
open RecursiveRecordConsumerFixture (target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

artifact_text_def freshSource from "compiler/examples/checked_recursive_record_consumer.qppm"

artifact_text_def freshTarget from
  "FormalRV/Examples/CompilerExport/RecursiveRecordConsumerFixture.qec"

theorem source_fresh : some freshSource = RecursiveRecordConsumerFixture.sourceText := rfl

theorem target_fresh : freshTarget = RecursiveRecordConsumerFixture.qecText := rfl

theorem source_associated :
    ArtifactSurface.checkSource freshSource RecursiveRecordConsumerFixture.source = true := by
  unfold ArtifactSurface.checkSource ArtifactSurface.significantChars
  delta freshSource
  simp only [String.toList_ofList]
  rfl

theorem target_associated : ArtifactSurface.checkTarget freshTarget target = true := by
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars
  delta freshTarget
  simp only [String.toList_ofList]
  simp [ArtifactSurface.targetLines, ArtifactSurface.codeLines, ArtifactSurface.mergedLine,
    ArtifactSurface.program, ArtifactSurface.statement, ArtifactSurface.codeOperator,
    ArtifactSurface.band, ArtifactSurface.target, ArtifactSurface.factor, ArtifactSurface.indent,
    ArtifactSurface.formal, ArtifactSurface.index, ArtifactSurface.foldIndex,
    ArtifactSurface.resourceLine, ArtifactSurface.comma, ArtifactSurface.count,
    ArtifactSurface.countStatement, ArtifactSurface.address, ArtifactSurface.proven,
    ArtifactSurface.selectors, ArtifactSurface.selector, ArtifactSurface.creg,
    ArtifactSurface.kind, String.join, String.intercalate, String.toList_append, target]
  all_goals rfl

def source := RecursiveRecordConsumerFixture.source.progBody.getD .nop

def start := RecordContextLowering.initial offset 0 empty

def candidate := RecordContextLowering.lower cfg [] offset 0 1 0 start [] target.mergedDecls source

theorem accepted : candidate.isSome = true := by decide +kernel

def compiled := candidate.get accepted

theorem emitted_surface :
    (compiled.1.instructions.flatMap (ArtifactSurface.program 0)).filter
        (fun line ↦ line.toList.dropWhile ArtifactSurface.whitespace != ['s', 'k', 'i', 'p']) =
      ArtifactSurface.program 0 target.body := by decide +kernel

def selected : Option (Band × Nat) := match (compiled.1.instructions[1]? : Option Prog) with
  | some (.stmt (.condFrame [.bits .cRec band depth] _)) => some (band, depth)
  | _ => none

theorem selected_writer (n : Nat) : selected.map
    (fun pair ↦ (pair.1.at (ScopedLoopExit.environment n), pair.2)) = some ((0, 2), 0) := by
  rfl

theorem certified (n fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code target.mergedDecls [{}]
        (SourceExecution.expand [] fuel
          (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) source)
        (compiled.2.tree (ScopedLoopExit.environment n)) = some certificate ∧
      (∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks (ScopedLoopExit.environment n)
        compiled.1.after.records c.records) ∧
      ∀ targetGadgets budget targetFuel, compiled.2.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (RelocatedSurgerySyntax.context (ScopedLoopExit.environment n)) compiled.1.instructions =
            .ok (compiled.2.tree (ScopedLoopExit.environment n)) := by
  have ready : PlacedAllocation.Ready (ScopedLoopExit.environment n) offset.logical 0
      empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  obtain ⟨certificate, checked, _, _, _, tracked, decoded⟩ := compiled.2.certifies
    (ScopedLoopExit.environment n) [{}] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial n)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial_floors n)
    (fun c member ↦ List.mem_singleton.mp member ▸
      RecordContextLowering.initial_tracked (ScopedLoopExit.initial n))
    ready (by decide) (by decide) (by decide) (by decide)
    (by simp [SymbolicSelectorRange.Holds]) (ScopedLoopExit.initial_names n) fuel
  exact ⟨certificate, checked, tracked, decoded⟩

def checkTarget (file : File) (n : Nat) : Bool :=
  match file.codes with
  | [code] =>
      match GuardedTargetExecution.expand file.gadgets 64 8
          (CheckedExecution.targetContext (ScopedLoopExit.environment n)) file.body.spine with
      | .error _ => false
      | .ok actual => (SparseReplay.certifyAll code file.mergedDecls [{}]
          (SourceExecution.expand [] 8
            (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) source) actual).isSome
  | _ => false

theorem one_iteration : checkTarget target 0 = true := by decide +kernel

theorem two_iterations : checkTarget target 1 = true := by decide +kernel

theorem four_iterations : checkTarget target 3 = true := by decide +kernel

def laterSelector : Prog → Prog
  | .stmt (.condFrame _ factors) => .stmt (.condFrame [.bits .cRec ⟨.lit 2, .lit 4⟩ 0] factors)
  | .seq a b => .seq (laterSelector a) (laterSelector b)
  | other => other

theorem later_writer_refused :
    checkTarget { target with body := laterSelector target.body } 1 = false := by decide +kernel

theorem missing_declaration_refused :
    (RecordContextLowering.lower cfg [] offset 0 1 0 start [] [] source).isSome = false := by
  decide +kernel

#verify_clean source_fresh
#verify_clean target_fresh
#verify_clean source_associated
#verify_clean target_associated
#verify_clean accepted
#verify_clean emitted_surface
#verify_clean selected_writer
#verify_clean certified
#verify_clean one_iteration
#verify_clean two_iterations
#verify_clean four_iterations
#verify_clean later_writer_refused
#verify_clean missing_declaration_refused

end FormalRV.CompilerExportTests.GeneratedRecordContext
