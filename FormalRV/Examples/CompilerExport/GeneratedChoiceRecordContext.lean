import FormalRV.Compile.RecordContextLowering
import FormalRV.Compile.ArtifactText
import FormalRV.Examples.CompilerExport.ScopedLoopExit
import FormalRV.Examples.CompilerExport.ChoiceRecordContextFixture

/-! Actual parameter-choice compilation retains two loop-containing arms. Each arm prepares
its own virtual ancilla and consumes its indexed loop writer. The continuation preserves the
imported record and allocates a fresh ancilla after both statically reserved arm bands. -/
namespace FormalRV.CompilerExportTests.GeneratedChoiceRecordContext

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)
open ChoiceRecordContextFixture (target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 200000

artifact_text_def freshSource from "compiler/examples/checked_choice_record_context.qppm"

artifact_text_def freshTarget from
  "FormalRV/Examples/CompilerExport/ChoiceRecordContextFixture.qec"

theorem source_fresh : some freshSource = ChoiceRecordContextFixture.sourceText := rfl

theorem target_fresh : freshTarget = ChoiceRecordContextFixture.qecText := rfl

theorem source_associated :
    ArtifactSurface.checkSource freshSource ChoiceRecordContextFixture.source = true := by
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

def source := ChoiceRecordContextFixture.source.progBody.getD .nop

def start := RecordContextLowering.initial offset 0 empty

def candidate := RecordContextLowering.lower cfg [] offset 0 1 0 start [] target.mergedDecls source

theorem accepted : candidate.isSome = true := by decide +kernel

def compiled := candidate.get accepted

theorem emitted_surface :
    (compiled.1.instructions.flatMap (ArtifactSurface.program 0)).filter
        (fun line ↦ line.toList.dropWhile ArtifactSurface.whitespace != ['s', 'k', 'i', 'p']) =
      ArtifactSurface.program 0 target.body := by decide +kernel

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

theorem true_arm : checkTarget target 0 = true := by decide +kernel

theorem false_arm_two_iterations : checkTarget target 1 = true := by decide +kernel

theorem false_arm_four_iterations : checkTarget target 3 = true := by decide +kernel

def wrongImport : Prog → Prog
  | .stmt (.condFrame _ factors) => .stmt (.condFrame [.bits .cRec ⟨.lit 2, .lit 4⟩ 0] factors)
  | .seq a b => .seq (wrongImport a) (wrongImport b)
  | other => other

theorem imported_writer_mutation_refused :
    checkTarget { target with body := wrongImport target.body } 1 = false := by decide +kernel

def wrongDelivery (selectMagic : Bool) : Prog → Prog
  | .stmt (.magic kind count (some band)) =>
      if selectMagic = true ∧ band = ⟨.lit 0, .lit 1⟩ then
        .stmt (.magic kind count (some ⟨.lit 1, .lit 2⟩))
      else .stmt (.magic kind count (some band))
  | .stmt (.prepState state band) =>
      .stmt (.prepState state (if selectMagic then band else ⟨.lit 0, .lit 1⟩))
  | .seq a b => .seq (wrongDelivery selectMagic a) (wrongDelivery selectMagic b)
  | .forRange name lo hi body => .forRange name lo hi (wrongDelivery selectMagic body)
  | .guard selectors body => .guard selectors (wrongDelivery selectMagic body)
  | other => other

theorem wrong_magic_band_refused :
    checkTarget { target with body := wrongDelivery true target.body } 0 = false := by
  decide +kernel

theorem wrong_preparation_band_refused :
    checkTarget { target with body := wrongDelivery false target.body } 1 = false := by
  decide +kernel

theorem inactive_delivery_does_not_reject :
    checkTarget { target with body := wrongDelivery false target.body } 0 = true := by
  decide +kernel

def escapedConsumer : QParamPPMAST :=
  .app source (.cond ⟨.lit 1, .c⟩ (.frameP [⟨.lit 0, .x, .q⟩]))

theorem optional_writer_refused :
    (RecordContextLowering.lower cfg [] offset 0 1 0 start [] target.mergedDecls
      escapedConsumer).isSome = false := by decide +kernel

theorem missing_declaration_refused :
    (RecordContextLowering.lower cfg [] offset 0 1 0 start [] [] source).isSome = false := by
  decide +kernel

#verify_clean source_fresh
#verify_clean target_fresh
#verify_clean source_associated
#verify_clean target_associated
#verify_clean accepted
#verify_clean emitted_surface
#verify_clean certified
#verify_clean true_arm
#verify_clean false_arm_two_iterations
#verify_clean false_arm_four_iterations
#verify_clean imported_writer_mutation_refused
#verify_clean wrong_magic_band_refused
#verify_clean wrong_preparation_band_refused
#verify_clean inactive_delivery_does_not_reject
#verify_clean optional_writer_refused
#verify_clean missing_declaration_refused

end FormalRV.CompilerExportTests.GeneratedChoiceRecordContext
