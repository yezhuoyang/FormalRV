import FormalRV.Compile.RecordContextLoopLowering
import FormalRV.Compile.ArtifactText
import FormalRV.Examples.CompilerExport.ScopedLoopExit
import FormalRV.Examples.CompilerExport.RecursiveLoopBodyFixture

/-! An actual parsed outer loop contains an inner measurement loop and a consumer after
its return. The generated loop producer supplies symbolic slots, replay, exact recursive
record histories, and emitted decoding for every natural outer trip count. -/
namespace FormalRV.CompilerExportTests.GeneratedRecursiveLoopBody

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)
open RecursiveLoopBodyFixture (target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 200000

artifact_text_def freshSource from "compiler/examples/checked_recursive_loop_body.qppm"

artifact_text_def freshTarget from
  "FormalRV/Examples/CompilerExport/RecursiveLoopBodyFixture.qec"

theorem source_fresh : some freshSource = RecursiveLoopBodyFixture.sourceText := rfl

theorem target_fresh : freshTarget = RecursiveLoopBodyFixture.qecText := rfl

theorem source_associated :
    ArtifactSurface.checkSource freshSource RecursiveLoopBodyFixture.source = true := by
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

def source := RecursiveLoopBodyFixture.source.progBody.getD .nop

def body := match source with | .forRange _ _ _ body => body | _ => .nop

def start := RecordContextLowering.initial offset 0 empty

def candidate := RecordContextLoopLowering.lower cfg [] offset 0 1 0 start [] target.mergedDecls
  "i" (.lit 0) (.var "n") body

theorem accepted : candidate.isSome = true := by decide +kernel

def compiled := candidate.get accepted

theorem source_shape : source = .forRange "i" (.lit 0) (.var "n") body := rfl

theorem declared_code : target.codes = [cfg.code] := rfl

theorem emitted_surface :
    (ArtifactSurface.program 0 compiled.program).filter
        (fun line ↦ line.toList.dropWhile ArtifactSurface.whitespace != ['s', 'k', 'i', 'p']) =
      ArtifactSurface.program 0 target.body := by decide +kernel

theorem pitches :
    (compiled.budget.physical.bound.upper, compiled.budget.record.bound.upper,
      compiled.budget.syndrome.bound.upper, compiled.budget.logical.bound.upper) =
        (.lit 6, .lit 4, .lit 0, .lit 0) := by decide +kernel

theorem certified (n fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code target.mergedDecls [{}]
        (SourceExecution.expand [] fuel (CheckedExecution.sourceContext
          (ScopedLoopExit.environment n)) source)
        (compiled.tree (ScopedLoopExit.environment n)) = some certificate ∧
      (∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks (ScopedLoopExit.environment n)
        (.seq start.records compiled.summary) c.records) ∧
      ∀ targetGadgets budget targetFuel, compiled.lowered.budget + 2 ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (RelocatedSurgerySyntax.context (ScopedLoopExit.environment n)) [compiled.program] =
            .ok (compiled.tree (ScopedLoopExit.environment n)) := by
  have ready : PlacedAllocation.Ready (ScopedLoopExit.environment n) offset.logical 0
      empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  exact compiled.certifies (ScopedLoopExit.environment n)
    (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) (.lit 0) (.var "n") rfl rfl
    ready (by decide) (by decide) (by decide) (by simp [SymbolicSelectorRange.Holds])
    (ScopedLoopExit.initial_names n) [{}] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial n)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial_floors n)
    (fun c member ↦ List.mem_singleton.mp member ▸
      RecordContextLowering.initial_tracked (ScopedLoopExit.initial n)) fuel

def checkTarget (file : File) (n : Nat) : Bool :=
  match file.codes with
  | [code] =>
      match GuardedTargetExecution.expand file.gadgets 64 8
          (CheckedExecution.targetContext (ScopedLoopExit.environment n)) file.body.spine with
      | .error _ => false
      | .ok actual => (SparseReplay.certifyAll code file.mergedDecls [{}]
          (SourceExecution.expand [] 8 (CheckedExecution.sourceContext
            (ScopedLoopExit.environment n)) source) actual).isSome
  | _ => false

theorem zero_trips : checkTarget target 0 = true := by decide +kernel

theorem one_trip : checkTarget target 1 = true := by decide +kernel

theorem three_trips : checkTarget target 3 = true := by decide +kernel

def wrongRecord : Prog → Prog
  | .stmt (.condFrame _ factors) => .stmt (.condFrame [.bits .cRec ⟨.lit 0, .lit 2⟩ 1] factors)
  | .seq a b => .seq (wrongRecord a) (wrongRecord b)
  | .forRange name lo hi body => .forRange name lo hi (wrongRecord body)
  | other => other

theorem stale_previous_iteration_refused :
    checkTarget { target with body := wrongRecord target.body } 2 = false := by decide +kernel

theorem missing_declaration_refused :
    (RecordContextLoopLowering.lower cfg [] offset 0 1 0 start [] []
      "i" (.lit 0) (.var "n") body).isSome = false := by decide +kernel

#verify_clean source_fresh
#verify_clean target_fresh
#verify_clean source_associated
#verify_clean target_associated
#verify_clean accepted
#verify_clean source_shape
#verify_clean declared_code
#verify_clean emitted_surface
#verify_clean pitches
#verify_clean certified
#verify_clean zero_trips
#verify_clean one_trip
#verify_clean three_trips
#verify_clean stale_previous_iteration_refused
#verify_clean missing_declaration_refused

end FormalRV.CompilerExportTests.GeneratedRecursiveLoopBody

