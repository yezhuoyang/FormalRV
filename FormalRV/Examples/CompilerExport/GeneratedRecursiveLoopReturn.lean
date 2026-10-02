import FormalRV.Compile.RecordContextProgram
import FormalRV.Compile.ArtifactText
import FormalRV.Examples.CompilerExport.ScopedLoopExit
import FormalRV.Examples.CompilerExport.RecursiveLoopReturnFixture

/-! The actual compiler returns an imported magic port and the last nested-loop record
writer to its caller. The generated source receipt proves replay and complete returned
contexts for every natural parameter; actual emitted files are also checked below. -/
namespace FormalRV.CompilerExportTests.GeneratedRecursiveLoopReturn

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)
open RecursiveLoopReturnFixture (target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 200000

artifact_text_def freshSource from "compiler/examples/checked_recursive_loop_return.qppm"

artifact_text_def freshTarget from
  "FormalRV/Examples/CompilerExport/RecursiveLoopReturnFixture.qec"

theorem source_fresh : some freshSource = RecursiveLoopReturnFixture.sourceText := rfl

theorem target_fresh : freshTarget = RecursiveLoopReturnFixture.qecText := rfl

theorem source_associated :
    ArtifactSurface.checkSource freshSource RecursiveLoopReturnFixture.source = true := by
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

def source := RecursiveLoopReturnFixture.source.progBody.getD .nop

def start := RecordContextLowering.initial offset 0 empty

def candidate := RecordContextProgram.lower cfg [] offset 0 1 0 start [] target.mergedDecls source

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
  obtain ⟨certificate, checked, _, _, _, tracked, _, decoded⟩ := compiled.2.certifies_context
    (ScopedLoopExit.environment n)
    (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) [{}] (by simp)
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

theorem declared_code : target.codes = [cfg.code] := rfl

theorem one_iteration : checkTarget target 0 = true := by decide +kernel

theorem two_iterations : checkTarget target 1 = true := by decide +kernel

def wrongRecord : Prog → Prog
  | .stmt (.condFrame _ factors) => .stmt (.condFrame [.bits .cRec ⟨.lit 0, .lit 2⟩ 0] factors)
  | .seq a b => .seq (wrongRecord a) (wrongRecord b)
  | other => other

theorem stale_first_iteration_refused :
    checkTarget { target with body := wrongRecord target.body } 1 = false := by decide +kernel

def missingMagic : Prog → Prog
  | .stmt (.magic _ _ _) => .skip
  | .seq a b => .seq (missingMagic a) (missingMagic b)
  | other => other

theorem missing_magic_delivery_refused :
    checkTarget { target with body := missingMagic target.body } 0 = false := by decide +kernel

def wrongMagic : Prog → Prog
  | .stmt (.magic _ count band) => .stmt (.magic .cczState count band)
  | .seq a b => .seq (wrongMagic a) (wrongMagic b)
  | other => other

theorem wrong_magic_state_refused :
    checkTarget { target with body := wrongMagic target.body } 0 = false := by decide +kernel

def missingPlus : Prog → Prog
  | .stmt (.prepPlus _) => .skip
  | .seq a b => .seq (missingPlus a) (missingPlus b)
  | .forRange name lo hi body => .forRange name lo hi (missingPlus body)
  | other => other

theorem missing_merge_preparation_refused :
    checkTarget { target with body := missingPlus target.body } 0 = false := by decide +kernel

theorem missing_declaration_refused :
    checkTarget { target with mergedDecls := [] } 0 = false := by decide +kernel

#verify_clean source_fresh
#verify_clean target_fresh
#verify_clean source_associated
#verify_clean target_associated
#verify_clean accepted
#verify_clean emitted_surface
#verify_clean certified
#verify_clean declared_code
#verify_clean one_iteration
#verify_clean two_iterations
#verify_clean stale_first_iteration_refused
#verify_clean missing_magic_delivery_refused
#verify_clean wrong_magic_state_refused
#verify_clean missing_merge_preparation_refused
#verify_clean missing_declaration_refused

end FormalRV.CompilerExportTests.GeneratedRecursiveLoopReturn
