import FormalRV.Compile.RecursiveRecordCompiler
import FormalRV.Compile.RecordCompilerDescendingExecution
import FormalRV.Compile.ArtifactText
import FormalRV.Examples.CompilerExport.ScopedLoopExit
import FormalRV.Examples.CompilerExport.DescendingResourcesFixture

/-! Actual descending QPPM/QEC artifacts exercise reversed source indices and increasing resource
bands. The generated body receipt is checked for every natural n; whole-file target replay
checks below independently test the OCaml artifact and deliberate mutations. -/
namespace FormalRV.CompilerExportTests.GeneratedDescendingResources

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)
open DescendingResourcesFixture (target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 200000

artifact_text_def freshSource from "compiler/examples/checked_descending_resources.qppm"

artifact_text_def freshTarget from
  "FormalRV/Examples/CompilerExport/DescendingResourcesFixture.qec"

theorem source_fresh : some freshSource = DescendingResourcesFixture.sourceText := rfl

theorem target_fresh : freshTarget = DescendingResourcesFixture.qecText := rfl

theorem source_associated :
    ArtifactSurface.checkSource freshSource DescendingResourcesFixture.source = true := by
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

def source := DescendingResourcesFixture.source.progBody.getD .nop

def body : QParamPPMAST := match source with
  | .app (.forRangeDown _ _ inside) _ => inside
  | _ => .nop

def start := RecordContextLowering.initial offset 0 empty

def candidate := RecordCompilerDescending.lower cfg [] offset 0 2 0 start [] target.mergedDecls
  "i" (.var "n") body (fun before ↦ RecursiveRecordCompiler.lower cfg
    [⟨"i", .lit 0, .var "n"⟩] offset 0 2 0 before [] target.mergedDecls body)

theorem accepted : candidate.isSome = true := by decide +kernel

def compiled := candidate.get accepted

theorem loop_from_actual_source : ∃ continuation,
    source = .app (.forRangeDown "i" (.var "n") body) continuation := ⟨_, rfl⟩

theorem certified (n fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code target.mergedDecls [{}]
        (SourceExecution.expand [] fuel
          (CheckedExecution.sourceContext (ScopedLoopExit.environment n))
          (.forRangeDown "i" (.var "n") body))
        (RecordCompilerDescendingExecution.tree compiled.lowered
          (ScopedLoopExit.environment n) "i" (.var "n")) = some certificate ∧
      (∀ c ∈ certificate.after, RecordCompilerDescendingExecution.ExitBounds
        (ScopedLoopExit.environment n)
        (ScopedResourceWindows.bases (ScopedLoopExit.environment n) offset
          compiled.budget.exit) c) := by
  have ready : PlacedAllocation.Ready (ScopedLoopExit.environment n) offset.logical 0
      empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  obtain ⟨certificate, checked, bounds, _⟩ := RecordCompilerDescendingExecution.certifies compiled
    (ScopedLoopExit.environment n)
    (CheckedExecution.sourceContext (ScopedLoopExit.environment n)) (.var "n") rfl ready
    (by decide) (by decide) (by decide) (by simp [SymbolicSelectorRange.Holds])
    (ScopedLoopExit.initial_names n) [{}] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial n)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial_floors n)
    (fun c member ↦ List.mem_singleton.mp member ▸
      RecordContextLowering.initial_tracked (ScopedLoopExit.initial n)) fuel
  exact ⟨certificate, checked, bounds⟩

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

def wrongOrder : Prog → Prog
  | .forRange "i" _ _ inside => .forRange "i" (.var "rv_d0")
      (.add (.var "rv_d0") (.lit 1)) inside
  | .forRange name lo hi inside => .forRange name lo hi (wrongOrder inside)
  | .seq a b => .seq (wrongOrder a) (wrongOrder b)
  | other => other

def doubledTrip : Prog → Prog
  | .forRange "i" lo _ inside => .forRange "i" lo (.add lo (.lit 2)) inside
  | .forRange name lo hi inside => .forRange name lo hi (doubledTrip inside)
  | .seq a b => .seq (doubledTrip a) (doubledTrip b)
  | other => other

def missingMagic : Prog → Prog
  | .stmt (.magic _ _ _) => .skip
  | .forRange name lo hi inside => .forRange name lo hi (missingMagic inside)
  | .seq a b => .seq (missingMagic a) (missingMagic b)
  | other => other

def missingPlus : Prog → Prog
  | .stmt (.prepPlus _) => .skip
  | .forRange name lo hi inside => .forRange name lo hi (missingPlus inside)
  | .seq a b => .seq (missingPlus a) (missingPlus b)
  | other => other

def reusedContinuation : Prog → Prog
  | .stmt (.magic species count _) =>
      .stmt (.magic species count (some ⟨.lit 0, .lit 1⟩))
  | .seq a b => .seq (reusedContinuation a) (reusedContinuation b)
  | other => other

def staleRecord : Prog → Prog
  | .stmt (.condFrame _ factors) => .stmt (.condFrame [.bits .cRec ⟨.lit 0, .lit 2⟩ 1] factors)
  | .forRange name lo hi inside => .forRange name lo hi (staleRecord inside)
  | .seq a b => .seq (staleRecord a) (staleRecord b)
  | other => other

theorem declared_code : target.codes = [cfg.code] := rfl

theorem actual_targets : (List.range 4).map (checkTarget target) = [true, true, true, true] := by
  decide +kernel

theorem wrong_order_refused :
    checkTarget { target with body := wrongOrder target.body } 3 = false := by decide +kernel

theorem doubled_trip_refused :
    checkTarget { target with body := doubledTrip target.body } 2 = false := by decide +kernel

theorem missing_magic_refused :
    checkTarget { target with body := missingMagic target.body } 2 = false := by decide +kernel

theorem missing_plus_refused :
    checkTarget { target with body := missingPlus target.body } 2 = false := by decide +kernel

theorem reused_continuation_refused :
    checkTarget { target with body := reusedContinuation target.body } 2 = false := by
  decide +kernel

theorem stale_record_refused :
    checkTarget { target with body := staleRecord target.body } 2 = false := by decide +kernel

theorem missing_declaration_refused :
    checkTarget { target with mergedDecls := [] } 1 = false := by decide +kernel

#verify_clean source_fresh
#verify_clean target_fresh
#verify_clean source_associated
#verify_clean target_associated
#verify_clean accepted
#verify_clean loop_from_actual_source
#verify_clean certified
#verify_clean declared_code
#verify_clean actual_targets
#verify_clean wrong_order_refused
#verify_clean doubled_trip_refused
#verify_clean missing_magic_refused
#verify_clean missing_plus_refused
#verify_clean reused_continuation_refused
#verify_clean stale_record_refused
#verify_clean missing_declaration_refused

end FormalRV.CompilerExportTests.GeneratedDescendingResources
