import FormalRV.Compile.RecursiveRecordCompiler
import FormalRV.Compile.RecordCompilerDescendingReturn
import FormalRV.Compile.ArtifactText
import FormalRV.Examples.CompilerExport.ScopedLoopExit
import FormalRV.Examples.CompilerExport.DescendingReturnFixture

/-! Check the actual emitted descending-loop return, including an imported magic port and a
caller reading the last iteration. Finite artifact checks supplement the uniform source replay;
they do not constitute a uniform emitted-syntax theorem. -/
namespace FormalRV.CompilerExportTests.CheckedDescendingReturn

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)
open DescendingReturnFixture (target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 200000

artifact_text_def freshSource from "compiler/examples/checked_descending_return.qppm"

artifact_text_def freshTarget from
  "FormalRV/Examples/CompilerExport/DescendingReturnFixture.qec"

theorem source_fresh : some freshSource = DescendingReturnFixture.sourceText := rfl

theorem target_fresh : freshTarget = DescendingReturnFixture.qecText := rfl

theorem source_associated :
    ArtifactSurface.checkSource freshSource DescendingReturnFixture.source = true := by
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

def source := DescendingReturnFixture.source.progBody.getD .nop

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

def staleCaller : Prog → Prog
  | .stmt (.condFrame _ factors) =>
      .stmt (.condFrame [.bits .cRec ⟨.lit 0, .lit 2⟩ 0] factors)
  | .seq a b => .seq (staleCaller a) (staleCaller b)
  | other => other

def missingMagic : Prog → Prog
  | .stmt (.magic _ _ _) => .skip
  | .seq a b => .seq (missingMagic a) (missingMagic b)
  | other => other

def missingPlus : Prog → Prog
  | .stmt (.prepPlus _) => .skip
  | .forRange name lo hi inside => .forRange name lo hi (missingPlus inside)
  | .seq a b => .seq (missingPlus a) (missingPlus b)
  | other => other

def wrongPort : Prog → Prog
  | .stmt (.magic species count _) =>
      .stmt (.magic species count (some ⟨.lit 1, .lit 2⟩))
  | .seq a b => .seq (wrongPort a) (wrongPort b)
  | other => other

theorem declared_code : target.codes = [cfg.code] := rfl

theorem actual_targets : (List.range 4).map (checkTarget target) = [true, true, true, true] := by
  decide +kernel

theorem stale_caller_refused :
    checkTarget { target with body := staleCaller target.body } 2 = false := by decide +kernel

theorem missing_magic_refused :
    checkTarget { target with body := missingMagic target.body } 2 = false := by decide +kernel

theorem missing_plus_refused :
    checkTarget { target with body := missingPlus target.body } 2 = false := by decide +kernel

theorem wrong_port_refused :
    checkTarget { target with body := wrongPort target.body } 2 = false := by decide +kernel

theorem missing_declaration_refused :
    checkTarget { target with mergedDecls := [] } 1 = false := by decide +kernel

#verify_clean source_fresh
#verify_clean target_fresh
#verify_clean source_associated
#verify_clean target_associated
#verify_clean declared_code
#verify_clean actual_targets
#verify_clean stale_caller_refused
#verify_clean missing_magic_refused
#verify_clean missing_plus_refused
#verify_clean wrong_port_refused
#verify_clean missing_declaration_refused

end FormalRV.CompilerExportTests.CheckedDescendingReturn
