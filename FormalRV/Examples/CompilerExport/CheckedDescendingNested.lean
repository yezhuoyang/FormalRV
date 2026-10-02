import FormalRV.Compile.RecursiveRecordCompiler
import FormalRV.Compile.RecordCompilerDescendingReturn
import FormalRV.Compile.ArtifactText
import FormalRV.Examples.CompilerExport.ScopedLoopExit
import FormalRV.Examples.CompilerExport.DescendingNestedFixture

/-! Actual nested descending output, including unequal iteration costs and the reserved gaps.
These finite mutation controls accompany the all-parameter common-dispatcher theorem. -/
namespace FormalRV.CompilerExportTests.CheckedDescendingNested

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset)
open DescendingNestedFixture (target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 200000

artifact_text_def freshSource from "compiler/examples/checked_descending_nested.qppm"

artifact_text_def freshTarget from
  "FormalRV/Examples/CompilerExport/DescendingNestedFixture.qec"

theorem source_fresh : some freshSource = DescendingNestedFixture.sourceText := rfl

theorem target_fresh : freshTarget = DescendingNestedFixture.qecText := rfl

theorem source_associated :
    ArtifactSurface.checkSource freshSource DescendingNestedFixture.source = true := by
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

def source := DescendingNestedFixture.source.progBody.getD .nop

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

def resetCounter : Prog → Prog
  | .forRange name lo hi inside =>
      if name == "rv_d0" then
        .forRange name lo hi (.forRange name (.lit 0) (.lit 1) inside)
      else .forRange name lo hi (resetCounter inside)
  | .seq a b => .seq (resetCounter a) (resetCounter b)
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

theorem declared_code : target.codes = [cfg.code] := rfl

theorem actual_targets : (List.range 4).map (checkTarget target) = [true, true, true, true] := by
  decide +kernel

theorem reused_counter_refused :
    checkTarget { target with body := resetCounter target.body } 2 = false := by decide +kernel

theorem missing_magic_refused :
    checkTarget { target with body := missingMagic target.body } 2 = false := by decide +kernel

theorem missing_plus_refused :
    checkTarget { target with body := missingPlus target.body } 2 = false := by decide +kernel

theorem missing_declaration_refused :
    checkTarget { target with mergedDecls := [] } 1 = false := by decide +kernel

#verify_clean source_fresh
#verify_clean target_fresh
#verify_clean source_associated
#verify_clean target_associated
#verify_clean declared_code
#verify_clean actual_targets
#verify_clean reused_counter_refused
#verify_clean missing_magic_refused
#verify_clean missing_plus_refused
#verify_clean missing_declaration_refused

end FormalRV.CompilerExportTests.CheckedDescendingNested
