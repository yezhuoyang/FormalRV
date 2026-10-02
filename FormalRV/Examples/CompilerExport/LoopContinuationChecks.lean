import FormalRV.Examples.CompilerExport.LoopContinuationFixture
import FormalRV.Compile.SparseReplayCoverage
import FormalRV.Compile.CheckedExecution
import FormalRV.Compile.ArtifactText
import FormalRV.Compile.ArtifactSurface

/-! Independent replay of the actual OCaml AST at zero, one, and multiple trips, with
regressions for missing merge preparation, a wrong merged type and backward allocation.
These finite exported-program checks complement the uniform reference-lowering proof. -/
namespace FormalRV.CompilerExportTests.LoopContinuationChecks

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open LoopContinuationFixture (source target sourceText qecText)

def environment (n : Nat) : TranslationValidation.Environment := { vars := [("n", n)] }

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

artifact_text_def freshSource from "compiler/examples/checked_loop_continuation.qppm"

artifact_text_def freshTarget from
  "FormalRV/Examples/CompilerExport/LoopContinuationFixture.qec"

theorem target_fresh : freshTarget = qecText := rfl

theorem source_fresh : some freshSource = sourceText := rfl

theorem source_associated : ArtifactSurface.checkSource freshSource source = true := by
  unfold ArtifactSurface.checkSource ArtifactSurface.significantChars
  delta freshSource
  simp only [String.toList_ofList]
  rfl

theorem target_associated : ArtifactSurface.checkTargetWithoutSummary qecText target = true := by
  rw [← target_fresh]
  unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
  delta freshTarget
  simp only [String.toList_ofList]
  simp [ArtifactSurface.targetLines, ArtifactSurface.codeLines, ArtifactSurface.mergedLine,
    ArtifactSurface.program, ArtifactSurface.statement, ArtifactSurface.codeOperator,
    ArtifactSurface.band, ArtifactSurface.target, ArtifactSurface.factor, ArtifactSurface.indent,
    ArtifactSurface.formal, ArtifactSurface.index, ArtifactSurface.foldIndex,
    ArtifactSurface.resourceLine, ArtifactSurface.comma, ArtifactSurface.count,
    ArtifactSurface.countStatement, ArtifactSurface.address, ArtifactSurface.proven,
    ArtifactSurface.selectors, ArtifactSurface.selector, ArtifactSurface.creg,
    ArtifactSurface.kind, String.join, String.intercalate,
    String.toList_append, target]
  all_goals rfl

def check (file : File) (n : Nat) : Bool :=
  match GuardedTargetExecution.expand file.gadgets 64 8
      (CheckedExecution.targetContext (environment n)) file.body.spine with
  | .error _ => false
  | .ok actual => (SparseReplay.certifyAll target.codes[0] file.mergedDecls [{}]
      (SourceExecution.expand source.gadgets 8 (CheckedExecution.sourceContext (environment n))
        (source.progBody.getD .nop)) actual).isSome

theorem zero_trips : check target 0 = true := by decide +kernel

theorem one_trip : check target 1 = true := by decide +kernel

theorem three_trips : check target 3 = true := by decide +kernel

def withoutPlus : Prog → Prog
  | .stmt (.prepPlus _) => .skip
  | .seq a b => .seq (withoutPlus a) (withoutPlus b)
  | .guard selectors body => .guard selectors (withoutPlus body)
  | .forRange name lo hi body => .forRange name lo hi (withoutPlus body)
  | other => other

theorem missing_plus_refused : check { target with body := withoutPlus target.body } 0 = false := by
  decide +kernel

theorem wrong_merged_type_refused :
    check { target with mergedDecls := [("merged1", "Surface", 2)] } 3 = false := by
  decide +kernel

def rewind : Prog → Prog
  | .seq loop (.seq _ measurement) => .seq loop (.seq
      (.seq (.stmt (.alloc .logical ⟨.lit 0, .lit 1⟩))
        (.stmt (.magic .tState (.lit 1) (some ⟨.lit 0, .lit 1⟩)))) measurement)
  | other => other

theorem backward_allocation_refused :
    check { target with body := rewind target.body } 3 = false := by decide +kernel


def ending (n : Nat) :
    Option (List (Nat × Option (String × Nat × Nat) × Option (Nat × Nat))) := do
  let actual ← (GuardedTargetExecution.expand target.gadgets 64 8
    (CheckedExecution.targetContext (environment n)) target.body.spine).toOption
  let certificate ← SparseReplay.certifyAll target.codes[0] target.mergedDecls [{}]
    (SourceExecution.expand source.gadgets 8 (CheckedExecution.sourceContext (environment n))
      (source.progBody.getD .nop)) actual
  return certificate.after.map fun (c : GuardedPreparationCursor.Cursor) ↦
    (c.reserved, c.addressing.ancilla 0, c.records.lookup .c n)

theorem all_three_trip_exits : ending 3 =
    some (List.replicate 8 (7, some ("LogicalAncilla", 6, 0), some (6, 8))) := by rfl

#verify_clean all_three_trip_exits

#verify_clean target_fresh
#verify_clean source_fresh
#verify_clean source_associated
#verify_clean target_associated
#verify_clean zero_trips
#verify_clean one_trip
#verify_clean three_trips
#verify_clean missing_plus_refused
#verify_clean wrong_merged_type_refused
#verify_clean backward_allocation_refused

end FormalRV.CompilerExportTests.LoopContinuationChecks
