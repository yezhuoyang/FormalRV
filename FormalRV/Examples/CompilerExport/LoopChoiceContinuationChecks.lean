import FormalRV.Examples.CompilerExport.LoopChoiceContinuationFixture
import FormalRV.Compile.SparseReplayCoverage
import FormalRV.Compile.CheckedExecution
import FormalRV.Compile.ArtifactText
import FormalRV.Compile.ArtifactSurface

/-! Actual OCaml output for a loop followed by nested guards and a parameter choice.
Finite replay checks include all candidate branch histories. Exact surface association covers
the source zero-test choice and the OCaml printer's repeated Boolean-clamp simplification. -/
namespace FormalRV.CompilerExportTests.LoopChoiceContinuationChecks

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open LoopChoiceContinuationFixture (source target sourceText qecText)

def environment (n : Nat) : TranslationValidation.Environment := { vars := [("n", n)] }

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

artifact_text_def freshSource from "compiler/examples/checked_loop_choice_continuation.qppm"

artifact_text_def freshTarget from
  "FormalRV/Examples/CompilerExport/LoopChoiceContinuationFixture.qec"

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

theorem zero_trips : check target 0 = true := by rfl

theorem one_trip : check target 1 = true := by rfl

theorem three_trips : check target 3 = true := by rfl

def withoutPlus : Prog → Prog
  | .stmt (.prepPlus _) => .skip
  | .seq a b => .seq (withoutPlus a) (withoutPlus b)
  | .guard selectors body => .guard selectors (withoutPlus body)
  | .forRange name lo hi body => .forRange name lo hi (withoutPlus body)
  | other => other

theorem missing_plus_refused : check { target with body := withoutPlus target.body } 0 = false := by
  rfl

theorem wrong_merged_type_refused :
    check { target with mergedDecls := [("merged1", "Surface", 2)] } 3 = false := by
  rfl

def rewind : Prog → Prog
  | .seq loop (.seq _ measurement) => .seq loop (.seq
      (.seq (.stmt (.alloc .logical ⟨.lit 0, .lit 1⟩))
        (.stmt (.magic .tState (.lit 1) (some ⟨.lit 0, .lit 1⟩)))) measurement)
  | other => other

theorem backward_allocation_refused :
    check { target with body := rewind target.body } 3 = false := by rfl


def ending (n : Nat) :
    Option (List (Nat × Option (String × Nat × Nat) × Option (Nat × Nat))) := do
  let actual ← (GuardedTargetExecution.expand target.gadgets 64 8
    (CheckedExecution.targetContext (environment n)) target.body.spine).toOption
  let certificate ← SparseReplay.certifyAll target.codes[0] target.mergedDecls [{}]
    (SourceExecution.expand source.gadgets 8 (CheckedExecution.sourceContext (environment n))
      (source.progBody.getD .nop)) actual
  return certificate.after.map fun (c : GuardedPreparationCursor.Cursor) ↦
    (c.reserved, c.addressing.ancilla 1, c.records.lookup .c (n + 1))

theorem all_three_trip_exits : ending 3 =
    some (List.replicate 24 (11, some ("LogicalAncilla", 10, 0), some (8, 10))) := by rfl

def unboundedChoice : Prog → Prog
  | .seq a b => .seq (unboundedChoice a) (unboundedChoice b)
  | .guard selectors body => .guard selectors (unboundedChoice body)
  | .forRange name lo hi body =>
      .forRange name lo (if name = "rv_e0" then .var "n" else hi) (unboundedChoice body)
  | other => other

theorem unbounded_choice_refused :
    check { target with body := unboundedChoice target.body } 3 = false := by rfl

#verify_clean unbounded_choice_refused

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

end FormalRV.CompilerExportTests.LoopChoiceContinuationChecks
