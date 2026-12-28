import FormalRV.Examples.CompilerExport.RecursiveLoopResourceFixture
import FormalRV.Examples.CompilerExport.LookupResourceFixture
import FormalRV.Examples.CompilerExport.RecursiveTrailingResourceFixture
import FormalRV.Compile.Artifact.ArtifactText

/-! Final cursors from the actual successful OCaml lowering match the solved resource
frames for every environment. This includes the trailing-operation overlap regression.
The check concerns frame sizes; placement of every individual emitted band is separate. -/
namespace FormalRV.CompilerExportTests.RecursiveCursorChecks

open FormalRV.Compile RecursiveResourceCheck TranslationValidation
open FormalRV.QEC.Parametric (IdxExpr)

def layouts := RecursiveLoopResourceFixture.layouts ++ LookupResourceFixture.layouts ++
  RecursiveTrailingResourceFixture.layouts

theorem accepted (l : Layout) (member : l ∈ layouts) : (checkLayout l).isSome = true := by
  simp only [layouts, List.mem_append] at member
  rcases member with (loop | lookup) | trailing
  · exact RecursiveLoopResourceFixture.layout_accepted l loop
  · exact LookupResourceFixture.layout_accepted l lookup
  · exact RecursiveTrailingResourceFixture.layout_accepted l trailing

theorem final_cursors (l : Layout) (member : l ∈ layouts) (env : Environment) :
    l.finish.map env.eval = l.report.rows.map (fun row ↦ env.eval row.solved) :=
  ((checkLayout l).get (accepted l member)).all_cursors env

artifact_string_def trailingSource from
  "compiler/test/fixtures/translation/RecursiveTrailingCost.qppm"

theorem trailing_fresh : trailingSource = RecursiveTrailingResourceFixture.sourceText := rfl

private def trailing : Layout := RecursiveTrailingResourceFixture.layouts[0]

-- Reproduce the former reservation rule, using the actual emitted report's local costs.
private def unguardedWidth (row : Row) : IdxExpr :=
  .add row.localCost (.mul (.lit trailing.report.children)
    (CallSubstitution.raw (trailing.report.formals.zip (trailing.report.actuals.headD []))
      row.solved))

def unguarded : Layout := { trailing with finish := trailing.report.rows.map unguardedWidth }

theorem unguarded_layout_rejected : (checkLayout unguarded).isSome = false := by decide +kernel

theorem missing_coordinate_rejected :
    (checkLayout { trailing with finish := trailing.finish.drop 1 }).isSome = false := by
  decide +kernel

theorem shifted_cursor_rejected : (checkLayout { trailing with
    finish := trailing.finish.map (fun e ↦ .add e (.lit 1)) }).isSome = false := by
  decide +kernel

#verify_clean accepted
#verify_clean final_cursors
#verify_clean trailing_fresh
#verify_clean unguarded_layout_rejected
#verify_clean missing_coordinate_rejected
#verify_clean shifted_cursor_rejected

end FormalRV.CompilerExportTests.RecursiveCursorChecks
