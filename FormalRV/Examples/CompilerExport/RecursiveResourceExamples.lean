import FormalRV.Examples.CompilerExport.RecursiveLoopResourceFixture
import FormalRV.Examples.CompilerExport.LookupResourceFixture
import FormalRV.Compile.ArtifactText

/-! Numerical verification of actual OCaml reports for RecursiveLoop and Lookup, for every
environment and every generated base binding. This does not assert whole-program correctness. -/
namespace FormalRV.CompilerExportTests.RecursiveResourceExamples

open FormalRV.Compile
open RecursiveResourceCheck TranslationValidation

artifact_string_def loopSource from "compiler/test/fixtures/translation/RecursiveLoop.qppm"
artifact_string_def lookupSource from "FormalRV/Examples/Lookup/Lookup.qppm"

theorem loop_fresh : loopSource = RecursiveLoopResourceFixture.sourceText := rfl
theorem lookup_fresh : lookupSource = LookupResourceFixture.sourceText := rfl

theorem actual_reports (r : Report)
    (member : r ∈ RecursiveLoopResourceFixture.reports ++ LookupResourceFixture.reports)
    (row : Row) (rowMember : row ∈ r.rows) (env : Environment) :
    env.eval row.solved = RecursiveResourceEnvelope.width
      (env.eval row.localCost) r.children (env.eval (.var r.rank)) := by
  have accepted : (generate r).isSome = true := by
    rcases List.mem_append.mp member with h | h
    · exact RecursiveLoopResourceFixture.accepted r h
    · exact LookupResourceFixture.accepted r h
  exact (ofAccepted r accepted).width row rowMember env

theorem actual_child_reports (r : Report)
    (member : r ∈ RecursiveLoopResourceFixture.reports ++ LookupResourceFixture.reports)
    (args : List FormalRV.QEC.Parametric.IdxExpr) (edge : args ∈ r.actuals)
    (row : Row) (rowMember : row ∈ r.rows) (env : Environment)
    (bases : CallConvention.Bases) :
    (CallConvention.environment env r.formals args bases).eval row.solved =
      RecursiveResourceEnvelope.width (env.eval row.localCost) r.children
        (env.eval (.var r.rank) - 1) := by
  have accepted : (generate r).isSome = true := by
    rcases List.mem_append.mp member with h | h
    · exact RecursiveLoopResourceFixture.accepted r h
    · exact LookupResourceFixture.accepted r h
  exact (ofAccepted r accepted).child_width args edge row rowMember env bases

theorem actual_reservations (r : Report)
    (member : r ∈ RecursiveLoopResourceFixture.reports ++ LookupResourceFixture.reports)
    (args : List FormalRV.QEC.Parametric.IdxExpr) (edge : args ∈ r.actuals)
    (row : Row) (rowMember : row ∈ r.rows) (env : Environment) :
    env.eval row.localCost + r.children * env.eval (reserve (.var r.rank)
      (CallSubstitution.raw (r.formals.zip args) row.solved)) = env.eval row.solved := by
  have accepted : (generate r).isSome = true := by
    rcases List.mem_append.mp member with h | h
    · exact RecursiveLoopResourceFixture.accepted r h
    · exact LookupResourceFixture.accepted r h
  exact (ofAccepted r accepted).reserved_step args edge row rowMember env

private def original : Report := RecursiveLoopResourceFixture.reports[0]

-- Old depth-only formula misses the root. Mutation tests retain the actual local cost.
theorem wrong_formula : (generate { original with rows := original.rows.map fun row ↦
    { row with solved := .mul (.var "d") row.localCost } }).isSome = false := by
  decide +kernel

theorem wrong_rank : (generate { original with actuals := [[.var "d"]] }).isSome = false := by
  decide +kernel

theorem wrong_arity : (generate { original with actuals := [[]] }).isSome = false := by
  decide +kernel

-- A cost depending on generated base bindings is not invariant under complete callee entry.
theorem captured_base : (generate { original with rows :=
    [{ localCost := .var "rv_ancillabase",
       solved := .mul (levels 2 "d") (.var "rv_ancillabase") }] }).isSome = false := by
  decide +kernel

theorem changing_cost : (generate { original with
    formals := ["d", "W"], actuals := [[.sub (.var "d") (.lit 1), .add (.var "W") (.lit 1)]],
    rows := [{ localCost := .var "W", solved := .mul (levels 2 "d") (.var "W") }] }).isSome =
      false := by
  decide +kernel

#verify_clean actual_reports
#verify_clean loop_fresh
#verify_clean lookup_fresh
#verify_clean actual_child_reports
#verify_clean actual_reservations
#verify_clean wrong_formula
#verify_clean wrong_rank
#verify_clean wrong_arity
#verify_clean captured_base
#verify_clean changing_cost

end FormalRV.CompilerExportTests.RecursiveResourceExamples
