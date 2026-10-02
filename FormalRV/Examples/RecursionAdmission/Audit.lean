import FormalRV.Examples.RecursionAdmission.Recursive
import FormalRV.Examples.RecursionAdmission.Helper

/-! Actual native recursive outputs and deliberate report/classification mutations. -/
namespace FormalRV.Examples.RecursionAdmission.Audit
open FormalRV.Compile NativeLoweringPlan FormalRV.QParamQEC.Syntax

noncomputable def report : RecursiveResourceCheck.Report :=
  (NativePlanRecursion.reports Recursive.plans)[0]'(by decide +kernel)

def gadget := Recursive.source.gadgets[0]'(by decide +kernel)

def unguarded : SourceFile := { Recursive.source with gadgets :=
  [{ gadget with body := .call "walk" [.sub (.var "d") (.lit 1)] (.gen (.var "#i")) }] }

theorem missing_positive_guard : (NativePlanRecursion.generate unguarded report).isSome = false := by
  decide +kernel

noncomputable def undercount : RecursiveResourceCheck.Report :=
  { report with children := 1, rows := report.rows.map fun row ↦
    { row with solved := .mul (RecursiveResourceCheck.levels 1 report.rank) row.localCost } }

/-- A consistent unary formula is insufficient for the actual binary source loop. -/
theorem undercount_numerically_consistent : (RecursiveResourceCheck.generate undercount).isSome =
    true := by decide +kernel

theorem undercount_rejected :
    (NativePlanRecursion.generate Recursive.source undercount).isSome = false := by decide +kernel

theorem omitted_edges_numerically_consistent :
    (RecursiveResourceCheck.generate { report with actuals := [] }).isSome = true := by decide +kernel

theorem omitted_edges_rejected :
    (NativePlanRecursion.generate Recursive.source { report with actuals := [] }).isSome = false := by
  decide +kernel

noncomputable def selfCalls := Recursive.plans.flatMap fun entry ↦
  (NativePlanCoverage.nodes entry.2).filter fun p ↦ p.step.callee.any (·.selfRank.isSome)

noncomputable def selfCall : Plan := selfCalls[0]'(by decide +kernel)

noncomputable def disguised : Plan := .node { selfCall.step with
  callee := selfCall.step.callee.map (fun c ↦ { c with selfRank := none, recursion := none }) }
  selfCall.children

theorem self_call_cannot_be_ordinary :
    NativePlanRecursion.callCheck (Recursive.plans.map Prod.fst) (some "walk") disguised = false := by
  decide +kernel

theorem missing_report : NativePlanRecursion.callCheck (Recursive.plans.map Prod.fst) (some "walk")
    (.node { selfCall.step with callee := selfCall.step.callee.map fun c ↦
      { c with recursion := none } } selfCall.children) = false := by decide +kernel

/-- The native fixpoint emits the forward helper before its recursive caller. -/
theorem helper_order : Helper.plans.map Prod.fst = [some "helper", some "walk", none] := by
  decide +kernel

theorem reversed_dependency_order : NativePlanRecursion.checkFile Helper.source Helper.plans.reverse =
    false := by decide +kernel

#verify_clean missing_positive_guard
#verify_clean undercount_numerically_consistent
#verify_clean undercount_rejected
#verify_clean omitted_edges_numerically_consistent
#verify_clean omitted_edges_rejected
#verify_clean self_call_cannot_be_ordinary
#verify_clean missing_report
#verify_clean helper_order
#verify_clean reversed_dependency_order
end FormalRV.Examples.RecursionAdmission.Audit
