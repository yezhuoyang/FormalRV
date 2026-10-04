import FormalRV.Compile.NativePlan.NativePlanCalls
import FormalRV.Examples.CompilerExport.RecursivePortPlanFixture

/-! Corrupt actual native calls while retaining all earlier resource checks. -/
namespace FormalRV.CompilerExportTests.NativePlanCallControls
open FormalRV.Compile NativeLoweringPlan NativePlanReservations
open FormalRV.QParamQEC.Syntax
open RecursivePortPlanFixture (normalizedSource target plans)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def root : Plan := (plans.find? (fun entry ↦ entry.1 == none)).getD plans[0] |>.2

def moveArgument (i : Nat) : Plan :=
  let body := match root.step.target with
    | .call name args => .call name (args.modify i (fun e ↦ .add e (.lit 1)))
    | body => body
  .node { root.step with target := body } []

def eraseSummary : Plan :=
  let callee := root.step.callee.map (fun c ↦ { c with widths := zero })
  let stop := { root.step.after with resources := root.step.before.resources }
  .node { root.step with callee := callee, after := stop } []

def loseCursor (i : Nat) : Plan :=
  let r := root.step.after.resources
  let r := match i with
    | 0 => { r with physical := .lit 0 }
    | 1 => { r with logical := .lit 0 }
    | _ => { r with records := .lit 0 }
  .node { root.step with after := { root.step.after with resources := r } } []

def wrongBody : Plan :=
  .node { root.step with callee := root.step.callee.map (fun c ↦ { c with body := .skip }) } []

def wrongFormals : Plan :=
  let callee := root.step.callee.map
    (fun c ↦ { c with formals := "wrong_parameter" :: c.formals.drop 1 })
  .node { root.step with callee := callee } []

def wrongRank : Plan :=
  let callee := root.step.callee.map (fun c ↦ { c with selfRank := some "n" })
  .node { root.step with callee := callee } []

def mutations : List Plan :=
  [moveArgument 1, moveArgument 2, moveArgument 3, moveArgument 4, moveArgument 5,
   eraseSummary, loseCursor 0, loseCursor 1, loseCursor 2, wrongBody, wrongFormals, wrongRank]

noncomputable def selfCall : Plan :=
  let body := (plans.find? (fun entry ↦ entry.1 == some "restore")).getD plans[0] |>.2
  ((NativePlanCoverage.nodes body).find? fun p ↦
    p.step.callee.any (fun c ↦ c.selfRank.isSome)).getD body

noncomputable def zeroRecursiveSummary : Plan :=
  let callee := selfCall.step.callee.map (fun c ↦ { c with widths := zero })
  let stop := { selfCall.step.after with resources := selfCall.step.before.resources }
  .node { selfCall.step with callee := callee, after := stop } []

noncomputable def missingRecursiveReport : Plan :=
  let callee := selfCall.step.callee.map (fun c ↦ { c with recursion := none })
  .node { selfCall.step with callee := callee } []

theorem actual_calls : NativePlanCalls.checkFile normalizedSource target plans = true := by
  decide +kernel

theorem previous_checks_miss_call_errors :
    ∀ p ∈ mutations, NativePlanCoverage.check p = true ∧
      NativePlanReservations.check p = true ∧
      NativePlanMeasurements.check target.codes[0] target.mergedDecls p = true := by
  decide +kernel

theorem call_errors_refused :
    ∀ p ∈ mutations, NativePlanCalls.check normalizedSource target plans none p = false := by
  decide +kernel

theorem recursive_summary_refused :
    ∀ p ∈ [zeroRecursiveSummary, missingRecursiveReport],
      NativePlanCoverage.check p = true ∧ NativePlanReservations.check p = true ∧
      NativePlanMeasurements.check target.codes[0] target.mergedDecls p = true ∧
      NativePlanCalls.check normalizedSource target plans (some "restore") p = false := by
  decide +kernel

#verify_clean actual_calls
#verify_clean previous_checks_miss_call_errors
#verify_clean call_errors_refused
#verify_clean recursive_summary_refused
end FormalRV.CompilerExportTests.NativePlanCallControls
