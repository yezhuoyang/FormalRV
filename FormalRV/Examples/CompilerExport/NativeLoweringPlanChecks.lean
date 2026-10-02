import FormalRV.Examples.CompilerExport.RecursivePortPlanFixture
import FormalRV.Examples.CompilerExport.RecursivePortReturnChecks

/-! Inspect private native state from the actual recursive CCZ compilation. Root association,
finite self-call summaries and guarded binding snapshots are checked without constructing a
callee correctness receipt. These checks do not yet validate every plan transition. -/
namespace FormalRV.CompilerExportTests.NativeLoweringPlanChecks

open FormalRV.Compile
open NativeLoweringPlan
open RecursivePortPlanFixture (source target normalizedSource plans qecText)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

noncomputable def steps : Plan → List Step :=
  Plan.rec (motive_1 := fun _ ↦ List Step) (motive_2 := fun _ ↦ List Step)
    (fun step _ children ↦ step :: children) [] (fun _ _ head tail ↦ head ++ tail)

def body : Plan := plans[0].2

theorem source_bytes :
    ArtifactRead.source RecursivePortReturnChecks.sourceBytes = some source :=
  RecursivePortReturnChecks.source_read

theorem normalized_source : normalizedSource = source := rfl

theorem target_bytes :
    ArtifactRead.target qecText = some RecursivePortReturnChecks.target := by
  have same : qecText = RecursivePortReturnChecks.targetBytes := by
    apply String.ext
    unfold qecText RecursivePortReturnChecks.targetBytes
    simp only [String.toList_ofList]
  rw [same]
  exact RecursivePortReturnChecks.target_read

theorem same_target_ast : target = RecursivePortRewriteFixture.target := rfl

theorem fourteen_body_nodes : (steps body).length = 14 := by decide +kernel

noncomputable def selfCall : Step := ((steps body).find? (fun s ↦
  s.callee.any (fun c ↦ c.selfRank.isSome))).get (by decide +kernel)

noncomputable def selfSummary : Callee := selfCall.callee.get (by decide +kernel)

theorem finite_self_summary : selfSummary.name = "restore" ∧
    selfSummary.selfRank = some "d" ∧ selfSummary.body = .skip ∧
    selfSummary.recursion = none ∧ selfSummary.records.map RecordExport.register = [.c] ∧
    selfSummary.records.all (fun e ↦ e.isOpaque && e.maybeWritten) = true ∧
    selfSummary.ports = [.uncertain none
      "recursive call source ancilla writes require a fixed-point port-binding analysis"] := by
  decide +kernel

theorem solved_widths (n : Nat) :
    let env : TranslationValidation.Environment := { vars := [("d", n)] }
    env.eval selfSummary.widths.syndrome = 0 ∧
    env.eval selfSummary.widths.physical = 6 * (n + 1) ∧
    env.eval selfSummary.widths.logical = 7 * (n + 1) ∧
    env.eval selfSummary.widths.records = 4 * (n + 1) := by
  change 0 = 0 ∧ (n + 1) * 6 = 6 * (n + 1) ∧
    (n + 1) * 7 = 7 * (n + 1) ∧ (n + 1) * 4 = 4 * (n + 1)
  simp [Nat.mul_comm]

noncomputable def guardPlan : Plan :=
  let findGuard : Plan → Option Plan :=
    Plan.rec (motive_1 := fun _ ↦ Option Plan) (motive_2 := fun _ ↦ Option Plan)
      (fun s children found ↦ match s.source with
        | .cond _ _ => some (.node s children)
        | _ => found)
      none (fun _ _ head tail ↦ head.orElse (fun _ ↦ tail))
  (findGuard body).get (by decide +kernel)

theorem guarded_port_snapshot :
    guardPlan.step.after.resources.logical = guardPlan.children[0].step.after.resources.logical ∧
    (match guardPlan.children[0].step.after.ports.head? with
      | some (.prepared (.lit 8) _ _) => true | _ => false) = true ∧
    (match guardPlan.step.after.ports.head? with
      | some (.uncertain (some (.lit 8)) _) => true | _ => false) = true := by
  decide +kernel

theorem missing_main_refused : checkRoots normalizedSource target [plans[0]] = false := by
  decide +kernel

theorem duplicate_root_refused :
    checkRoots normalizedSource target (plans[0] :: plans) = false := by
  decide +kernel

def wrongBody : Plan := .node { body.step with target := .skip } body.children

theorem wrong_emission_refused :
    checkRoots normalizedSource target [(some "restore", wrongBody), plans[1]] = false := by
  decide +kernel

#verify_clean source_bytes
#verify_clean normalized_source
#verify_clean target_bytes
#verify_clean same_target_ast
#verify_clean fourteen_body_nodes
#verify_clean finite_self_summary
#verify_clean solved_widths
#verify_clean guarded_port_snapshot
#verify_clean missing_main_refused
#verify_clean duplicate_root_refused
#verify_clean wrong_emission_refused

end FormalRV.CompilerExportTests.NativeLoweringPlanChecks
