import FormalRV.Compile.NativePlan.NativePlanCoverage
import FormalRV.Examples.CompilerExport.RecursivePortPlanFixture
import FormalRV.Examples.CompilerExport.RotationFixtures

/-! Actual recursive CCZ lowering evidence, including controls invisible to root association. -/
namespace FormalRV.CompilerExportTests.NativePlanCoverageControls
open FormalRV.Compile NativeLoweringPlan NativePlanCoverage
open RecursivePortPlanFixture (normalizedSource target plans)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem actual_coverage : checkFile normalizedSource target plans = true := by decide +kernel

def root : Plan := plans[0].2
def noChildren : Plan := .node root.step []
def duplicateChildren : Plan := .node root.step (root.children ++ root.children)
def wrongChildEmission : Plan := .node root.step (root.children.map fun child ↦
  .node { child.step with target := .skip } child.children)
def brokenSequenceState : Plan := .node root.step (root.children.map fun child ↦
  .node { child.step with serialBefore := child.step.serialBefore + 1 } child.children)

def mutations : List Plan :=
  [noChildren, duplicateChildren, wrongChildEmission, brokenSequenceState]

theorem old_check_misses_mutations : ∀ p ∈ mutations,
    checkRoots normalizedSource target [(plans[0].1, p), plans[1]] = true := by
  decide +kernel

theorem structural_mutations_refused : ∀ p ∈ mutations, check p = false := by
  decide +kernel

noncomputable def preparation : Plan := ((nodes root).find? fun p ↦
  match p.step.source with | .prepMagic _ _ => true | _ => false).getD root

noncomputable def missingDelivery : Plan := .node
  { preparation.step with target := .skip } preparation.children

theorem original_preparation_checked : check preparation = true := by decide +kernel

theorem coherent_leaf_deletion_old_check :
    checkRoots { normalizedSource with gadgets := [], progBody := some preparation.step.source }
      { target with gadgets := [], body := .skip } [(none, missingDelivery)] = true := by
  decide +kernel

theorem coherent_leaf_deletion_refused : check missingDelivery = false := by decide +kernel

theorem actual_rotation_rounds : codeRounds 3 RotationPositive.target.body = true := by
  decide +kernel

theorem wrong_rotation_rounds_refused : codeRounds 3 RotationWrongRounds.target.body = false := by
  decide +kernel

#verify_clean actual_coverage
#verify_clean old_check_misses_mutations
#verify_clean structural_mutations_refused
#verify_clean original_preparation_checked
#verify_clean coherent_leaf_deletion_old_check
#verify_clean coherent_leaf_deletion_refused
#verify_clean actual_rotation_rounds
#verify_clean wrong_rotation_rounds_refused
end FormalRV.CompilerExportTests.NativePlanCoverageControls
