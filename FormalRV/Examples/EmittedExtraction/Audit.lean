import FormalRV.Examples.EmittedExtraction.Nested

/-!
# Mutation checks of the emitted nested extraction site

This module checks the extraction `site` of the actual native nested T/Y+/CCZ output with
`EmittedExtraction.siteCheck`: the site is `accepted` and its parent count is `nested_parent_count`,
while mutations are refused (`missing_parents`, `missing_workspace`, `short_workspace`,
`reversed_workspace`, `short_records`, `wrong_rounds`, `wrong_operand_count`, `colliding_scopes`).
These mutations are negative controls, not claims that the current compiler emits the mutated programs.
-/

namespace FormalRV.Examples.EmittedExtraction.Audit
open FormalRV.Compile FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)

def sites := (EmittedExtraction.allStatements Nested.target).filterMap fun s ↦ match s with
  | .extract _ (some site) => some site
  | _ => none

def site : ExtractSite := sites[0]'(by decide +kernel)
def code := CodeInterpretation.steane

theorem accepted : EmittedExtraction.siteCheck code (.lit 3) site = true := by decide +kernel

theorem nested_parent_count (env : Environment) :
    (TranslationValidation.parents env (site.eparents.getD [])).length = 3 := by
  have exact := EmittedExtraction.parent_count
    (xs := site.eparents.getD []) (by decide +kernel) env
  have count : NativeParentCount.count (site.eparents.getD []) = .lit 3 := by decide +kernel
  rw [count] at exact
  exact exact.symm

theorem missing_parents : EmittedExtraction.siteCheck code (.lit 3)
    { site with eparents := none } = false := by decide +kernel

theorem missing_workspace : EmittedExtraction.siteCheck code (.lit 3)
    { site with eanc := none } = false := by decide +kernel

theorem short_workspace : EmittedExtraction.siteCheck code (.lit 3)
    { site with eanc := site.eanc.map fun band ↦
      { band with hi := .sub band.hi (.lit 1) } } = false := by decide +kernel

theorem reversed_workspace : EmittedExtraction.siteCheck code (.lit 3)
    { site with eanc := site.eanc.map fun band ↦
      { lo := band.hi, hi := band.lo } } = false := by decide +kernel

theorem short_records : EmittedExtraction.siteCheck code (.lit 3)
    { site with edst := { site.edst with hi := .sub site.edst.hi (.lit 1) } } = false := by
  decide +kernel

theorem wrong_rounds : EmittedExtraction.siteCheck code (.lit 2) site = false := by
  decide +kernel

theorem wrong_operand_count : EmittedExtraction.siteCheck code (.lit 3)
    { site with eblocks := 1 } = false := by decide +kernel

/-- Losing the inner relocation offset aliases the outer T block despite different scopes. -/
theorem colliding_scopes : EmittedExtraction.siteCheck code (.lit 3)
    { site with eparents := site.eparents.map fun ps ↦ ps.map fun f ↦
      if f.boundDepth = 2 then { f with patch := .lit 0 } else f } = false := by
  decide +kernel

#verify_clean accepted
#verify_clean nested_parent_count
#verify_clean missing_parents
#verify_clean missing_workspace
#verify_clean short_workspace
#verify_clean reversed_workspace
#verify_clean short_records
#verify_clean wrong_rounds
#verify_clean wrong_operand_count
#verify_clean colliding_scopes
end FormalRV.Examples.EmittedExtraction.Audit
