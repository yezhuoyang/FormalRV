import FormalRV.Compile.CallSummary
import FormalRV.Compile.NativePlanCalls
import FormalRV.QParamSpecPPM.FromQppm

/-! Actual accepted pre-fix sources whose source formals collide with generated families.
The custom-family configuration is recorded alongside the frozen artifacts. -/
namespace FormalRV.Examples.CallSummaries.Audit

open FormalRV.Compile.CallSummary

qppm_file_def dataSource from "FormalRV/Examples/CallSummaries/Before/data_family.qppm"
qppm_file_def logicalSource from "FormalRV/Examples/CallSummaries/Before/ancilla_family.qppm"
qppm_file_def customSource from "FormalRV/Examples/CallSummaries/Before/custom_family.qppm"

def signature (source : FormalRV.QParamPPM.QppmFile) (family : String) : Signature :=
  ⟨((source.gadgets.find? (fun g ↦ g.name == "use")).map (·.params)).getD [],
    family, "LogicalAncilla"⟩

theorem frozen_collisions_refused :
    (signature dataSource "LogicData").check = false ∧
    (signature logicalSource "LogicData").check = false ∧
    (signature customSource "width").check = false := by decide +kernel

#verify_clean frozen_collisions_refused

open FormalRV.Compile

theorem placement_dependent_widths_refused :
    ValidationTraversal.hiddenScalarFormals.all (fun name ↦
      [FormalRV.QEC.Parametric.IdxExpr.var name, .add (.lit 1) (.var name),
        .arr "cost" (.var name), .tableMax "cost" (.var name)].all fun e ↦
        [NativeLoweringPlan.Resources.mk e (.lit 0) (.lit 0) (.lit 0),
          ⟨.lit 0, e, .lit 0, .lit 0⟩, ⟨.lit 0, .lit 0, e, .lit 0⟩,
          ⟨.lit 0, .lit 0, .lit 0, e⟩].all fun r ↦ !NativePlanCalls.widthsCheck r) = true := by
  decide +kernel

theorem table_names_are_not_placement_variables :
    NativePlanCalls.widthsCheck
      ⟨.tableMax "rv_ancillabase" (.var "n"), .arr "rv_database" (.var "n"),
        .lit 0, .lit 0⟩ = true := by decide +kernel

/-- A rejected width would reserve one unit in the caller but request nine after entry. -/
theorem unchecked_width_counterexample :
    let env : TranslationValidation.Environment := { vars := [("rv_ancillabase", 1)] }
    let placement : CallConvention.Bases := ⟨.lit 0, .lit 9, .lit 0, .lit 0, .lit 0⟩
    env.eval (CallSubstitution.index [] (.var "rv_ancillabase")) = 1 ∧
      (CallConvention.environment env [] [] placement).eval (.var "rv_ancillabase") = 9 := by
  decide +kernel

#verify_clean placement_dependent_widths_refused
#verify_clean table_names_are_not_placement_variables
#verify_clean unchecked_width_counterexample

end FormalRV.Examples.CallSummaries.Audit
