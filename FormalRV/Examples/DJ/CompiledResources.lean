import FormalRV.Examples.DJ.ScopedArtifact
import FormalRV.QParamSpecPPM.Resources.ResourceColumn

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Examples.DJ.CompiledResources

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ResourceColumn
open FormalRV.QParamSpecPPM.ResourceUsage
open FormalRV.Examples.DJ.ScopedArtifact

qppm_resource_def column from "FormalRV/Examples/DJ/DJ.qppm"

theorem supported_body : ResourceUsage.supported body = true := by decide

theorem reserved_cost (env : VarEnv) (ae : ArrEnv) : reserved env ae body =
    ⟨19 * (GExpr.var "n").eval env ae + 6,
     21 * (GExpr.var "n").eval env ae + 7, 0⟩ := by
  simp [reserved, costAt, body, ResourceUsage.Cost.add, nexpr_eval]
  omega

theorem cost_column (env : VarEnv) (ae : ArrEnv) :
    column.cost env ae =
      ⟨19 * (GExpr.var "n").eval env ae + 6,
       21 * (GExpr.var "n").eval env ae + 7, 0⟩ := by
  -- The artifact's column is printed in the canonical spelling (`19·n+6`), so `simp` closes it.
  simp [column, Column.cost, nexpr_eval]

theorem complete_resource_column : Correct column body body.ancWidth body.file.cwidth := by
  refine ⟨rfl, supported_body, rfl, ?_⟩
  intro env ae
  refine ⟨(reserved_cost env ae).trans (cost_column env ae).symm, ?_, ?_, rfl, ?_⟩
  · rw [ancilla_width]
    simp [column, nexpr_eval]
  · rw [record_width]
    simp [column, nexpr_eval]
  · simp [column, body.file, nexpr_eval]
    omega

theorem every_execution_fits_cost (env : VarEnv) (ae : ArrEnv) (choose : List Nat → Bool) :
    (costAt false choose env ae body).LE (column.cost env ae) :=
  complete_resource_column.execution_cost env ae choose

def layout (env : VarEnv) (ae : ArrEnv) : Layout :=
  ⟨body.file.cwidth.eval env ae, column.ancilla.eval env ae, column.record.eval env ae⟩

theorem placement_values (env : VarEnv) (ae : ArrEnv) :
    (layout env ae).ancBase = 2 * (GExpr.var "n").eval env ae + 1 ∧
    (layout env ae).recordBase = 11 * (GExpr.var "n").eval env ae + 4 ∧
    (layout env ae).parityWire = 38 * (GExpr.var "n").eval env ae + 13 := by
  simp [layout, column, body.file, Layout.ancBase, Layout.recordBase, Layout.parityWire,
    nexpr_eval]
  omega

theorem admitted_regions (env : VarEnv) (ae : ArrEnv) (dim : Nat)
    (hfit : Fits column env ae dim) :
    (∀ a < (layout env ae).ancilla,
      (layout env ae).ancBase + a < (layout env ae).recordBase) ∧
    (∀ r < (layout env ae).record,
      (layout env ae).recordBase + r < (layout env ae).parityWire) ∧
    (layout env ae).parityWire < dim :=
  (layout env ae).regions dim (complete_resource_column.layout_fits env ae dim hfit)

/-- The historical source-sized bound does not admit this flat resource embedding. -/
theorem old_compiler_bound_is_insufficient : ¬ Fits column [("n", 1)] [] 20 := by
  unfold Fits
  decide

theorem layout_admission_is_inhabited : Fits column [("n", 1)] [] 52 := by
  unfold Fits
  decide

#verify_clean complete_resource_column
#verify_clean every_execution_fits_cost
#verify_clean placement_values
#verify_clean admitted_regions
#verify_clean old_compiler_bound_is_insufficient
#verify_clean layout_admission_is_inhabited

end FormalRV.Examples.DJ.CompiledResources
