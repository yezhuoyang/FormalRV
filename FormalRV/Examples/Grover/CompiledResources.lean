import FormalRV.Examples.Grover.ScopedArtifact
import FormalRV.QParamSpecPPM.Resources.ResourceColumn

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Examples.Grover.CompiledResources

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ResourceColumn
open FormalRV.QParamSpecPPM.ResourceUsage
open FormalRV.Examples.Grover.ScopedArtifact

qppm_resource_def column from "FormalRV/Examples/Grover/Grover.qppm"

theorem supported_body : ResourceUsage.supported body = true := by decide

def cost (n k : Nat) : ResourceUsage.Cost :=
  ⟨7*n + k*(12*n + 168*(n-3) + 192),
   7*n + k*(16*n + 156*(n-3) + 188), k*(28*(n-3)+28)⟩

theorem reserved_cost (env : VarEnv) (ae : ArrEnv) : reserved env ae body =
    cost ((GExpr.var "n").eval env ae) ((GExpr.var "k").eval env ae) := by
  simp [reserved, costAt, body, ResourceUsage.Cost.add, nexpr_eval, Nat.sub_sub, cost]
  ring_nf
  simp

theorem cost_column (env : VarEnv) (ae : ArrEnv) :
    column.cost env ae = cost ((GExpr.var "n").eval env ae) ((GExpr.var "k").eval env ae) := by
  simp [column, Column.cost, nexpr_eval, cost, Nat.sub_sub]
  ring_nf
  simp

theorem complete_resource_column : Correct column body body.ancWidth body.file.cwidth := by
  refine ⟨rfl, supported_body, rfl, ?_⟩
  intro env ae
  refine ⟨(reserved_cost env ae).trans (cost_column env ae).symm, ?_, ?_, rfl, ?_⟩
  · rw [ancilla_width]
    simp [column, nexpr_eval]
  · rw [record_width, ancilla_width]
    simp [column, nexpr_eval]
  · simp [column, body.file, nexpr_eval]
    ring

theorem every_execution_fits_cost (env : VarEnv) (ae : ArrEnv) (choose : List Nat → Bool) :
    (costAt false choose env ae body).LE (column.cost env ae) :=
  complete_resource_column.execution_cost env ae choose

def layout (env : VarEnv) (ae : ArrEnv) : Layout :=
  ⟨body.file.cwidth.eval env ae, column.ancilla.eval env ae, column.record.eval env ae⟩

theorem placement_values (env : VarEnv) (ae : ArrEnv) :
    (layout env ae).ancBase = (GExpr.var "rec").eval env ae +
      2 * (GExpr.var "n").eval env ae ∧
    (layout env ae).recordBase = (layout env ae).ancBase + column.ancilla.eval env ae ∧
    (layout env ae).parityWire = (layout env ae).ancBase +
      4 * column.ancilla.eval env ae := by
  simp [layout, column, body.file, Layout.ancBase, Layout.recordBase, Layout.parityWire,
    nexpr_eval]
  ring_nf
  simp

theorem admitted_regions (env : VarEnv) (ae : ArrEnv) (dim : Nat)
    (hfit : Fits column env ae dim) :
    (∀ a < (layout env ae).ancilla,
      (layout env ae).ancBase + a < (layout env ae).recordBase) ∧
    (∀ r < (layout env ae).record,
      (layout env ae).recordBase + r < (layout env ae).parityWire) ∧
    (layout env ae).parityWire < dim :=
  (layout env ae).regions dim (complete_resource_column.layout_fits env ae dim hfit)

theorem source_register_alone_is_insufficient :
    ¬ Fits column [("n", 2), ("k", 1), ("rec", 2)] [] 6 := by
  unfold Fits
  decide

theorem layout_admission_is_inhabited :
    Fits column [("n", 2), ("k", 1), ("rec", 2)] [] 463 := by
  unfold Fits
  decide

#verify_clean complete_resource_column
#verify_clean every_execution_fits_cost
#verify_clean placement_values
#verify_clean admitted_regions
#verify_clean source_register_alone_is_insufficient
#verify_clean layout_admission_is_inhabited

end FormalRV.Examples.Grover.CompiledResources
