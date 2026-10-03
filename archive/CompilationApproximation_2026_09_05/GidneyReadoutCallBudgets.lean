import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCallTransport
import FormalRV.QParamSpecPPM.RetainedResourceExecution

/-! Readout call budgets use the caller's actual arithmetic arguments and first matching
saved definition. A finite execution witness rules out a vacuous bound on an unresolved call. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCallBudgets

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open GidneyReadoutCallData
open GidneyReadoutRows (cost)
open RetainedResourceExecution

structure Arguments where
  width : GExpr
  base : GExpr
  stride : GExpr
  recordBase : GExpr

def Arguments.expressions (a : Arguments) : List GExpr :=
  [a.width,a.base,a.stride,a.recordBase]

def Arguments.values (a : Arguments) (env : VarEnv) (ae : ArrEnv) : VarEnv :=
  [("W",a.width.eval env ae),("base",a.base.eval env ae),
    ("stride",a.stride.eval env ae),("cb",a.recordBase.eval env ae)]

theorem bindings (xBasis : Bool) (a : Arguments) (env : VarEnv) (ae : ArrEnv) :
    (savedG xBasis).params.zip (a.expressions.map (fun e ↦ e.eval env ae)) =
      a.values env ae := by
  cases xBasis <;> rfl

theorem reservation (xBasis : Bool) (a : Arguments) (env : VarEnv) (ae : ArrEnv) :
    ResourceUsage.reserved (a.values env ae ++ env) ae (savedG xBasis).body =
      cost xBasis (a.width.eval env ae) := by
  rw [ReservedCostFold.reserved_eq]
  cases xBasis <;> qppm_reduce_resource_syntax <;>
    simp [ReservedCostFold.fold,Arguments.values,nexpr_eval,ResourceUsage.Cost.add,cost]

theorem budget (xBasis : Bool) (gs : PPMGadgetEnv) (a : Arguments)
    (env : VarEnv) (ae : ArrEnv) (placement : MapExpr)
    (found : gs.find? (fun g ↦ g.name == (savedG xBasis).name) = some (savedG xBasis)) :
    Budget gs ae env (.call (savedG xBasis).name a.expressions placement)
      (cost xBasis (a.width.eval env ae)) := by
  apply Budget.call found
  rw [bindings, ← reservation xBasis a env ae]
  apply Budget.resolved
  cases xBasis <;> qppm_kernel_rfl

theorem execution_exists (xBasis : Bool) (gs : PPMGadgetEnv) (a : Arguments)
    (env : VarEnv) (ae : ArrEnv) (placement : MapExpr)
    (found : gs.find? (fun g ↦ g.name == (savedG xBasis).name) = some (savedG xBasis)) :
    ∃ c, Run gs ae env (.call (savedG xBasis).name a.expressions placement) c ∧
      c.LE (cost xBasis (a.width.eval env ae)) := by
  have hrun := Run.call (ae := ae) (env := env) (placement := placement) found
    (show (savedG xBasis).params.length = a.expressions.length by cases xBasis <;> rfl)
    (Run.resolved _ _ (show ResourceUsage.supported (savedG xBasis).body = true by
      cases xBasis <;> qppm_kernel_rfl) (fun _ ↦ false))
  exact ⟨_,hrun,budget xBasis gs a env ae placement found _ hrun⟩

theorem source_arguments (xBasis : Bool) (gs : GadgetEnv) (a : Arguments)
    (env : VarEnv) (ae : ArrEnv)
    (found : gs.find (sourceG xBasis).name = some (sourceG xBasis)) :
    FormalRV.QParam.elabAt gs ae 9 env
      (.call (sourceG xBasis).name a.expressions MapExpr.idM) =
    FormalRV.QParam.elabAt [] ae 8 (a.values env ae) (GidneyReadoutProduction.source xBasis) := by
  rw [FormalRV.QParam.elab_call_idM gs ae 8 env found a.expressions rfl
    (by cases xBasis <;> rfl)]
  cases xBasis <;> qppm_kernel_rfl

#verify_clean bindings
#verify_clean reservation
#verify_clean budget
#verify_clean execution_exists
#verify_clean source_arguments

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCallBudgets
