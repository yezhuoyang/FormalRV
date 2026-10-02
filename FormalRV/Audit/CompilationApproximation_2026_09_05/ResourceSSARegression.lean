import FormalRV.QParamSpecPPM.SSAReservation
import FormalRV.QParamSpecPPM.ResourceDerivationSoundness

/-! Structural positive and negative regressions. These use symbolic loop parameters;
the failing cases change actual destinations, not a detached allocation model. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ResourceSSARegression

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)

def down : QParamPPMAST :=
  .forRangeDown "i" (.var "n") (.prepMagic .yState (.var "i"))

def repeated : QParamPPMAST :=
  .forRange "i" (.lit 0) (.var "n") (.prepMagic .yState (.lit 0))

def env (n : Nat) : VarEnv := [("n", n)]

theorem descending_ssa (n : Nat) : SSAReservation.Verified down (env n) [] := by
  refine ⟨rfl, ?_⟩
  intro r
  cases r <;>
    simp [down, env, SSAReservation.conditions, SSAReservation.width,
      SSAReservation.destination, ToCirc.recordPitch, FormalRV.QParam.ExprBounds.upperBound,
      FormalRV.Symbolic.NExpr.freeVars, nexpr_eval]

theorem repeated_handle_rejected (n : Nat) (hn : 2 ≤ n) :
    ¬ SSAReservation.Verified repeated (env n) [] := by
  intro h
  have hc := h.2 .anc
  simp [repeated, env, SSAReservation.conditions, SSAReservation.width,
    SSAReservation.destination, ToCirc.recordPitch, FormalRV.QParam.ExprBounds.upperBound,
    FormalRV.Symbolic.NExpr.freeVars, nexpr_eval] at hc
  have := hc 1 (by omega)
  omega

def guardedAllocation : QParamPPMAST := .cond ⟨.lit 0, .c⟩ (.prepMagic .yState (.lit 0))

theorem guarded_reservation_counted (env : VarEnv) (ae : ArrEnv) :
    (SSAReservation.width .anc guardedAllocation).eval env ae = 1 := rfl

def branchAlias : QParamPPMAST :=
  .ite (.nonzero (.var "n")) (.prepMagic .yState (.lit 0))
    (.prepMagic .yState (.lit 0))

theorem branch_reservation_alias_rejected (env : VarEnv) (ae : ArrEnv) :
    ¬ SSAReservation.Verified branchAlias env ae := by
  intro h
  have hc := h.2 .anc
  simp [branchAlias, SSAReservation.conditions, SSAReservation.width,
    SSAReservation.destination, nexpr_eval] at hc

theorem unresolved_call_refused :
    ResourceExpressions.derive [] none (.call "missing" [] .idM) =
      .error "unresolved resource call `missing`" := rfl

theorem unresolved_rotation_refused :
    ResourceExpressions.derive [] none
      (.ppmRot false [] (.lit 8) (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.lit 0)) =
      .error "physical resource count needs a resolved synthesis implementation" := rfl

theorem index_remainder_zero :
    ResourceExpressions.index (.mod (.var "n") (.lit 0)) =
      .ok (.iteCmp .eq (.lit 0) (.lit 0) (.var "n") (.mod (.var "n") (.lit 0))) := rfl

#verify_clean descending_ssa
#verify_clean repeated_handle_rejected
#verify_clean guarded_reservation_counted
#verify_clean branch_reservation_alias_rejected
#verify_clean unresolved_call_refused
#verify_clean unresolved_rotation_refused
#verify_clean index_remainder_zero

end FormalRV.Audit.CompilationApproximation_2026_09_05.ResourceSSARegression
