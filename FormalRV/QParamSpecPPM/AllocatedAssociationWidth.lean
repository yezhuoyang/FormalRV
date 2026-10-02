import FormalRV.QParamSpecPPM.AllocatedAssociation

/-! Reassociation preserves the evaluated record width and its free variables. Loop bodies
remain opaque here. The pitch corollary applies only after proving the loop binder absent;
it never identifies differently associated symbolic width expressions. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.AllocatedAssociation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM ToCirc

theorem Shape.width_eval {a b : QParamPPMAST} (s : Shape a b)
    (env : VarEnv) (ae : ArrEnv) : (mWidth a).eval env ae = (mWidth b).eval env ae := by
  induction s with
  | refl => rfl
  | app _ _ ihx ihy => simp only [mWidth, nexpr_eval, ihx, ihy]
  | assoc => simp only [mWidth, nexpr_eval, Nat.add_assoc]
  | unassoc => simp only [mWidth, nexpr_eval, Nat.add_assoc]
  | dropLeft => simp only [mWidth, nexpr_eval, Nat.zero_add]
  | addLeft => simp only [mWidth, nexpr_eval, Nat.zero_add]
  | dropRight => simp only [mWidth, nexpr_eval, Nat.add_zero]
  | addRight => simp only [mWidth, nexpr_eval, Nat.add_zero]
  | trans _ _ ihx ihy => exact ihx.trans ihy

theorem Shape.width_freeVars {a b : QParamPPMAST} (s : Shape a b)
    (bound : List String) : (mWidth a).freeVars bound = (mWidth b).freeVars bound := by
  induction s with
  | refl => rfl
  | app _ _ ihx ihy => simp only [mWidth, FormalRV.Symbolic.NExpr.freeVars, ihx, ihy]
  | assoc => simp only [mWidth, FormalRV.Symbolic.NExpr.freeVars, List.append_assoc]
  | unassoc => simp only [mWidth, FormalRV.Symbolic.NExpr.freeVars, List.append_assoc]
  | dropLeft => simp only [mWidth, FormalRV.Symbolic.NExpr.freeVars, List.nil_append]
  | addLeft => simp only [mWidth, FormalRV.Symbolic.NExpr.freeVars, List.nil_append]
  | dropRight => simp only [mWidth, FormalRV.Symbolic.NExpr.freeVars, List.append_nil]
  | addRight => simp only [mWidth, FormalRV.Symbolic.NExpr.freeVars, List.append_nil]
  | trans _ _ ihx ihy => exact ihx.trans ihy

theorem Shape.recordPitch_eval {a b : QParamPPMAST} (s : Shape a b)
    (v : String) (hi : GExpr) (fresh : v ∉ (mWidth a).freeVars [])
    (env : VarEnv) (ae : ArrEnv) :
    (recordPitch v hi (mWidth a)).eval env ae =
      (recordPitch v hi (mWidth b)).eval env ae := by
  have fresh' : v ∉ (mWidth b).freeVars [] := by rwa [← s.width_freeVars []]
  simp only [recordPitch, FormalRV.QParam.ExprBounds.upperBound_of_not_free v hi _ fresh,
    FormalRV.QParam.ExprBounds.upperBound_of_not_free v hi _ fresh', Option.getD_some]
  exact s.width_eval env ae

#verify_clean Shape.width_eval
#verify_clean Shape.width_freeVars
#verify_clean Shape.recordPitch_eval

end FormalRV.QParamSpecPPM.AllocatedAssociation
