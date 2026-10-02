import FormalRV.QParamSpecPPM.ClosedScopeSpine

/-! Closed parameter and allocation expressions cannot read a dynamic record array. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedIndexArrays

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

theorem closed (e : GExpr) (h : closedE e = true) : e.arrSyms = [] := by
  induction e <;> simp_all [closedE, FormalRV.Symbolic.NExpr.arrSyms]

theorem add (a b : GExpr) (ha : a.arrSyms = []) (hb : b.arrSyms = []) :
    (ScopedCalls.addIndex a b).arrSyms = [] := by
  unfold ScopedCalls.addIndex
  split <;> simp_all [FormalRV.Symbolic.NExpr.arrSyms]

theorem mul (a b : GExpr) (ha : a.arrSyms = []) (hb : b.arrSyms = []) :
    (ScopedCalls.mulIndex a b).arrSyms = [] := by
  unfold ScopedCalls.mulIndex
  split <;> simp_all [FormalRV.Symbolic.NExpr.arrSyms]

theorem advance (base : GExpr) (n : Nat) (hb : base.arrSyms = []) :
    (ClosedScopeSpine.advance base n).arrSyms = [] := by
  induction n with
  | zero => exact hb
  | succ n ih => exact add _ _ ih rfl

#verify_clean closed
#verify_clean add
#verify_clean mul
#verify_clean advance

end FormalRV.QParamSpecPPM.ClosedIndexArrays
