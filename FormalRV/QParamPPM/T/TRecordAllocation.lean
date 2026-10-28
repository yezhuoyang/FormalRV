import FormalRV.QParamPPM.T.TInjectionPin

/-!
# Parametric record arithmetic of the T injection allocation

This module gives parametric record arithmetic for the actual local quarter/T allocation of
`TInjectionPin`: `advance_eval` and `record_eval` evaluate the symbolic records, `records_distinct` and
`record_zero_origin` keep local slots distinct, and `injection_next_eval` and
`injection_record_before_next` place every allocated slot before the next cursor. No parameter is
evaluated at a sample environment: every formula holds for arbitrary scalar and array inputs.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.TInjectionPin

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.ContextualAllocation

theorem advance_eval (n : Nat) (base : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (advance n base).eval env aenv = base.eval env aenv + n := by
  induction n with
  | zero => simp [advance]
  | succ n ih => simp only [advance, nexpr_eval, ih, Nat.add_assoc]

theorem record_eval (cfg : Placement) (base : GExpr) (n : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    (record cfg base n).eval env aenv =
      cfg.mBase.eval env aenv + base.eval env aenv + n := by
  simp only [record, nexpr_eval, advance_eval, Nat.add_assoc]

/-- Distinct local slots remain distinct for all symbolic bases; Nat addition never wraps. -/
theorem records_distinct (cfg : Placement) (base : GExpr) (i j : Nat)
    (h : i ≠ j) (env : VarEnv) (aenv : ArrEnv) :
    (record cfg base i).eval env aenv ≠ (record cfg base j).eval env aenv := by
  simp only [record_eval]
  omega

theorem record_zero_origin (cfg : Placement) (env : VarEnv) (aenv : ArrEnv) :
    (record cfg (.lit 0) 0).eval env aenv = cfg.mBase.eval env aenv := by
  simp only [record_eval, nexpr_eval, Nat.add_zero]

theorem injection_next_eval (cfg : Placement) (st : Cursor) (neg : Bool)
    (env : VarEnv) (aenv : ArrEnv) :
    (injectionCursor cfg st neg).base.eval env aenv =
      st.base.eval env aenv + (if neg then 9 else 6) := by
  cases neg <;> simp [injectionCursor, prefixCursor, quarterCursor, advance_eval, Nat.add_assoc]

/-- Every allocated slot lies before the next cursor, for either sign of injection. -/
theorem injection_record_before_next (cfg : Placement) (st : Cursor) (neg : Bool)
    (k : Nat) (hk : k < if neg then 9 else 6) (env : VarEnv) (aenv : ArrEnv) :
    (record cfg st.base k).eval env aenv <
      cfg.mBase.eval env aenv + (injectionCursor cfg st neg).base.eval env aenv := by
  rw [record_eval, injection_next_eval]
  omega

#verify_clean FormalRV.QParamPPM.TInjectionPin.advance_eval
#verify_clean FormalRV.QParamPPM.TInjectionPin.records_distinct
#verify_clean FormalRV.QParamPPM.TInjectionPin.record_zero_origin
#verify_clean FormalRV.QParamPPM.TInjectionPin.injection_next_eval
#verify_clean FormalRV.QParamPPM.TInjectionPin.injection_record_before_next

end FormalRV.QParamPPM.TInjectionPin
