import FormalRV.QParamPPM.ScopedCalls
import FormalRV.Verifier.ProofGate

/-! Reuse the scoper's proved arithmetic constructors to compact reservation expressions
before scalar proof search. This changes proof-side expressions only, not saved programs. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CompactIndex

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM.ScopedCalls

def compact : GExpr → GExpr
  | .add a b => addIndex (compact a) (compact b)
  | .mul a b => mulIndex (compact a) (compact b)
  | e => e

theorem eval (e : GExpr) (env : VarEnv) (ae : ArrEnv) :
    (compact e).eval env ae = e.eval env ae := by
  induction e with
  | add a b ha hb => simp only [compact, addIndex_eval, ha, hb, nexpr_eval]
  | mul a b ha hb => simp only [compact, mulIndex_eval, ha, hb, nexpr_eval]
  | _ => rfl

#verify_clean eval

end FormalRV.QParamSpecPPM.CompactIndex
