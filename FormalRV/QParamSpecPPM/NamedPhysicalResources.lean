import FormalRV.QParamSpecPPM.ResourceFunctionComposition
import FormalRV.QParamSpecPPM.AuthoredResourceColumn

/-! One numerical-column rule for saved named resource functions. Count proofs may be
recursive; layout values are required to match the actual scoped widths. This rule does not
infer quantum error or admission solely from a numerical resource row. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.NamedPhysicalResources

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open FormalRV.QParamSpec.QParamSpec ResourceExpressions ResourceUsage

def column (counts : Counts) (ancilla record dataEnd : String) : AuthoredResourceColumn.Column :=
  { meas := counts.meas, frame := counts.frame, magicT := counts.magicT,
    synthEps := counts.synthEps, bound := .upper, ancilla := .var ancilla,
    record := .var record, parity := .lit 1,
    embedding := .add (.add (.add (.var dataEnd) (.var ancilla)) (.var record)) (.lit 1) }

theorem correct (counts : Counts) (ancilla record dataEnd : String)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (p : QParamPPMAST) (aw dw : GExpr)
    (env : VarEnv) (ae : ArrEnv)
    (hc : counts.Value de fuel c (reserved env ae p))
    (ha : c.lookupVar ancilla = (aw.eval env ae : ℂ))
    (hr : c.lookupVar record = ((ToCirc.mWidth p).eval env ae : ℂ))
    (hd : c.lookupVar dataEnd = (dw.eval env ae : ℂ)) :
    AuthoredResourceColumn.CorrectAt (column counts ancilla record dataEnd) de fuel c p aw dw
      env ae ∧ SExpr.evalF de fuel c (column counts ancilla record dataEnd).synthEps = 0 := by
  refine ⟨⟨hc.1, hc.2.1, hc.2.2.1, ?_, ?_, ?_, ?_⟩, hc.2.2.2⟩
  · exact (evalF_var_any de fuel c ancilla).trans ha
  · exact (evalF_var_any de fuel c record).trans hr
  · simpa using evalF_lit_any de fuel c 1
  · simp only [column, evalF_add_any, evalF_var_any, evalF_lit_any, ha, hr, hd,
      Nat.cast_add, Nat.cast_one]

theorem execution (counts : Counts) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (hc : counts.Value de fuel c (reserved env ae p)) (choose : List Nat → Bool) :
    (costAt false choose env ae p).LE
      ⟨toN (SExpr.evalF de fuel c counts.meas), toN (SExpr.evalF de fuel c counts.frame),
        toN (SExpr.evalF de fuel c counts.magicT)⟩ := by
  simpa only [hc.1, hc.2.1, hc.2.2.1, toN, toI_natCast, Int.toNat_natCast] using
    execution_le_reserved p env ae choose

#verify_clean correct
#verify_clean execution

end FormalRV.QParamSpecPPM.NamedPhysicalResources
