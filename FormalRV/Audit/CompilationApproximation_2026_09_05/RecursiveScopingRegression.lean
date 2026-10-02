import FormalRV.QParamSpecPPM.ScopedInterpretation
import FormalRV.Verifier.ProofGate

/-! A parameter branch with an unreachable recursive arm is still visited by the current
symbolic scoper. Increasing its finite syntax fuel cannot admit this program. This small
counterexample isolates an admission limitation; it is not a proof about a saved Shor body. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.RecursiveScopingRegression

open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.Shor.Program.GateLang

def guard : GPred := .isZero (.lit 0)
def again : QParamPPMAST := .call "again" [] (.gen (.var idxVar))
def body : QParamPPMAST := .ite guard .nop again
def gadgets : PPMGadgetEnv := [⟨"again", [], body⟩]

theorem selected_arm_terminates (env : VarEnv) (ae : ArrEnv) :
    guard.eval env ae = true := rfl

theorem body_substitution (avoid : List String) : body.substEWithAvoid avoid [] = body := rfl

theorem call_refuses_of_body (fuel : Nat) (base : GExpr)
    (h : inlineAt gadgets fuel base [] body = none) :
    inlineAt gadgets (fuel+1) base [] again = none := by
  change (do
    let (b, next, _) ← inlineAt gadgets fuel base []
      (body.substEWithAvoid (base.freeVars [] ++ (.gen (.var idxVar) : MapExpr).freeVars []) [])
    pure (b, next, [])) = none
  rw [body_substitution, h]
  rfl

theorem body_refused (fuel : Nat) (base : GExpr) :
    inlineAt gadgets fuel base [] body = none := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      cases fuel with
      | zero => rfl
      | succ fuel =>
        have hcall := call_refuses_of_body fuel base (ih fuel (by omega))
        change (do
          let (b, last, _) ← inlineAt gadgets (fuel+1) base [] again
          pure (QParamPPMAST.ite guard .nop b, last, [])) = none
        rw [hcall]
        rfl

theorem every_finite_fuel_refused (fuel : Nat) :
    inlineCallsScoped gadgets fuel body = none := by
  simp [inlineCallsScoped, body_refused]

#verify_clean selected_arm_terminates
#verify_clean body_substitution
#verify_clean call_refuses_of_body
#verify_clean body_refused
#verify_clean every_finite_fuel_refused

end FormalRV.Audit.CompilationApproximation_2026_09_05.RecursiveScopingRegression
