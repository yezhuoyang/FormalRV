import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTailAt

/-! The caller-entry suffix's actual error fits the artifact's existing synthesis budget. -/

set_option autoImplicit false
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTailAt
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open CitedCallSemantics ContextualAllocation
open FormalRV.QParamSpec.QParamSpec

theorem fits_budget (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) (env : VarEnv)
    (de : DefEnv) (fuel : Nat) (ctx : Ctx) :
    ((certificate dim D R M s a off hi hs).packet.bounds env).error ≤
      (SExpr.evalF de fuel (ShorQftError.budgetContext ctx ((GExpr.var "m").eval env []))
        ShorClauseTransfer.synthesisBudget).re := by
  rw [full_bounds]
  exact ShorQftError.phase_fits_budget de fuel ctx ((GExpr.var "m").eval env [])

#verify_clean fits_budget
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedTailAt
