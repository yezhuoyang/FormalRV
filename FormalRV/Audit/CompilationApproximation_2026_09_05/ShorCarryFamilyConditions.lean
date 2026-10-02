import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryFamilyDraft
import FormalRV.QParamSpecPPM.ClosedProductionConditions

/-! Physical admission for reusable controlled carry leaves in arbitrary caller environments. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryFamily

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorControlledCarry (Kind args)
open ShorLocalCallees (context)

def wire (env : VarEnv) (name : String) : Nat := (GExpr.var name).eval env []

theorem conditions (kind : Kind) (dim D R M : Nat) (site record off : GExpr) (env : VarEnv)
    (ha : off.eval env [] + wire env "a" < D)
    (hb : off.eval env [] + wire env "b" < D)
    (hc : off.eval env [] + wire env "cw" < D)
    (ht : off.eval env [] + wire env "__cw" < D)
    (hs : off.eval env [] + wire env "__anc" < D)
    (hab : wire env "a" ≠ wire env "b")
    (hac : wire env "a" ≠ wire env "cw")
    (hbc : wire env "b" ≠ wire env "cw")
    (hta : wire env "__cw" ≠ wire env "a")
    (htb : wire env "__cw" ≠ wire env "b")
    (htc : wire env "__cw" ≠ wire env "cw")
    (hsa : wire env "__anc" ≠ wire env "a")
    (hsb : wire env "__anc" ≠ wire env "b")
    (hsc : wire env "__anc" ≠ wire env "cw")
    (hts : wire env "__cw" ≠ wire env "__anc")
    (hanc : D + site.eval env [] + 103 ≤ R)
    (hrec : R + record.eval env [] + 309 ≤ M) (hfit : M < dim) :
    (draft kind dim D R M site record off).conditions env := by
  cases kind <;> qppm_solve_closed [context, wire, args, GExpr.subst,
    FormalRV.Descent.CtrlGadget.ctlCwParam, FormalRV.Descent.CtrlGadget.ctlAncParam]

#verify_clean conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryFamily
