import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPAdmission

set_option autoImplicit false
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem physical_admission (a : ShorActualInPlace.Actuals) (dim D R M : Nat)
    (cmap : ToCirc.CMap) (off site record : GExpr) (env : VarEnv)
    (hob : "b" ∉ off.freeVars [])
    (hok : "k" ∉ off.freeVars [])
    (how : "w" ∉ off.freeVars [])
    (hos : "s" ∉ off.freeVars [])
    (hor : "r" ∉ off.freeVars [])
    (hsb : "b" ∉ site.freeVars [])
    (hsk : "k" ∉ site.freeVars [])
    (hsw : "w" ∉ site.freeVars [])
    (hss : "s" ∉ site.freeVars [])
    (hsr : "r" ∉ site.freeVars [])
    (hrb : "b" ∉ record.freeVars [])
    (hrk : "k" ∉ record.freeVars [])
    (hrw : "w" ∉ record.freeVars [])
    (hrs : "s" ∉ record.freeVars [])
    (hrr : "r" ∉ record.freeVars [])
    (hdata : off.eval env [] + 4 * (GExpr.var "bits").eval env [] + 7 ≤ D)
    (hanc : D + site.eval env [] + (1912 * (GExpr.var "bits").eval env [] + 309) *
      (GExpr.var "bits").eval env [] + 6 ≤ R)
    (hrec : R + record.eval env [] + (5736 * (GExpr.var "bits").eval env [] + 927) *
      (GExpr.var "bits").eval env [] + 18 ≤ M) (hfit : M < dim) :
    (called a dim D R M cmap off site record hsb hsk hsw hss hsr).packet.conditions env := by
  apply call_conditions
  exact body_admission a dim D R M cmap off site record env
    hob hok how hos hor hsb hsk hsw hss hsr hrb hrk hrw hrs hrr hdata hanc hrec hfit

#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
