import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlaceAdmission
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlaceCall

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlace
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedMultiplierCall.called ShorShiftedSwapCall.called

theorem physical_admission (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hob : "b" ∉ off.freeVars []) (hok : "k" ∉ off.freeVars [])
    (how : "w" ∉ off.freeVars []) (hos : "s" ∉ off.freeVars [])
    (hsb : "b" ∉ site.freeVars []) (hsk : "k" ∉ site.freeVars [])
    (hsw : "w" ∉ site.freeVars []) (hss : "s" ∉ site.freeVars [])
    (hrb : "b" ∉ record.freeVars []) (hrk : "k" ∉ record.freeVars [])
    (hrw : "w" ∉ record.freeVars []) (hrs : "s" ∉ record.freeVars [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + (1912 * (GExpr.var "bits").eval env [] + 187) *
      (GExpr.var "bits").eval env [] ≤ R)
    (hrec : R + record.eval env [] + (5736 * (GExpr.var "bits").eval env [] + 561) *
      (GExpr.var "bits").eval env [] ≤ M) (hfit : M < dim) :
    (called dim D R M cmap off site record hsb hsk hsw hss).packet.conditions env := by
  apply call_conditions
  exact body_admission dim D R M cmap off site record env
    hob hok how hos hsb hsk hsw hss hrb hrk hrw hrs hdata hanc hrec hfit

#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlace
