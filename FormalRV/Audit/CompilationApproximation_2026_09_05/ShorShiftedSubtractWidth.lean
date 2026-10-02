import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSubtract
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagCondAddWidth

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSubtract
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedFlagCondAdd.called

theorem width_formula (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (called value dim D R M cmap off site record hv hb hk).width =
      ShorShiftedFlagCondAdd.recordWidth dim D R M := by
  unfold called
  rw [CertifiedPacket.call_width]
  exact ShorShiftedFlagCondAdd.width_formula (complement value) dim D R M cmap
    off site record (complement_fresh value hv) hb hk

#verify_clean width_formula
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSubtract
