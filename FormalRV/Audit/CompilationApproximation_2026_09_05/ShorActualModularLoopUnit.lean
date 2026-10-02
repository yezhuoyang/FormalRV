import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualModularLoop
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoopUnit

/-! The actual emitted second statement retains the complete unit bound of its checked
loop certificate. This is raw-library quantitative composition, not saved-file closure. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualModularLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore
attribute [local irreducible] ShorCellLoop.certificateAt

theorem full_bounds (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
    (hr : "r" ∉ site.freeVars []) (hj : "j" ∉ site.freeVars []) (env : VarEnv) :
    (certificate dim D R M cmap off site record hb hk hw hs hr hj).packet.bounds env =
      Bounds.exact := by
  rw [certificate, CertifiedPacket.retarget_bounds]
  exact ShorCellLoop.unit_bounds dim D R M cmap off site record hb hk hw hs hr hj env

#verify_clean full_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualModularLoop
