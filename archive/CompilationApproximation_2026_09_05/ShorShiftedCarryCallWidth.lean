import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdder
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarryWidth
import FormalRV.QParamSpecPPM.CertifiedCallWidth

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdder
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedMajorityClosed.called
  ShorShiftedDescendingClosed.called

theorem majority_width (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (ShorShiftedMajorityClosed.called dim D R M cmap off site record hs).width =
      .mul (.sub (.var "bits") (.lit 0))
        (ShorShiftedForwardCarry.recordStep .maj dim D R M [] (.lit 0) (.lit 0)) := by
  unfold ShorShiftedMajorityClosed.called
  rw [CertifiedPacket.call_width]
  exact ShorShiftedForwardCarry.loop_width .maj dim D R M cmap off site record hs

theorem descending_width (kind : ShorCarryChain.Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (ShorShiftedDescendingClosed.called kind dim D R M cmap off site record hs).width =
      .mul (.var "bits")
        (ShorShiftedCarry.recordStep (ShorShiftedDescendingClosed.leafKind kind)
          dim D R M [] (.lit 0) (.lit 0)) := by
  unfold ShorShiftedDescendingClosed.called
  rw [CertifiedPacket.call_width]
  exact ShorShiftedCarry.loop_width (ShorShiftedDescendingClosed.leafKind kind)
    dim D R M cmap off site record hs


#verify_clean majority_width
#verify_clean descending_width
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdder
