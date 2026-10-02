import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedAdder
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarryUnitBounds
import FormalRV.QParamSpecPPM.CertifiedCompositionBounds

/-! Complete quantitative bounds of the printed adder, by composing its two cited chains. -/
set_option autoImplicit false
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedAdder
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore
attribute [local irreducible] ShorPrintedShiftedMajorityClosed.called
  ShorPrintedShiftedDescendingClosed.called

theorem unit_bounds (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called dim D R M cmap off site record hs).packet.bounds env = Bounds.exact := by
  simp only [called, CertifiedPacket.callWithEntryBodies_bounds, body,
    CertifiedPacket.seq_bounds, first, second, CertifiedPacket.withExits_bounds,
    ShorPrintedShiftedMajorityClosed.unit_bounds, ShorPrintedShiftedDescendingClosed.unit_bounds,
    Bounds.exact_seq]

#verify_clean unit_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedAdder
