import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarryCallWidth

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdder
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedMajorityClosed.called
  ShorShiftedDescendingClosed.called

noncomputable def recordWidth (dim D R M : Nat) : GExpr :=
  .add (.mul (.sub (.var "bits") (.lit 0))
    (ShorShiftedForwardCarry.recordStep .maj dim D R M [] (.lit 0) (.lit 0)))
    (.mul (.var "bits")
      (ShorShiftedCarry.recordStep .uma dim D R M [] (.lit 0) (.lit 0)))

theorem width_formula (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (called dim D R M cmap off site record hs).width = recordWidth dim D R M := by
  unfold called
  rw [CertifiedPacket.call_width]
  change GExpr.add
    (ShorShiftedMajorityClosed.called dim D R M cmap off site record hs).width
    (ShorShiftedDescendingClosed.called .unmajority dim D R M cmap off
      (ShorShiftedForwardCarry.exitScope site).next
      (ShorShiftedForwardCarry.exitRecords .maj dim D R M cmap off record).base
      (next_fresh site hs)).width = _
  rw [majority_width, descending_width]
  rfl

#verify_clean width_formula
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdder
