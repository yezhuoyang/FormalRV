import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagCondAdd
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedPreparationWidth
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdderWidth

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagCondAdd
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedFlagMasked.certificate ShorShiftedAdder.called

noncomputable def recordWidth (dim D R M : Nat) : GExpr :=
  let width := (ShorShiftedFlagMasked.certificate (.lit 0) dim D R M []
    (.lit 0) (.lit 0) (.lit 0) (by decide) (by decide)).width
  .add width (.add (ShorShiftedAdder.recordWidth dim D R M) width)

theorem width_formula (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (called value dim D R M cmap off site record hv hb hk).width =
      recordWidth dim D R M := by
  unfold called
  rw [CertifiedPacket.call_width]
  change GExpr.add (first value dim D R M cmap off site record hv hb).width
    (.add (second dim D R M cmap off site record hk).width
      (third value dim D R M cmap off site record hv hb).width) = _
  unfold recordWidth
  apply congrArg₂ GExpr.add
  · exact ShorShiftedFlagMasked.width_same value dim D R M cmap off site record hv hb
  · apply congrArg₂ GExpr.add
    · exact ShorShiftedAdder.width_formula dim D R M cmap off
        (ShorShiftedFlagMasked.exitScope site).next
        (ShorShiftedFlagMasked.exitRecords cmap record).base
        (ShorShiftedFlagMasked.scope_free "k" site (by decide) hk)
    · exact ShorShiftedFlagMasked.width_same value dim D R M cmap off
        (ShorShiftedAdder.finalScope (ShorShiftedFlagMasked.exitScope site).next).next
        (ShorShiftedAdder.finalRecords dim D R M cmap off
          (ShorShiftedFlagMasked.exitRecords cmap record).base).base hv
        (ShorShiftedAdder.final_scope_free "b" (ShorShiftedFlagMasked.exitScope site).next
          (by decide) (ShorShiftedFlagMasked.scope_free "b" site (by decide) hb))

#verify_clean width_formula
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagCondAdd
