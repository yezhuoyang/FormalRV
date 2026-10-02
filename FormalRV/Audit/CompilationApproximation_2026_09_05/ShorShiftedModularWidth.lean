import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCondAddWidth
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCompareWidth
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSubtractWidth
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompareWidth

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

attribute [local irreducible] ShorShiftedCondAdd.called ShorShiftedCompare.called
  ShorShiftedSubtract.called ShorShiftedCtrlCompare.called ShorShiftedFinalCopy.certificate
attribute [local irreducible] records1 records2 records3 records4

noncomputable def recordWidth (dim D R M : Nat) : GExpr :=
  .add (.lit 0) (.add
    (.add (ShorShiftedCondAdd.recordWidth dim D R M)
      (.add (ShorShiftedCompare.recordWidth dim D R M)
        (.add (ShorShiftedFlagCondAdd.recordWidth dim D R M)
          (ShorShiftedCtrlCompare.recordWidth dim D R M))))
    (ShorShiftedFinalCopy.certificate dim D R M [] (.lit 0) (.lit 0) (.lit 0)).width)

theorem width_formula (value modulus : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) :
    (called value modulus dim D R M cmap off site record hv hn hb hk).width =
      recordWidth dim D R M := by
  unfold called
  rw [CertifiedPacket.call_width]
  change GExpr.add (.lit 0) (.add
    (.add (first value dim D R M cmap off site record hv hb hk).width
      (.add (second modulus dim D R M cmap off site record hn hb hk).width
        (.add (third modulus dim D R M cmap off site record hn hb hk).width
          (fourth value dim D R M cmap off site record hv hb hk).width)))
    (fifth dim D R M cmap off site record).width) = _
  unfold recordWidth
  apply congrArg (GExpr.add (.lit 0))
  apply congrArg₂ GExpr.add
  · apply congrArg₂ GExpr.add
    · exact ShorShiftedCondAdd.width_formula value dim D R M cmap off site record hv hb hk
    · apply congrArg₂ GExpr.add
      · exact ShorShiftedCompare.width_formula modulus dim D R M
          (records1 dim D R M cmap off record).cmap off (site1 site)
          (records1 dim D R M cmap off record).base hn
          (site1_fresh "b" site (by decide) hb) (site1_fresh "k" site (by decide) hk)
      · apply congrArg₂ GExpr.add
        · exact ShorShiftedSubtract.width_formula modulus dim D R M
            (records2 dim D R M cmap off record).cmap off (site2 site)
            (records2 dim D R M cmap off record).base hn
            (site2_fresh "b" site (by decide) hb) (site2_fresh "k" site (by decide) hk)
        · exact ShorShiftedCtrlCompare.width_formula value dim D R M
            (records3 dim D R M cmap off record).cmap off (site3 site)
            (records3 dim D R M cmap off record).base hv
            (site3_fresh "b" site (by decide) hb) (site3_fresh "k" site (by decide) hk)
  · exact ShorShiftedFinalCopy.width_same dim D R M
      (records4 dim D R M cmap off record).cmap off (site4 site)
      (records4 dim D R M cmap off record).base

#verify_clean width_formula

noncomputable def counted (dim D R M : Nat) :=
  called (.lit 0) (.lit 0) dim D R M [] (.lit 0) (.lit 0) (.lit 0)
    (by decide) (by decide) (by decide) (by decide)

theorem width_same (value modulus : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) :
    (called value modulus dim D R M cmap off site record hv hn hb hk).width =
      (counted dim D R M).width := by
  rw [width_formula]
  unfold counted
  rw [width_formula]

#verify_clean width_same

theorem bounded_width (dim D R M : Nat) :
    (FormalRV.QParam.ExprBounds.upperBound "w" (.var "bits")
      (counted dim D R M).width).isSome = true := by
  qppm_kernel_rfl

#verify_clean bounded_width
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
