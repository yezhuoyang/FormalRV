import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompare
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedPreparationWidth
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarryCallWidth
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCopyWidth

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompare
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedMasked.certificate ShorShiftedMajorityClosed.called
  ShorShiftedDescendingClosed.called ShorShiftedCompareCopy.certificate
attribute [local irreducible] records1 records2 records3 records4

noncomputable def recordWidth (dim D R M : Nat) : GExpr :=
  let prep := (ShorShiftedMasked.certificate (.lit 0) dim D R M []
    (.lit 0) (.lit 0) (.lit 0) (by decide) (by decide)).width
  let maj := GExpr.mul (.sub (.var "bits") (.lit 0))
    (ShorShiftedForwardCarry.recordStep .maj dim D R M [] (.lit 0) (.lit 0))
  let inv := GExpr.mul (.var "bits")
    (ShorShiftedCarry.recordStep .majInv dim D R M [] (.lit 0) (.lit 0))
  let copy := (ShorShiftedCompareCopy.certificate dim D R M []
    (.lit 0) (.lit 0) (.lit 0)).width
  .add prep (.add maj (.add (.add copy inv) prep))

theorem width_formula (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (called value dim D R M cmap off site record hv hb hk).width =
      recordWidth dim D R M := by
  unfold called
  rw [CertifiedPacket.call_width]
  change GExpr.add (first value dim D R M cmap off site record hv hb).width
    (.add (second dim D R M cmap off site record hk).width
      (.add (.add (third dim D R M cmap off site record).width
        (fourth dim D R M cmap off site record hk).width)
        (fifth value dim D R M cmap off site record hv hb).width)) = _
  unfold recordWidth
  apply congrArg₂ GExpr.add
  · exact ShorShiftedMasked.width_same (complement value) dim D R M cmap off site record
      (complement_fresh value hv) hb
  · apply congrArg₂ GExpr.add
    · exact ShorShiftedAdder.majority_width dim D R M cmap off (site1 site)
        (records1 cmap record).base (site1_fresh "k" site (by decide) hk)
    · apply congrArg₂ GExpr.add
      · apply congrArg₂ GExpr.add
        · exact ShorShiftedCompareCopy.width_same dim D R M cmap off (site2 site)
            (records2 dim D R M cmap off record).base
        · exact ShorShiftedAdder.descending_width .inverse dim D R M
            (records3 dim D R M cmap off record).cmap off (site3 site)
            (records3 dim D R M cmap off record).base
            (site3_fresh "k" site (by decide) hk)
      · exact ShorShiftedMasked.width_same (complement value) dim D R M
          (records4 dim D R M cmap off record).cmap off (site4 site)
          (records4 dim D R M cmap off record).base (complement_fresh value hv)
          (site4_fresh "b" site (by decide) hb)

#verify_clean width_formula
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompare
