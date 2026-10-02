import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlaceWidth
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPControlCopyWidth

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorMCPEncodeCall.called ShorActualInPlace.called
attribute [local irreducible] ShorMCPBeforeCopy.certificate ShorMCPAfterCopy.certificate
attribute [local irreducible] ShorMCPControlCopy.certificate records1 records2 records3 records4

noncomputable def recordWidth (dim D R M : Nat) : GExpr :=
  let enc := GExpr.mul (.sub (.var "bits") (.lit 0)) ShorMCPEncodeLoop.recordStep
  let copy := (ShorMCPControlCopy.scope (.lit 0)).records
  .add enc (.add (.add copy (ShorActualInPlace.recordWidth dim D R M)) (.add copy enc))

theorem width_formula (a : ShorActualInPlace.Actuals) (dim D R M : Nat)
    (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
    (hr : "r" ∉ site.freeVars []) :
    (called a dim D R M cmap off site record hb hk hw hs hr).width = recordWidth dim D R M := by
  unfold called
  rw [CertifiedPacket.call_width]
  change GExpr.add (first dim D R M cmap off site record hr).width
    (.add (.add (beforeCopy dim D R M cmap off site record).width
      (inPlace a dim D R M cmap off site record hb hk hw hs).width)
      (.add (afterCopy dim D R M cmap off site record).width
        (last dim D R M cmap off site record hr).width)) = _
  simp only [first, beforeCopy, inPlace, afterCopy, last, CertifiedPacket.withExits,
    CertifiedFuel.increase, CertifiedPacket.embedCall, CertifiedPacket.embed,
    CertifiedPacket.retarget]
  rw [ShorMCPEncodeCall.width_formula, ShorMCPBeforeCopy.width_formula,
    ShorActualInPlace.width_formula, ShorMCPAfterCopy.width_formula,
    ShorMCPEncodeCall.width_formula]
  rfl

theorem width_fresh (v : String) (dim D R M : Nat) (hv : v ≠ "bits") :
    v ∉ (recordWidth dim D R M).freeVars [] := by
  have hi := ShorActualInPlace.width_fresh v dim D R M hv
  have he : ShorMCPEncodeLoop.recordStep.freeVars [] = [] := by qppm_kernel_rfl
  simp [recordWidth, FormalRV.Symbolic.NExpr.freeVars, hv, hi, he, ShorMCPControlCopy.width_fresh]

theorem bounded_width (v : String) (bound : GExpr) (dim D R M : Nat) (hv : v ≠ "bits") :
    (FormalRV.QParam.ExprBounds.upperBound v bound (recordWidth dim D R M)).isSome = true := by
  rw [FormalRV.QParam.ExprBounds.upperBound_of_not_free v bound
    (recordWidth dim D R M) (width_fresh v dim D R M hv)]
  rfl

#verify_clean width_formula
#verify_clean width_fresh
#verify_clean bounded_width
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
