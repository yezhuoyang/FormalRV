import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlaceCall

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlace
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorShiftedInPlace (site1 site2 records1 records2)
attribute [local irreducible] ShorActualMultiplier.called ShorShiftedSwapCall.called

noncomputable def recordWidth (dim D R M : Nat) : GExpr :=
  let mult := GExpr.mul (.sub (.var "bits") (.lit 0))
    (ShorShiftedMultiplierLayout.recordStep dim D R M)
  .add mult (.add (.mul (.sub (.var "bits") (.lit 0)) ShorShiftedSwapLoop.recordStep) mult)

theorem width_formula (a : Actuals) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) :
    (called a dim D R M cmap off site record hb hk hw hs).width = recordWidth dim D R M := by
  unfold called
  rw [CertifiedPacket.call_width]
  change GExpr.add (first a dim D R M cmap off site record hb hk hw).width
    (.add (ShorShiftedInPlace.second dim D R M cmap off site record hs).width
      (third a dim D R M cmap off site record hb hk hw).width) = _
  simp only [first, third, ShorShiftedInPlace.second,
    CertifiedPacket.withExits, CertifiedFuel.increase]
  rw [ShorActualMultiplier.width_formula, ShorShiftedSwapCall.width_formula,
    ShorActualMultiplier.width_formula]
  rfl

theorem width_fresh (v : String) (dim D R M : Nat) (hv : v ≠ "bits") :
    v ∉ (recordWidth dim D R M).freeVars [] := by
  have hm := ShorShiftedMultiplierCall.record_step_fresh v dim D R M hv
  have hs : ShorShiftedSwapLoop.recordStep.freeVars [] = [] := by qppm_kernel_rfl
  simp [recordWidth, FormalRV.Symbolic.NExpr.freeVars, hv, hm, hs]

theorem bounded_width (v : String) (bound : GExpr) (dim D R M : Nat) (hv : v ≠ "bits") :
    (FormalRV.QParam.ExprBounds.upperBound v bound (recordWidth dim D R M)).isSome = true := by
  rw [FormalRV.QParam.ExprBounds.upperBound_of_not_free v bound
    (recordWidth dim D R M) (width_fresh v dim D R M hv)]
  rfl

#verify_clean width_formula
#verify_clean width_fresh
#verify_clean bounded_width
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlace
