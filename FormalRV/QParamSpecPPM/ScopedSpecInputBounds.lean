import FormalRV.QParamSpecPPM.ScopedApproximateSpecTransport

/-! Scalar ceilings can discharge specification inputs without reopening their parsed
binders or restating cleanliness and wire obligations. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedApproximateSpecTransport

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

theorem Inputs.mono {de : DefEnv} {fuel : Nat} {ctx : Ctx} {dim D : Nat}
    {source : SpecBlock} {compiler : Option SExpr} {continuity : SExpr} {W : List Nat}
    {ε upperError B upperContinuity : ℝ}
    (inputs : Inputs de fuel ctx dim source compiler continuity D W upperError upperContinuity)
    (hε : ε ≤ upperError) (hB : B ≤ upperContinuity) :
    Inputs de fuel ctx dim source compiler continuity D W ε B := by
  unfold Inputs at inputs ⊢
  refine underBinders_mp1 de fuel source.binders ctx _ _ ?_ inputs
  intro ctx' h
  cases ha : source.assumes <;> cases hp : source.ensures <;> simp only [ha, hp] at h ⊢
  obtain ⟨hw, hL, hclean, he, hbound, hwires⟩ := h
  exact ⟨hw, hL, hclean, hε.trans he, hB.trans hbound, hwires⟩

#verify_clean Inputs.mono

end FormalRV.QParamSpecPPM.ScopedApproximateSpecTransport
