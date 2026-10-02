import FormalRV.QParamSpecPPM.SpecInputCongruence
import FormalRV.QParamSpecPPM.ApproximateOutcomes

/-! The outcome column admits the same proved input-density equivalence as the quantum
column. Binders, requirement guards, readout predicates and probability tolerance are fixed. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SpecOutcomeInputCongruence

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open ApproximateOutcomes

theorem approximate (source target : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) (error : Option SExpr)
    (hb : target.binders = source.binders) (hr : target.requires = source.requires)
    (ho : target.outcomes = source.outcomes)
    (hi : underBinders de fuel source.binders c fun c' ↦
      match source.assumes,target.assumes with
      | some a,some b => ApproximateSpec.inputDensity de fuel c' dim a =
          ApproximateSpec.inputDensity de fuel c' dim b
      | _,_ => False)
    (hs : approxSpecOutcomesOf source error de fuel c dim C) :
    approxSpecOutcomesOf target error de fuel c dim C := by
  unfold approxSpecOutcomesOf at hs ⊢
  rw [hb,hr,ho]
  refine underBinders_mp2 de fuel source.binders c _ _ _ ?_ hs hi
  intro c' hs hi hg
  obtain ⟨hw,hs⟩ := hs hg
  refine ⟨hw,?_⟩
  cases ha : source.assumes <;> cases ht : target.assumes <;>
    simp only [ha,ht] at hs hi ⊢
  rw [← hi]
  exact hs

#verify_clean approximate

end FormalRV.QParamSpecPPM.SpecOutcomeInputCongruence
