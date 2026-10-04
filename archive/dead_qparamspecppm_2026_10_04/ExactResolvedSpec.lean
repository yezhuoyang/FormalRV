import FormalRV.QParamSpecPPM.SpecErrorResolved

/-! Recover the original QParam quantum column when its error annotation is absent.
This bridge does not apply to a nonzero approximation annotation. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ExactResolvedSpec

open FormalRV.Framework FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning

theorem to_old (b : SpecBlock) (de : DefEnv) (F : Nat) (sc : Ctx) (dim : Nat) (C : BaseCom dim)
    (hno : ∀ post, b.ensures = some post → post.err = none)
    (hs : SpecErrorResolved.approxSpecTriple b de F sc dim C) :
    ApproximateSpec.approxSpecTriple b de F sc dim C := by
  unfold SpecErrorResolved.approxSpecTriple at hs
  unfold ApproximateSpec.approxSpecTriple
  refine underBinders_mp1 de F b.binders sc _ _ ?_ hs
  intro c' hs
  cases ha : b.assumes <;> cases hp : b.ensures <;> simp only [ha,hp] at hs ⊢
  rename_i pre post
  refine ⟨?_,hs.2⟩
  simp [ApproximateSpec.errorWellFormed,ApproximateSpec.errorArraysBound,
    ApproximateSpec.errorInputsSupplied,ApproximateSpec.errorValue,hno post hp]

theorem iff_original (b : SpecBlock) (de : DefEnv) (F : Nat) (sc : Ctx)
    (dim : Nat) (C : BaseCom dim) (hno : ∀ post, b.ensures = some post → post.err = none) :
    SpecErrorResolved.approxSpecTriple b de F sc dim C ↔ specTriple b de F sc dim C := by
  constructor
  · intro hs
    exact (ApproximateSpec.approxSpecTriple_no_error_iff b de F sc dim C hno).mp
      (to_old b de F sc dim C hno hs)
  · intro hs
    exact SpecErrorResolved.spec_of_old
      ((ApproximateSpec.approxSpecTriple_no_error_iff b de F sc dim C hno).mpr hs)

#verify_clean to_old
#verify_clean iff_original

end FormalRV.QParamSpecPPM.ExactResolvedSpec
