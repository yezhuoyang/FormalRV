import FormalRV.QParamSpecPPM.ResolvedFullSpec

/-! Complete the assertion and outcome columns for a quantum-only specification without
changing its approximation allowance. The comparison state and its original error bound
are reused; no exactness assumption is introduced. Resource admission remains separate. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SpecificationCompletion

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

theorem full_of_no_creg {b : SpecBlock} {de : DefEnv} {fuel dim : Nat}
    {c : Ctx} {actual : BaseCom dim}
    (empty : ∀ post, b.ensures = some post → post.creg = [])
    (quantum : SpecErrorResolved.approxSpecTriple b de fuel c dim actual) :
    ResolvedFullSpec.approxSpecTriple b de fuel c dim actual := by
  unfold SpecErrorResolved.approxSpecTriple at quantum
  unfold ResolvedFullSpec.approxSpecTriple
  apply underBinders_mp1 de fuel b.binders c _ _ _ quantum
  intro c' h
  cases ha : b.assumes <;> cases hp : b.ensures <;> simp only [ha, hp] at h ⊢
  obtain ⟨hw, σ, hq, he⟩ := h
  refine ⟨hw, σ, hq, ?_, he⟩
  simp [ResolvedFullSpec.CregSupport, cregHolds, empty _ hp]

theorem outcomes_of_none {b : SpecBlock} {de : DefEnv} {fuel dim : Nat}
    {c : Ctx} {actual : BaseCom dim} (empty : b.outcomes = .none)
    (quantum : SpecErrorResolved.approxSpecTriple b de fuel c dim actual) :
    specOutcomesOf b de fuel c dim actual := by
  unfold SpecErrorResolved.approxSpecTriple at quantum
  unfold specOutcomesOf
  apply underBinders_mp1 de fuel b.binders c _ _ _ quantum
  intro c' _ _
  cases b.assumes <;> simp [specOutcomes, outcomesHolds, empty]

theorem complete {b : SpecBlock} {de : DefEnv} {fuel dim : Nat}
    {c : Ctx} {actual : BaseCom dim}
    (classical : ∀ post, b.ensures = some post → post.creg = [])
    (outcomes : b.outcomes = .none)
    (quantum : SpecErrorResolved.approxSpecTriple b de fuel c dim actual) :
    ResolvedFullSpec.approxSpecTriple b de fuel c dim actual ∧
      specOutcomesOf b de fuel c dim actual :=
  ⟨full_of_no_creg classical quantum, outcomes_of_none outcomes quantum⟩

#verify_clean full_of_no_creg
#verify_clean outcomes_of_none
#verify_clean complete

end FormalRV.QParamSpecPPM.SpecificationCompletion
