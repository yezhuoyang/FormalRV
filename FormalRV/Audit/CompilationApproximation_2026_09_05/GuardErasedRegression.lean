import FormalRV.QParamSpecPPM.GuardErasedSpec

/-! The frame extension permits coherent, correlated guard inputs only when those guards
are erased from the postcondition's wires. Retaining the same guard fails that admission. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GuardErasedRegression

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RetainedConditionalFrame

theorem arbitrary_guard_input (dim r : Nat) (data : List Nat)
    (hr : r < dim) (hd : r ∉ data) (ρ : DensityMat dim) :
    forgetRest dim (restWires dim data) (dephaseOn dim r ρ) =
      forgetRest dim (restWires dim data) ρ := by
  apply GuardErasedFrame.eliminate dim data [] (dephaseOn dim r) [r] ?_ ?_ ρ
    (by intro w hw; cases hw)
  · intro w hw
    have he : w = r := by simpa using hw
    subst w
    refine ⟨hr, by simp, hd, ?_⟩
    intro b
    apply dephaseOn_resourceLocal_of_comm
    · exact (ClassicalRead.projectors_commute dim r r b true hr).symm
    · exact (ClassicalRead.projectors_commute dim r r b false hr).symm
  · intro σ _ hc
    have h : dephaseOn dim r σ = σ := hc r (by simp)
    rw [h]

theorem retained_guard_rejected (r : Nat) : ¬ (∀ w ∈ [r], w ∉ [r]) := by simp

#verify_clean arbitrary_guard_input
#verify_clean retained_guard_rejected

end FormalRV.Audit.CompilationApproximation_2026_09_05.GuardErasedRegression
