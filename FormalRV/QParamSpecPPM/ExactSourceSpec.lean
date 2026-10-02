import FormalRV.QParamSpecPPM.GuardErasedSpec
import FormalRV.QParamSpecPPM.InputLocality

/-! Exact source specifications need no amplification estimate for inherited error. The
source error must be proved zero; the compiler error, clean input, postcondition locality,
and retained-frame obligations remain explicit. Approximate sources use the existing
general transport instead. The emitted expression is the existing additive transformation.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ExactSourceSpec

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec (inputDensity errorValue assertionHolds)
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.GuardedRegionComposition
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open scoped Matrix.Norms.L2Operator

theorem assertion_of_source_zero (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : Assertion) (compiler : Option SExpr)
    (input original actual : DensityMat dim) (J : DensityMat dim → DensityMat dim)
    (hs : SpecErrorResolved.approxAssertionHolds de fuel c dim source input original)
    (hz : errorValue de fuel c source = 0)
    (hc : ErrorDefinitions.wellFormed de fuel c { source with err := compiler })
    (hlower : ‖actual - J original‖ ≤
      errorValue de fuel c { source with err := compiler } * ‖input‖)
    (hpost : ∀ σ, assertionHolds de fuel c dim source σ →
      assertionHolds de fuel c dim source (J σ)) :
    SpecErrorResolved.approxAssertionHolds de fuel c dim
      (SpecErrorEmission.assertion compiler (.lit 1) source) input actual := by
  have hone : ErrorDefinitions.wellFormed de fuel c { source with err := some (.lit 1) } := by
    apply ErrorDefinitions.wellFormed_of_old
    norm_num [ApproximateSpec.errorWellFormed, ApproximateSpec.errorArraysBound,
      ApproximateSpec.errorArrayNames, ApproximateSpec.errorInputsSupplied,
      ErrorInputs.Supplied, ErrorInputs.check, errorValue, evalF_lit_any]
  have hw := SpecErrorResolved.wellFormed de fuel c source compiler (.lit 1) hs.1 hc hone
  obtain ⟨_, σ, hσ, he⟩ := hs
  have same : original = σ := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa only [hz, zero_mul] using he) (norm_nonneg _)))
  refine ⟨hw, J σ, ?_, ?_⟩
  · exact (ApproximateSpec.assertionHolds_congr_ket de fuel c dim (a := source)
      (b := SpecErrorEmission.assertion compiler (.lit 1) source) rfl _).mp (hpost σ hσ)
  · rw [SpecErrorEmission.error_value de fuel c source compiler (.lit 1) hone.2.1.2,
      hz, mul_zero, add_zero]
    simpa only [same] using hlower

noncomputable def Inputs (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : SpecBlock) (compiler : Option SExpr) (D : Nat) (guards W : List Nat)
    (error : ℝ) : Prop :=
  underBinders de fuel source.binders c fun c' ↦
    match source.assumes, source.ensures with
    | some pre, some post =>
        ErrorDefinitions.wellFormed de fuel c' { post with err := compiler } ∧
        errorValue de fuel c' post = 0 ∧
        CleanOn dim W (inputDensity de fuel c' dim pre) ∧
        error ≤ errorValue de fuel c' { post with err := compiler } ∧
        PostconditionLocality.postWiresBelow de fuel c' D post ∧
        GuardErasedSpec.Avoids de fuel c' guards post
    | _, _ => False

/-- Source-wire checks suffice for input cleanliness; no density-matrix calculation is a
client obligation. Every binder is interpreted by the same specification interpreter. -/
noncomputable def SpatialInputs (de : DefEnv) (fuel : Nat) (c : Ctx)
    (source : SpecBlock) (compiler : Option SExpr) (D : Nat) (guards : List Nat)
    (error : ℝ) : Prop :=
  underBinders de fuel source.binders c fun c' ↦
    match source.assumes, source.ensures with
    | some pre, some post =>
        ErrorDefinitions.wellFormed de fuel c' { post with err := compiler } ∧
        errorValue de fuel c' post = 0 ∧
        error ≤ errorValue de fuel c' { post with err := compiler } ∧
        (∀ w ∈ Assertion.wires de fuel c' pre, w < D) ∧
        PostconditionLocality.postWiresBelow de fuel c' D post ∧
        GuardErasedSpec.Avoids de fuel c' guards post
    | _, _ => False

theorem inputs_of_spatial {de : DefEnv} {fuel : Nat} {c : Ctx} {dim D M lo hi : Nat}
    {source : SpecBlock} {compiler : Option SExpr} {guards : List Nat} {error : ℝ}
    (hD : D ≤ lo) (horder : lo ≤ hi) (hhi : hi ≤ M) (hM : M < dim)
    (inputs : SpatialInputs de fuel c source compiler D guards error) :
    Inputs de fuel c dim source compiler D guards (pool M lo hi) error := by
  unfold SpatialInputs at inputs
  unfold Inputs
  refine underBinders_mp1 de fuel source.binders c _ _ ?_ inputs
  intro c' h
  cases ha : source.assumes <;> cases hp : source.ensures <;> simp only [ha, hp] at h ⊢
  obtain ⟨hw, hz, he, hpre, hpost, hguards⟩ := h
  refine ⟨hw, hz, ?_, he, hpost, hguards⟩
  apply InputLocality.input_clean de fuel c' dim _ _ (RegionComposition.pool_bounds _ _ _ _ hhi hM)
  intro w hw hnamed
  have lower : D ≤ w := by
    rw [RegionComposition.mem_pool] at hw
    rcases hw with rfl | hw
    · exact hD.trans (horder.trans hhi)
    · exact hD.trans hw.1
  exact Nat.not_lt_of_ge lower (hpre w hnamed)

theorem spec_of_lowering {dim D M lo hi : Nat} {guards : List Nat}
    {P S actual : BaseCom dim} {J : DensityMat dim → DensityMat dim} {error K L B : ℝ}
    (region : Capsule dim D M lo hi guards P S J error K L B)
    (lower : ApproxLowersUpToJunkOn (pool M lo hi) actual S J error)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (source : SpecBlock) (compiler : Option SExpr)
    (hs : SpecErrorResolved.approxSpecTriple source de fuel c dim S)
    (inputs : Inputs de fuel c dim source compiler D guards (pool M lo hi) error) :
    SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler (.lit 1) source)
      de fuel c dim actual := by
  unfold SpecErrorResolved.approxSpecTriple at hs ⊢
  unfold Inputs at inputs
  simp only [SpecErrorEmission.block]
  refine underBinders_mp2 de fuel source.binders c _ _ _ ?_ hs inputs
  intro c' hs inputs
  cases ha : source.assumes <;> cases hp : source.ensures <;>
    simp only [ha, hp, Option.map_some] at hs inputs ⊢
  obtain ⟨hw, hz, hclean, he, hwires, hguards⟩ := inputs
  apply assertion_of_source_zero de fuel c' dim _ compiler _ _ _
    (J ∘ forgetRest dim (pool M lo hi)) hs hz hw
  · rw [Function.comp_apply, CleanApproximationWitness.reset_fixes dim (pool M lo hi) _
      (region.source_preserves lo hi region.record_after region.record_before _ hclean)]
    exact (lower _ hclean).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  · exact GuardErasedSpec.assertion_reset region de fuel c' _ hwires hguards

#verify_clean assertion_of_source_zero
#verify_clean inputs_of_spatial
#verify_clean spec_of_lowering

end FormalRV.QParamSpecPPM.ExactSourceSpec
