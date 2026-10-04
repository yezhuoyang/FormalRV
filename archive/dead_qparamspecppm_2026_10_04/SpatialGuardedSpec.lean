import FormalRV.QParamSpecPPM.GuardErasedSpec
import FormalRV.QParamSpecPPM.InputLocality
import FormalRV.QParamSpecPPM.ExactSourceSpec

/-! Approximate source-spec transport with syntactic wire admission. The parsed precondition
supplies clean VM inputs; clients check wire bounds and explicit error/continuity expressions.
No source error is required to vanish and no target semantic premise is introduced. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardErasedSpec

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open ApproximateSpec (errorValue)
open RegionComposition (pool)

/-- The spatial part is independent of the approximation annotation. -/
noncomputable def WireInputs (de : DefEnv) (fuel : Nat) (c : Ctx)
    (source : SpecBlock) (D : Nat) (guards : List Nat) : Prop :=
  underBinders de fuel source.binders c fun c' ↦
    match source.assumes, source.ensures with
    | some pre, some post =>
        (∀ w ∈ Assertion.wires de fuel c' pre, w < D) ∧
        PostconditionLocality.postWiresBelow de fuel c' D post ∧ Avoids de fuel c' guards post
    | _, _ => False

/-- These scalar obligations remain visible when wire admission is reused. -/
noncomputable def BudgetInputs (de : DefEnv) (fuel : Nat) (c : Ctx)
    (source : SpecBlock) (compiler : Option SExpr) (continuity : SExpr)
    (error effectiveContinuity : ℝ) : Prop :=
  underBinders de fuel source.binders c fun c' ↦
    match source.assumes, source.ensures with
    | some _, some post =>
        ErrorDefinitions.wellFormed de fuel c' { post with err := compiler } ∧
        ErrorDefinitions.wellFormed de fuel c' { post with err := some continuity } ∧
        error ≤ errorValue de fuel c' { post with err := compiler } ∧
        effectiveContinuity ≤ (SExpr.evalF de fuel c' continuity).re
    | _, _ => False

noncomputable def SpatialInputs (de : DefEnv) (fuel : Nat) (c : Ctx)
    (source : SpecBlock) (compiler : Option SExpr) (continuity : SExpr)
    (D : Nat) (guards : List Nat) (error effectiveContinuity : ℝ) : Prop :=
  underBinders de fuel source.binders c fun c' ↦
    match source.assumes, source.ensures with
    | some pre, some post =>
        ErrorDefinitions.wellFormed de fuel c' { post with err := compiler } ∧
        ErrorDefinitions.wellFormed de fuel c' { post with err := some continuity } ∧
        error ≤ errorValue de fuel c' { post with err := compiler } ∧
        effectiveContinuity ≤ (SExpr.evalF de fuel c' continuity).re ∧
        (∀ w ∈ Assertion.wires de fuel c' pre, w < D) ∧
        PostconditionLocality.postWiresBelow de fuel c' D post ∧ Avoids de fuel c' guards post
    | _, _ => False

theorem wires_of_exact {de : DefEnv} {fuel D : Nat} {c : Ctx} {source : SpecBlock}
    {compiler : Option SExpr} {guards : List Nat} {error : ℝ}
    (inputs : ExactSourceSpec.SpatialInputs de fuel c source compiler D guards error) :
    WireInputs de fuel c source D guards := by
  unfold ExactSourceSpec.SpatialInputs at inputs
  unfold WireInputs
  refine underBinders_mp1 de fuel source.binders c _ _ ?_ inputs
  intro c' h
  cases ha : source.assumes <;> cases hp : source.ensures <;> simp only [ha,hp] at h ⊢
  exact h.2.2.2

theorem wires_emission {de : DefEnv} {fuel D : Nat} {c : Ctx} {source : SpecBlock}
    {guards : List Nat} (inputs : WireInputs de fuel c source D guards)
    (compiler : Option SExpr) (continuity : SExpr) :
    WireInputs de fuel c (SpecErrorEmission.block compiler continuity source) D guards := by
  unfold WireInputs at inputs ⊢
  simp only [SpecErrorEmission.block]
  refine underBinders_mp1 de fuel source.binders c _ _ ?_ inputs
  intro c' h
  cases ha : source.assumes <;> cases hp : source.ensures <;>
    simp only [ha,hp,Option.map_some] at h ⊢
  exact h

theorem spatial_of_parts {de : DefEnv} {fuel D : Nat} {c : Ctx} {source : SpecBlock}
    {compiler : Option SExpr} {continuity : SExpr} {guards : List Nat}
    {error effectiveContinuity : ℝ}
    (wires : WireInputs de fuel c source D guards)
    (budget : BudgetInputs de fuel c source compiler continuity error effectiveContinuity) :
    SpatialInputs de fuel c source compiler continuity D guards error effectiveContinuity := by
  unfold WireInputs at wires
  unfold BudgetInputs at budget
  unfold SpatialInputs
  refine underBinders_mp2 de fuel source.binders c _ _ _ ?_ wires budget
  intro c' hw hb
  cases ha : source.assumes <;> cases hp : source.ensures <;> simp only [ha,hp] at hw hb ⊢
  exact ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,hw⟩

theorem inputs_of_spatial {de : DefEnv} {fuel : Nat} {c : Ctx} {dim D M lo hi : Nat}
    {source : SpecBlock} {compiler : Option SExpr} {continuity : SExpr}
    {guards : List Nat} {error effectiveContinuity : ℝ}
    (hD : D ≤ lo) (horder : lo ≤ hi) (hhi : hi ≤ M) (hM : M < dim)
    (inputs : SpatialInputs de fuel c source compiler continuity D guards error
      effectiveContinuity) :
    Inputs de fuel c dim source compiler continuity D guards (pool M lo hi) error
      effectiveContinuity := by
  unfold SpatialInputs at inputs
  unfold Inputs
  refine underBinders_mp1 de fuel source.binders c _ _ ?_ inputs
  intro c' h
  cases ha : source.assumes <;> cases hp : source.ensures <;> simp only [ha,hp] at h ⊢
  obtain ⟨hw,hL,he,hB,hpre,hpost,hguards⟩ := h
  refine ⟨hw,hL,?_,he,hB,hpost,hguards⟩
  apply InputLocality.input_clean de fuel c' dim _ _ (RegionComposition.pool_bounds _ _ _ _ hhi hM)
  intro w hw hnamed
  have lower : D ≤ w := by
    rw [RegionComposition.mem_pool] at hw
    rcases hw with rfl | hw
    · exact hD.trans (horder.trans hhi)
    · exact hD.trans hw.1
  exact Nat.not_lt_of_ge lower (hpre w hnamed)

theorem spatial_spec_of_lowering {dim D M lo hi : Nat} {guards : List Nat}
    {P S actual : BaseCom dim} {J : DensityMat dim → DensityMat dim} {error K L B : ℝ}
    (region : GuardedRegionComposition.Capsule dim D M lo hi guards P S J error K L B)
    (lower : Junk.ApproxLowersUpToJunkOn (pool M lo hi) actual S J error)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : SpecErrorResolved.approxSpecTriple source de fuel c dim S)
    (inputs : SpatialInputs de fuel c source compiler continuity D guards error
      (B * ExactChannelBounds.factor (resetChain dim (pool M lo hi)))) :
    SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
      de fuel c dim actual := by
  exact SpecErrorResolved.spec_of_source de fuel c dim source compiler continuity S actual
    (fun _ ↦ J ∘ forgetRest dim (pool M lo hi)) hs
    (conditions_of_lowering (inputs_of_spatial region.record_after region.ordered
      region.record_before region.syndrome_lt inputs) region lower)

#verify_clean wires_of_exact
#verify_clean wires_emission
#verify_clean spatial_of_parts
#verify_clean inputs_of_spatial
#verify_clean spatial_spec_of_lowering

end FormalRV.QParamSpecPPM.GuardErasedSpec
