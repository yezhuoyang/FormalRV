import FormalRV.QParamSpecPPM.GuardErasedFrame
import FormalRV.QParamSpecPPM.CleanApproximationWitness
import FormalRV.QParamSpecPPM.GuardedSpecTransport

/-! General-ket source specifications across retained-control compilation. Guard records must
be absent from the postcondition. The existing comparison reset supplies clean witnesses and
its explicit norm bound multiplies inherited source error. No program operation is added. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardErasedSpec

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.GuardedRegionComposition
open FormalRV.QParamSpecPPM.RegionComposition (pool pool_bounds mem_pool)
open FormalRV.QParamSpecPPM.ApproximateSpec (inputDensity errorValue assertionHolds)
open FormalRV.QParamSpecPPM.CleanApproximationWitness
open scoped Matrix.Norms.L2Operator

noncomputable def Avoids (de : DefEnv) (fuel : Nat) (c : Ctx)
    (guards : List Nat) (post : Assertion) : Prop :=
  match Assertion.asWriter post with
  | some writer => ∀ r ∈ guards, r ∉ Writer.wires de fuel c writer
  | none => ∀ r ∈ guards, r ∉ Ket.wires de fuel c post.ket

variable {dim D M lo hi : Nat} {guards : List Nat} {Cp Cs : BaseCom dim}
  {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}

theorem postDisjoint_pool (region : Capsule dim D M lo hi guards Cp Cs J ε K L B)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (post : Assertion)
    (hw : PostconditionLocality.postWiresBelow de fuel c D post) :
    postDisjoint de fuel c (pool M lo hi) post := by
  have hD : D ≤ M := region.record_after.trans (region.ordered.trans region.record_before)
  have hp : ∀ w ∈ pool M lo hi, D ≤ w := by
    intro w hw
    rw [mem_pool] at hw
    rcases hw with rfl | hw
    · exact hD
    · exact region.record_after.trans hw.1
  cases he : Assertion.asWriter post <;>
    simp only [postDisjoint, PostconditionLocality.postWiresBelow, he] at hw ⊢ <;>
    exact List.disjoint_left.mpr (fun w hwP hwD ↦ Nat.not_lt_of_ge (hp w hwP) (hw w hwD))

theorem assertion_reset (region : Capsule dim D M lo hi guards Cp Cs J ε K L B)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (post : Assertion)
    (hw : PostconditionLocality.postWiresBelow de fuel c D post)
    (hg : Avoids de fuel c guards post) (σ : DensityMat dim)
    (hs : assertionHolds de fuel c dim post σ) :
    assertionHolds de fuel c dim post ((J ∘ forgetRest dim (pool M lo hi)) σ) := by
  have hW := pool_bounds dim M lo hi region.record_before region.syndrome_lt
  have hr := assertionHolds_reset de fuel c dim (pool M lo hi) hW post
    (postDisjoint_pool region de fuel c post hw) σ hs
  change assertionHolds de fuel c dim post (J (forgetRest dim (pool M lo hi) σ))
  cases he : Assertion.asWriter post with
  | some writer =>
    apply GuardedSpecTransport.assertion_preserved region de fuel c post ?_ _ hr
    exact ⟨writer, he, by simpa only [PostconditionLocality.postWiresBelow, he] using hw,
      by simpa only [Avoids, he] using hg⟩
  | none =>
    apply ApproximateSpec.assertionHolds_of_invisible_junk de fuel c dim post J _ hr
    simp only [ApproximateSpec.junkInvisible, he]
    exact GuardErasedFrame.frame region
      (by simpa only [PostconditionLocality.postWiresBelow, he] using hw)
      (by simpa only [Avoids, he] using hg) _ (reset_clean dim (pool M lo hi) hW σ)

theorem reset_lipschitz (region : Capsule dim D M lo hi guards Cp Cs J ε K L B)
    (σ τ : DensityMat dim) :
    ‖(J ∘ forgetRest dim (pool M lo hi)) σ - (J ∘ forgetRest dim (pool M lo hi)) τ‖ ≤
      (B * ExactChannelBounds.factor (resetChain dim (pool M lo hi))) * ‖σ - τ‖ := by
  exact (region.junk_lipschitz _ _).trans (by
    simpa only [Function.comp_apply, mul_assoc] using mul_le_mul_of_nonneg_left
      (CleanApproximationWitness.reset_lipschitz dim (pool M lo hi) σ τ) region.junk_amp_nonneg)

noncomputable def Inputs (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : SpecBlock) (compiler : Option SExpr) (continuity : SExpr)
    (D : Nat) (guards W : List Nat) (ε effectiveContinuity : ℝ) : Prop :=
  underBinders de fuel source.binders c fun c' ↦
    match source.assumes, source.ensures with
    | some pre, some post =>
        ErrorDefinitions.wellFormed de fuel c' { post with err := compiler } ∧
        ErrorDefinitions.wellFormed de fuel c' { post with err := some continuity } ∧
        CleanOn dim W (inputDensity de fuel c' dim pre) ∧
        ε ≤ errorValue de fuel c' { post with err := compiler } ∧
        effectiveContinuity ≤ (SExpr.evalF de fuel c' continuity).re ∧
        PostconditionLocality.postWiresBelow de fuel c' D post ∧ Avoids de fuel c' guards post
    | _, _ => False

theorem conditions_of_lowering {de : DefEnv} {fuel : Nat} {c : Ctx}
    {source : SpecBlock} {compiler : Option SExpr} {continuity : SExpr} {actual : BaseCom dim}
    (inputs : Inputs de fuel c dim source compiler continuity D guards (pool M lo hi) ε
      (B * ExactChannelBounds.factor (resetChain dim (pool M lo hi))))
    (region : Capsule dim D M lo hi guards Cp Cs J ε K L B)
    (lower : ApproxLowersUpToJunkOn (pool M lo hi) actual Cs J ε) :
    SpecErrorResolved.conditions de fuel c dim source compiler continuity Cs actual
      (fun _ ↦ J ∘ forgetRest dim (pool M lo hi)) := by
  unfold Inputs at inputs
  unfold SpecErrorResolved.conditions
  refine underBinders_mp1 de fuel source.binders c _ _ ?_ inputs
  intro c' hc
  cases ha : source.assumes <;> cases hp : source.ensures <;> simp only [ha, hp] at hc ⊢
  obtain ⟨hw, hL, hclean, he, hB, hwires, hguards⟩ := hc
  refine ⟨hw, hL, ?_, ?_, assertion_reset region de fuel c' _ hwires hguards⟩
  · rw [Function.comp_apply, reset_fixes dim (pool M lo hi) _
      (region.source_preserves lo hi region.record_after region.record_before _ hclean)]
    exact (lower _ hclean).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  · intro σ τ
    exact (reset_lipschitz region σ τ).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

#verify_clean postDisjoint_pool
#verify_clean assertion_reset
#verify_clean reset_lipschitz
#verify_clean conditions_of_lowering

end FormalRV.QParamSpecPPM.GuardErasedSpec
