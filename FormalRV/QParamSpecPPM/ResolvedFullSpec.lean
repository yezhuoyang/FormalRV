import FormalRV.QParamSpecPPM.SpecErrorResolved
import FormalRV.QParamSpecPPM.ClassicalTransfer

/-! Definition-aware approximation of the full assertion. Quantum and classical clauses
share one comparison state; two unrelated approximate witnesses would not suffice. The
existing error transformation retains compiler error plus continuity times source error. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ResolvedFullSpec

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec (inputDensity errorValue)
open FormalRV.QParamSpecPPM.SpecErrorEmission
open scoped Matrix.Norms.L2Operator

/-- The right support is automatic for physical source outputs, and is recorded explicitly
for arbitrary comparison matrices because `DensityMat` itself does not assert Hermiticity. -/
noncomputable def CregSupport (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) (σ : DensityMat dim) : Prop :=
  cregHolds de fuel c dim σ post.creg ∧ ∀ p ∈ post.creg,
    σ * (bandProj dim (p.1.wires de fuel c)
      (fun j ↦ Nat.testBit (toN (SExpr.evalF de fuel c p.2)) j)).conjTranspose = σ

noncomputable def approxAssertionHolds (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) (ρin ρout : DensityMat dim) : Prop :=
  ErrorDefinitions.wellFormed de fuel c post ∧ ∃ σ : DensityMat dim,
    ApproximateSpec.assertionHolds de fuel c dim post σ ∧
      CregSupport de fuel c dim post σ ∧
      ‖ρout - σ‖ ≤ errorValue de fuel c post * ‖ρin‖

noncomputable def approxSpecTriple (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  underBinders de fuel b.binders c fun c' ↦ match b.assumes, b.ensures with
    | some pre, some post => approxAssertionHolds de fuel c' dim post
        (inputDensity de fuel c' dim pre) (c_eval C (inputDensity de fuel c' dim pre))
    | _, _ => False

theorem quantum {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {post : Assertion} {ρin ρout : DensityMat dim}
    (h : approxAssertionHolds de fuel c dim post ρin ρout) :
    SpecErrorResolved.approxAssertionHolds de fuel c dim post ρin ρout := by
  obtain ⟨hw, σ, hq, _, he⟩ := h
  exact ⟨hw, σ, hq, he⟩

/-- The established quantum and classical meanings hold at one common comparison state. -/
theorem joint_witness {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {post : Assertion} {ρin ρout : DensityMat dim}
    (h : approxAssertionHolds de fuel c dim post ρin ρout) :
    ∃ σ : DensityMat dim, ApproximateSpec.assertionHolds de fuel c dim post σ ∧
      cregHolds de fuel c dim σ post.creg ∧
      ‖ρout - σ‖ ≤ errorValue de fuel c post * ‖ρin‖ := by
  obtain ⟨_, σ, hq, hc, he⟩ := h
  exact ⟨σ, hq, hc.1, he⟩

theorem assertion_of_source (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : Assertion) (compiler : Option SExpr) (continuity : SExpr)
    (ρin ρs ρp : DensityMat dim) (J : DensityMat dim → DensityMat dim)
    (hs : approxAssertionHolds de fuel c dim source ρin ρs)
    (hc : ErrorDefinitions.wellFormed de fuel c { source with err := compiler })
    (hL : ErrorDefinitions.wellFormed de fuel c { source with err := some continuity })
    (hlower : ‖ρp - J ρs‖ ≤ errorValue de fuel c { source with err := compiler } * ‖ρin‖)
    (hlip : ∀ σ τ, ‖J σ - J τ‖ ≤ (SExpr.evalF de fuel c continuity).re * ‖σ - τ‖)
    (hq : ∀ σ, ApproximateSpec.assertionHolds de fuel c dim source σ →
      ApproximateSpec.assertionHolds de fuel c dim source (J σ))
    (hclass : ∀ σ, CregSupport de fuel c dim source σ →
      CregSupport de fuel c dim source (J σ)) :
    approxAssertionHolds de fuel c dim (assertion compiler continuity source) ρin ρp := by
  have hw := SpecErrorResolved.wellFormed de fuel c source compiler continuity hs.1 hc hL
  obtain ⟨_, σ, hσ, hcs, he⟩ := hs
  refine ⟨hw, J σ, ?_, hclass σ hcs, ?_⟩
  · exact (ApproximateSpec.assertionHolds_congr_ket de fuel c dim (a := source)
      (b := assertion compiler continuity source) rfl _).mp (hq σ hσ)
  · rw [error_value de fuel c source compiler continuity hL.2.1.2]
    calc
      ‖ρp - J σ‖ ≤ ‖ρp - J ρs‖ + ‖J ρs - J σ‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ errorValue de fuel c { source with err := compiler } * ‖ρin‖ +
          (SExpr.evalF de fuel c continuity).re * ‖ρs - σ‖ := add_le_add hlower (hlip _ _)
      _ ≤ errorValue de fuel c { source with err := compiler } * ‖ρin‖ +
          (SExpr.evalF de fuel c continuity).re * (errorValue de fuel c source * ‖ρin‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left he hL.2.2)
      _ = _ := by ring

noncomputable def ClassicalConditions (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : SpecBlock) (J : Ctx → DensityMat dim → DensityMat dim) : Prop :=
  underBinders de fuel source.binders c fun c' ↦ match source.assumes, source.ensures with
    | some _, some post => ∀ σ, CregSupport de fuel c' dim post σ →
        CregSupport de fuel c' dim post (J c' σ)
    | _, _ => False

theorem spec_of_source (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : SpecBlock) (compiler : Option SExpr) (continuity : SExpr)
    (Cs Cp : BaseCom dim) (J : Ctx → DensityMat dim → DensityMat dim)
    (hs : approxSpecTriple source de fuel c dim Cs)
    (hq : SpecErrorResolved.conditions de fuel c dim source compiler continuity Cs Cp J)
    (hc : ClassicalConditions de fuel c dim source J) :
    approxSpecTriple (block compiler continuity source) de fuel c dim Cp := by
  unfold approxSpecTriple at hs ⊢
  unfold SpecErrorResolved.conditions at hq
  unfold ClassicalConditions at hc
  have hqc := underBinders_mp2 de fuel source.binders c _ _ (fun c' ↦ _ ∧ _)
    (fun _ a b ↦ And.intro a b) hq hc
  simp only [block]
  refine underBinders_mp2 de fuel source.binders c _ _ _ ?_ hs hqc
  intro c' hs hqc
  cases ha : source.assumes <;> cases hp : source.ensures <;>
    simp only [ha, hp, Option.map_some] at hs hqc ⊢
  obtain ⟨⟨hw, hL, hlower, hlip, hpost⟩, hclass⟩ := hqc
  exact assertion_of_source de fuel c' dim _ compiler continuity _ _ _ (J c')
    hs hw hL hlower hlip hpost hclass

/-- Reuse the two existing exact source columns at their common actual source output.
This adapter does not pretend that two separate approximate witnesses are a joint witness. -/
theorem of_exact_source (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : SpecBlock) (Cs : BaseCom dim)
    (hs : specTriple source de fuel c dim Cs)
    (hc : specCregOf source de fuel c dim Cs)
    (hz : ∀ post, source.ensures = some post → post.err = none) :
    approxSpecTriple source de fuel c dim Cs := by
  unfold specTriple at hs
  unfold specCregOf at hc
  unfold approxSpecTriple
  refine underBinders_mp2 de fuel source.binders c _ _ _ ?_ hs hc
  intro c' hs hc
  cases ha : source.assumes with
  | none => simp only [ha] at hs
  | some pre =>
    cases hp : source.ensures with
    | none => simp only [ha, hp] at hs
    | some post =>
      simp only [ha, hp] at hs hc ⊢
      refine ⟨?_, _, hs, ⟨hc, ?_⟩, ?_⟩
      · simp [ErrorDefinitions.wellFormed, ErrorDefinitions.inputsResolved,
          ApproximateSpec.errorArraysBound, errorValue, hz post hp]
      · intro p hp
        have hρ := c_eval_conjTranspose Cs (inputDensity de fuel c' dim pre)
          (by simp [inputDensity])
        simp only [inputDensity] at hρ
        have he := congrArg Matrix.conjTranspose (hc p hp)
        simpa only [Matrix.conjTranspose_mul, hρ] using he
      · simp [errorValue, hz post hp, inputDensity]

#verify_clean quantum
#verify_clean joint_witness
#verify_clean assertion_of_source
#verify_clean spec_of_source
#verify_clean of_exact_source

end FormalRV.QParamSpecPPM.ResolvedFullSpec
