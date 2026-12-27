import FormalRV.QParamSpecPPM.ErrorRows.SpecErrorEmission
import FormalRV.QParamSpecPPM.ErrorRows.ErrorDefinitions

/-!
# Emitted error bounds with checked definition resolution

This module composes emitted error bounds with explicitly checked definition resolution. It defines
`approxAssertionHolds`, `approxSpecTriple`, `conditions` and `exactConditions`, and proves `wellFormed`,
`assertion_of_source`, `spec_of_source`, `spec_of_old_source` and `spec_of_exact_source`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SpecErrorResolved

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning
open ApproximateSpec
open SpecErrorEmission
open scoped Matrix.Norms.L2Operator

/-- The existing quantum comparison-state meaning, with the opt-in definition-aware bound
guard. Classical assertions and outcome probabilities keep their independent existing columns. -/
noncomputable def approxAssertionHolds (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (post : Assertion) (ρin ρout : DensityMat dim) : Prop :=
  ErrorDefinitions.wellFormed de fuel c post ∧
    ∃ σ : DensityMat dim, ApproximateSpec.assertionHolds de fuel c dim post σ ∧
      ‖ρout - σ‖ ≤ errorValue de fuel c post * ‖ρin‖

theorem of_old {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {post : Assertion} {ρin ρout : DensityMat dim}
    (h : ApproximateSpec.approxAssertionHolds de fuel c dim post ρin ρout) :
    approxAssertionHolds de fuel c dim post ρin ρout :=
  ⟨ErrorDefinitions.wellFormed_of_old h.1, h.2⟩

/-- The same parsed binders and assumptions as the existing quantum specification column. -/
noncomputable def approxSpecTriple (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) : Prop :=
  underBinders de fuel b.binders c fun c' =>
    match b.assumes, b.ensures with
    | some pre, some post =>
        let ρin := QParamSpec.Hoare.PreparedState de fuel c' dim pre
        approxAssertionHolds de fuel c' dim post ρin (c_eval C ρin)
    | _, _ => False

theorem spec_of_old {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim}
    (h : ApproximateSpec.approxSpecTriple b de fuel c dim C) :
    approxSpecTriple b de fuel c dim C := by
  unfold ApproximateSpec.approxSpecTriple at h
  unfold approxSpecTriple
  apply underBinders_mp1 de fuel b.binders c _ _ _ h
  intro c' hs
  cases ha : b.assumes <;> cases hp : b.ensures <;> simp only [ha, hp] at hs ⊢
  exact of_old hs

/-- The additive transformation preserves the definition-aware guard, including hidden inputs,
call arity and actual expression fuel. The old, function-free theorem remains unchanged. -/
theorem wellFormed (de : DefEnv) (fuel : Nat) (c : Ctx) (source : Assertion)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ErrorDefinitions.wellFormed de fuel c source)
    (hc : ErrorDefinitions.wellFormed de fuel c { source with err := compiler })
    (hL : ErrorDefinitions.wellFormed de fuel c { source with err := some continuity }) :
    ErrorDefinitions.wellFormed de fuel c (assertion compiler continuity source) := by
  rcases hL with ⟨hLa, ⟨hLi, hLr⟩, hLn⟩
  change (∀ name ∈ errorArrayNames continuity, ∃ values, (name, values) ∈ c.arrs) at hLa
  change ErrorDefinitions.Resolved de fuel c continuity at hLi
  change (SExpr.evalF de fuel c continuity).im = 0 at hLr
  change 0 ≤ (SExpr.evalF de fuel c continuity).re at hLn
  cases compiler <;> cases he : source.err <;>
    simp only [assertion, combine, he, ErrorDefinitions.wellFormed, errorArraysBound,
      ErrorDefinitions.inputsResolved, errorValue, errorArrayNames, List.mem_append,
      ErrorDefinitions.resolved_add, ErrorDefinitions.resolved_mul,
      evalF_add_any, evalF_mul_any, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im] at hs hc ⊢
  · exact hs
  · exact ⟨(fun name h => h.elim (hLa name) (hs.1 name)),
      ⟨⟨hLi, hs.2.1.1⟩, by simp [hLr, hs.2.1.2]⟩,
      by simpa [hLr] using! mul_nonneg hLn hs.2.2⟩
  · exact hc
  · exact ⟨(fun name h => h.elim (hc.1 name)
        (fun h => h.elim (hLa name) (hs.1 name))),
      ⟨⟨hc.2.1.1, hLi, hs.2.1.1⟩, by simp [hc.2.1.2, hLr, hs.2.1.2]⟩,
      by simpa [hLr] using! add_nonneg hc.2.2 (mul_nonneg hLn hs.2.2)⟩

/-- Compose the source's proved quantum approximation with the local compiler error using
the same explicit resource map and continuity constant. The compiler premise is a local
certificate endpoint; no target assertion or composed program error is assumed. -/
theorem assertion_of_source (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : Assertion) (compiler : Option SExpr) (continuity : SExpr)
    (ρin ρs ρp : DensityMat dim) (J : DensityMat dim → DensityMat dim)
    (hs : approxAssertionHolds de fuel c dim source ρin ρs)
    (hc : ErrorDefinitions.wellFormed de fuel c { source with err := compiler })
    (hL : ErrorDefinitions.wellFormed de fuel c { source with err := some continuity })
    (hlower : ‖ρp - J ρs‖ ≤
      errorValue de fuel c { source with err := compiler } * ‖ρin‖)
    (hlip : ∀ σ τ, ‖J σ - J τ‖ ≤
      (SExpr.evalF de fuel c continuity).re * ‖σ - τ‖)
    (hpost : ∀ σ, ApproximateSpec.assertionHolds de fuel c dim source σ →
      ApproximateSpec.assertionHolds de fuel c dim source (J σ)) :
    approxAssertionHolds de fuel c dim (assertion compiler continuity source) ρin ρp := by
  have hw := wellFormed de fuel c source compiler continuity hs.1 hc hL
  obtain ⟨_, σ, hσ, he⟩ := hs
  refine ⟨hw, J σ,
    (ApproximateSpec.assertionHolds_congr_ket de fuel c dim (a := source)
      (b := assertion compiler continuity source) rfl _).mp (hpost σ hσ), ?_⟩
  rw [error_value de fuel c source compiler continuity hL.2.1.2]
  calc
    ‖ρp - J σ‖ ≤ ‖ρp - J ρs‖ + ‖J ρs - J σ‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ errorValue de fuel c { source with err := compiler } * ‖ρin‖ +
        (SExpr.evalF de fuel c continuity).re * ‖ρs - σ‖ := add_le_add hlower (hlip _ _)
    _ ≤ errorValue de fuel c { source with err := compiler } * ‖ρin‖ +
        (SExpr.evalF de fuel c continuity).re * (errorValue de fuel c source * ‖ρin‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left he hL.2.2)
    _ = _ := by ring

/-- The scoped compilation packet supplies these facts at the parsed input. This is the
specification-transport interface, not a proof of the compiler discrepancy field by itself. -/
noncomputable def conditions (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : SpecBlock) (compiler : Option SExpr) (continuity : SExpr)
    (Cs Cp : BaseCom dim) (J : Ctx → DensityMat dim → DensityMat dim) : Prop :=
  underBinders de fuel source.binders c fun c' =>
    match source.assumes, source.ensures with
    | some pre, some post =>
        let ρin := QParamSpec.Hoare.PreparedState de fuel c' dim pre
        ErrorDefinitions.wellFormed de fuel c' { post with err := compiler } ∧
        ErrorDefinitions.wellFormed de fuel c' { post with err := some continuity } ∧
        ‖c_eval Cp ρin - J c' (c_eval Cs ρin)‖ ≤
          errorValue de fuel c' { post with err := compiler } * ‖ρin‖ ∧
        (∀ σ τ, ‖J c' σ - J c' τ‖ ≤
          (SExpr.evalF de fuel c' continuity).re * ‖σ - τ‖) ∧
        (∀ σ, ApproximateSpec.assertionHolds de fuel c' dim post σ →
          ApproximateSpec.assertionHolds de fuel c' dim post (J c' σ))
    | _, _ => False

/-- Lift local compiler evidence and the already proved source column under its actual parsed
binders. The target is the generated block, and its assertion is the conclusion. -/
theorem spec_of_source (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : SpecBlock) (compiler : Option SExpr) (continuity : SExpr)
    (Cs Cp : BaseCom dim) (J : Ctx → DensityMat dim → DensityMat dim)
    (hs : approxSpecTriple source de fuel c dim Cs)
    (hc : conditions de fuel c dim source compiler continuity Cs Cp J) :
    approxSpecTriple (block compiler continuity source) de fuel c dim Cp := by
  unfold approxSpecTriple at hs ⊢
  unfold conditions at hc
  simp only [block]
  refine underBinders_mp2 de fuel source.binders c _ _ _ ?_ hs hc
  intro c' hs hc
  cases ha : source.assumes with
  | none => simp only [ha] at hs
  | some pre =>
    cases hp : source.ensures with
    | none => simp only [ha, hp] at hs
    | some post =>
      simp only [ha, hp, Option.map_some] at hs hc ⊢
      obtain ⟨hw, hL, hlower, hlip, hpost⟩ := hc
      exact assertion_of_source de fuel c' dim post compiler continuity _ _ _
        (J c') hs hw hL hlower hlip hpost

theorem spec_of_old_source (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : SpecBlock) (compiler : Option SExpr) (continuity : SExpr)
    (Cs Cp : BaseCom dim) (J : Ctx → DensityMat dim → DensityMat dim)
    (hs : ApproximateSpec.approxSpecTriple source de fuel c dim Cs)
    (hc : conditions de fuel c dim source compiler continuity Cs Cp J) :
    approxSpecTriple (block compiler continuity source) de fuel c dim Cp :=
  spec_of_source de fuel c dim source compiler continuity Cs Cp J (spec_of_old hs) hc

/-- Exact sources have no source-error term to amplify. Resource maps therefore need no
Lipschitz premise on this path, even when resets increase the full-register operator norm. -/
theorem assertion_of_exact_source (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : Assertion) (compiler : Option SExpr) (continuity : SExpr)
    (ρin ρs ρp : DensityMat dim) (J : DensityMat dim → DensityMat dim)
    (he : source.err = none)
    (hs : ApproximateSpec.assertionHolds de fuel c dim source ρs)
    (hc : ErrorDefinitions.wellFormed de fuel c { source with err := compiler })
    (hlower : ‖ρp - J ρs‖ ≤
      errorValue de fuel c { source with err := compiler } * ‖ρin‖)
    (hpost : ApproximateSpec.junkInvisible de fuel c dim source J ρs) :
    approxAssertionHolds de fuel c dim (assertion compiler continuity source) ρin ρp := by
  have ht : assertion compiler continuity source = { source with err := compiler } := by
    cases compiler <;> simp [assertion, combine, he]
  rw [ht]
  exact ⟨hc, J ρs,
    (ApproximateSpec.assertionHolds_congr_ket de fuel c dim (a := source)
      (b := { source with err := compiler }) rfl _).mp
        (ApproximateSpec.assertionHolds_of_invisible_junk de fuel c dim source J ρs hs hpost),
    hlower⟩

noncomputable def exactConditions (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : SpecBlock) (compiler : Option SExpr)
    (Cs Cp : BaseCom dim) (J : Ctx → DensityMat dim → DensityMat dim) : Prop :=
  underBinders de fuel source.binders c fun c' =>
    match source.assumes, source.ensures with
    | some pre, some post =>
        let ρin := QParamSpec.Hoare.PreparedState de fuel c' dim pre
        post.err = none ∧
        ErrorDefinitions.wellFormed de fuel c' { post with err := compiler } ∧
        ‖c_eval Cp ρin - J c' (c_eval Cs ρin)‖ ≤
          errorValue de fuel c' { post with err := compiler } * ‖ρin‖ ∧
        ApproximateSpec.junkInvisible de fuel c' dim post (J c') (c_eval Cs ρin)
    | _, _ => False

theorem spec_of_exact_source (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : SpecBlock) (compiler : Option SExpr) (continuity : SExpr)
    (Cs Cp : BaseCom dim) (J : Ctx → DensityMat dim → DensityMat dim)
    (hs : specTriple source de fuel c dim Cs)
    (hc : exactConditions de fuel c dim source compiler Cs Cp J) :
    approxSpecTriple (block compiler continuity source) de fuel c dim Cp := by
  unfold specTriple at hs
  unfold approxSpecTriple exactConditions at *
  simp only [block]
  refine underBinders_mp2 de fuel source.binders c _ _ _ ?_ hs hc
  intro c' hs hc
  cases ha : source.assumes with
  | none => simp only [ha] at hs
  | some pre =>
    cases hp : source.ensures with
    | none => simp only [ha, hp] at hs
    | some post =>
      simp only [ha, hp, Option.map_some] at hs hc ⊢
      obtain ⟨he, hw, hlower, hpost⟩ := hc
      exact assertion_of_exact_source de fuel c' dim post compiler continuity _ _ _
        (J c') he hs hw hlower hpost

#verify_clean of_old
#verify_clean spec_of_old
#verify_clean wellFormed
#verify_clean assertion_of_source
#verify_clean spec_of_source
#verify_clean spec_of_old_source
#verify_clean assertion_of_exact_source
#verify_clean spec_of_exact_source

end FormalRV.QParamSpecPPM.SpecErrorResolved
