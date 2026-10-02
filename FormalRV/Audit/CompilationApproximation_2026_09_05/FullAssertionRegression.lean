import FormalRV.QParamSpecPPM.GuardedFullSpec
import FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedResourceErrorRegression

/-! Nonempty classical assertions and positive inherited error. The identity-channel
regression tests transport of a joint source proof, not correctness of an invented circuit. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.FullAssertionRegression

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM
open GeneratedResourceErrorRegression (compiler inherited context)
open scoped Matrix.Norms.L2Operator

def post : Assertion :=
  { ket := .w (.ketConst false (.one .q (.lit 0))), err := some inherited,
    creg := [(.one .c (.lit 4), .lit 0)] }

theorem nonempty_classical : post.creg.length = 1 := rfl

theorem includes_guard : GuardedFullSpec.Support [] 64 context 6 post ∧
    4 ∈ (post.creg.head!).1.wires [] 64 context := by
  norm_num [GuardedFullSpec.Support, post, Band.wires, context, Ctx.recBase,
    evalF_lit_any, toN, toI_natCast]
  norm_num [toI]
  decide

theorem source_budget : ApproximateSpec.errorValue [] 64 context post = (1 : ℝ)/32 := by
  norm_num [post, inherited, ApproximateSpec.errorValue, SExpr.evalF]

theorem target_budget : ApproximateSpec.errorValue [] 64 context
    (SpecErrorEmission.assertion (some compiler) (.lit 2) post) = (5 : ℝ)/64 :=
  GeneratedResourceErrorRegression.inherited_error_retained post rfl

theorem full_identity_transport (dim : Nat) (ρin ρ : DensityMat dim)
    (hs : ResolvedFullSpec.approxAssertionHolds [] 64 context dim post ρin ρ) :
    ResolvedFullSpec.approxAssertionHolds [] 64 context dim
      (SpecErrorEmission.assertion (some compiler) (.lit 2) post) ρin
      (c_eval Com.cskip ρ) := by
  apply ResolvedFullSpec.assertion_of_source [] 64 context dim post (some compiler) (.lit 2)
    ρin ρ ρ id hs
  · norm_num [ErrorDefinitions.wellFormed, ErrorDefinitions.inputsResolved,
      ErrorDefinitions.Resolved, ApproximateSpec.errorArraysBound, ApproximateSpec.errorArrayNames,
      ApproximateSpec.errorValue, compiler, SExpr.evalF]
  · norm_num [ErrorDefinitions.wellFormed, ErrorDefinitions.inputsResolved,
      ErrorDefinitions.Resolved, ApproximateSpec.errorArraysBound, ApproximateSpec.errorArrayNames,
      ApproximateSpec.errorValue, SExpr.evalF]
  · simp only [id_eq, sub_self, norm_zero]
    apply mul_nonneg _ (norm_nonneg _)
    norm_num [ApproximateSpec.errorValue, compiler, SExpr.evalF]
  · intro σ τ
    have h2 : (SExpr.evalF [] 64 context (.lit 2)).re = 2 := by norm_num [evalF_lit_any]
    simpa only [id_eq, h2] using
      (show ‖σ - τ‖ ≤ 2 * ‖σ - τ‖ by nlinarith [norm_nonneg (σ - τ)])
  · exact fun _ h ↦ h
  · exact fun _ h ↦ h

theorem same_comparison_state (dim : Nat) (ρin ρ : DensityMat dim)
    (hs : ResolvedFullSpec.approxAssertionHolds [] 64 context dim post ρin ρ) :
    ∃ σ : DensityMat dim,
      ApproximateSpec.assertionHolds [] 64 context dim post σ ∧
        cregHolds [] 64 context dim σ post.creg ∧ ‖ρ - σ‖ ≤ (5 : ℝ)/64 * ‖ρin‖ := by
  obtain ⟨σ, hq, hc, he⟩ :=
    ResolvedFullSpec.joint_witness (full_identity_transport dim ρin ρ hs)
  refine ⟨σ, ?_, hc, ?_⟩
  · exact (ApproximateSpec.assertionHolds_congr_ket [] 64 context dim
      (a := SpecErrorEmission.assertion (some compiler) (.lit 2) post) (b := post) rfl σ).mp hq
  · rw [target_budget] at he
    exact he

theorem compiler_only_rejected :
    ¬ ApproximateSpec.errorValue [] 64 context
      (SpecErrorEmission.assertion (some compiler) (.lit 2) post) ≤ (1 : ℝ)/64 := by
  rw [target_budget]
  norm_num

#verify_clean nonempty_classical
#verify_clean includes_guard
#verify_clean source_budget
#verify_clean target_budget
#verify_clean full_identity_transport
#verify_clean same_comparison_state
#verify_clean compiler_only_rejected

end FormalRV.Audit.CompilationApproximation_2026_09_05.FullAssertionRegression
