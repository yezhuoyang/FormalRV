import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthAllocation
import FormalRV.QParamSpecPPM.BinaryResourceSummary
import FormalRV.QParamSpecPPM.ResetAmplification
import FormalRV.QParamSpecPPM.ErrorDefinitions

/-! A fully explicit parametric continuity expression. The comparison-witness reset costs
at most two per private record, plus one syndrome wire; it is not an emitted program gate. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LookupContinuityExpression

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM QromAllDepthScoping QromAllDepthAllocation

def sitesExpr : SExpr :=
  BinaryResourceSummary.expression (.var "d") (.mul (.lit 3) (.var "W")) (.lit 39)

def continuity : SExpr :=
  .mul (.pow (.lit 576) sitesExpr)
    (.pow (.lit 2) (.add (.lit 1) (.mul (.lit 3) sitesExpr)))

def ceiling (d W : Nat) : ℝ := (576 : ℝ)^sites d W * (2 : ℝ)^(1+slots d W)

theorem sites_value (de : DefEnv) (fuel : Nat) (c : Ctx) (d W : Nat)
    (hd : c.lookupVar "d" = (d : ℂ)) (hW : c.lookupVar "W" = (W : ℂ)) :
    SExpr.evalF de fuel c sitesExpr = (sites d W : ℂ) := by
  apply BinaryResourceSummary.expression_natural
  · simpa only [SExpr.evalF] using hd
  · simp [SExpr.evalF,hW]
  · simp only [SExpr.evalF]

theorem value (de : DefEnv) (fuel : Nat) (c : Ctx) (d W : Nat)
    (hd : c.lookupVar "d" = (d : ℂ)) (hW : c.lookupVar "W" = (W : ℂ)) :
    SExpr.evalF de fuel c continuity = (ceiling d W : ℂ) := by
  have hn := sites_value de fuel c d W hd hW
  have he : SExpr.evalF de fuel c (.add (.lit 1) (.mul (.lit 3) sitesExpr)) =
      ((1+slots d W : Nat) : ℂ) := by
    simp only [SExpr.evalF,hn,slots_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  simp only [continuity,SExpr.evalF,hn,he,toI_natCast,zpow_natCast]
  simp only [ceiling,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,Nat.cast_ofNat]

theorem nonnegative (d W : Nat) : 0 ≤ ceiling d W := by unfold ceiling; positivity

theorem reset_bound (dim M mb d W : Nat) (B : ℝ)
    (hB : B ≤ (576 : ℝ)^sites d W) (hr : mb+slots d W ≤ M) (hm : M < dim) :
    B * ExactChannelBounds.factor (resetChain dim (RegionComposition.pool M mb
      (mb+slots d W))) ≤ ceiling d W := by
  have hreset := ResetAmplification.resetChain_factor_le dim
    (RegionComposition.pool M mb (mb+slots d W))
    (RegionComposition.pool_bounds dim M mb (mb+slots d W) hr hm)
  have hlen : (RegionComposition.pool M mb (mb+slots d W)).length = 1+slots d W := by
    simp only [RegionComposition.pool,List.length_cons,List.length_range']
    omega
  rw [hlen] at hreset
  exact mul_le_mul hB hreset (ExactChannelBounds.factor_nonneg _) (by positivity)

theorem wellFormed (de : DefEnv) (fuel : Nat) (c : Ctx) (post : Assertion) (d W : Nat)
    (hd : c.lookupVar "d" = (d : ℂ)) (hW : c.lookupVar "W" = (W : ℂ))
    (hds : "d" ∈ c.vars.map Prod.fst) (hWs : "W" ∈ c.vars.map Prod.fst) :
    ErrorDefinitions.wellFormed de fuel c { post with err := some continuity } := by
  apply ErrorDefinitions.wellFormed_of_old
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · simp [ApproximateSpec.errorArraysBound,ApproximateSpec.errorArrayNames,continuity,
      sitesExpr,BinaryResourceSummary.expression]
  · simp [ApproximateSpec.errorInputsSupplied,ErrorInputs.Supplied,ErrorInputs.check,
      continuity,sitesExpr,BinaryResourceSummary.expression,List.contains_iff_mem,hds,hWs]
  · change (SExpr.evalF de fuel c continuity).im = 0
    rw [value de fuel c d W hd hW]
    rfl
  · change 0 ≤ (SExpr.evalF de fuel c continuity).re
    rw [value de fuel c d W hd hW]
    exact nonnegative d W

#verify_clean sites_value
#verify_clean value
#verify_clean nonnegative
#verify_clean reset_bound
#verify_clean wellFormed

end FormalRV.Audit.CompilationApproximation_2026_09_05.LookupContinuityExpression
