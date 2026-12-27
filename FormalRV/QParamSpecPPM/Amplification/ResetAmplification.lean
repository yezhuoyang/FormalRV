import FormalRV.QParamSpecPPM.Certificates.ExactChannelBounds
import FormalRV.QParamSpecPPM.Semantics.OutcomeError
import FormalRV.Core.UComUnitary

/-!
# Amplification ceiling of the reset chain

This module gives a scalar ceiling for the proof-witness reset chain. Unitarity of the actual X command
and the projector norm bound imply a factor of at most two per reset (`resetAt_factor_le_two`), and
`resetChain_factor_le` bounds the whole chain. No reset is introduced into a compiled program by these
bounds.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ResetAmplification

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning Matrix
open scoped Matrix.Norms.L2Operator

theorem resetAt_factor_le_two (dim r : Nat) (hr : r < dim) :
    ExactChannelBounds.factor (resetAt dim r) ≤ 2 := by
  have hu : (uc_eval (BaseUCom.X r : BaseUCom dim))ᴴ *
      uc_eval (BaseUCom.X r : BaseUCom dim) = 1 :=
    FormalRV.Framework.uc_eval_unitary_of_wellTyped _ (.app1 hr)
  have hx : ExactChannelBounds.conjugationFactor (uc_eval (BaseUCom.X r : BaseUCom dim)) = 1 := by
    unfold ExactChannelBounds.conjugationFactor
    rw [Matrix.l2_opNorm_conjTranspose, ← CStarRing.norm_star_mul_self]
    change ‖(uc_eval (BaseUCom.X r : BaseUCom dim))ᴴ * uc_eval (BaseUCom.X r)‖ = 1
    rw [hu, norm_one]
  have hp (b : Bool) : ExactChannelBounds.conjugationFactor (BaseUCom.proj r dim b) ≤ 1 := by
    unfold ExactChannelBounds.conjugationFactor
    rw [BaseUCom.proj_conjTranspose]
    have hn := OutcomeError.proj_norm_le r dim b
    nlinarith [norm_nonneg (BaseUCom.proj r dim b)]
  simpa only [resetAt, ExactChannelBounds.factor, hx, one_mul, one_add_one_eq_two] using!
    add_le_add (hp true) (hp false)

/-- Arbitrary symbolic reset-list length, with only per-wire physical bounds. -/
theorem resetChain_factor_le (dim : Nat) (W : List Nat) (hW : ∀ w ∈ W, w < dim) :
    ExactChannelBounds.factor (resetChain dim W) ≤ (2 : ℝ)^W.length := by
  induction W with
  | nil => simp [resetChain, ExactChannelBounds.factor]
  | cons w ws ih =>
    have htail := ih (fun v hv ↦ hW v (List.mem_cons_of_mem w hv))
    have hhead := resetAt_factor_le_two dim w (hW w List.mem_cons_self)
    simpa only [resetChain, ExactChannelBounds.factor, List.length_cons, pow_succ] using!
      mul_le_mul htail hhead (ExactChannelBounds.factor_nonneg (resetAt dim w))
        (by positivity : (0 : ℝ) ≤ 2^ws.length)

#verify_clean resetAt_factor_le_two
#verify_clean resetChain_factor_le

end FormalRV.QParamSpecPPM.ResetAmplification
