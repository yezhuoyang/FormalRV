/-
  FormalRV.Descent.PPMBridgeResiduals
  ───────────────────────────────────
  **CLOSING THE NAMED RESIDUALS OF `PPMSuccessFam.FamPhaseMarginalBridge`.**

  `PPMSuccessFam` (48 gates) discharged the STRUCTURAL half of the phase-marginal bridge: the
  compiled program now contains genuine controlled powers
  (`uc_eval_famOracleGate_eq_controlled_powers`), and `shorOracleStage_family_anchor` proves by
  `rfl` that its family is literally the one `WholeProgramExact.shorOracleStage` feeds to
  `controlled_powers`.  What it could not close, and named honestly in its §7, is four
  discrepancies between the two sides of the bridge:

      (b1b)  width transport from `famWidth` (which carries `ctrlAnc`'s control ancillas) down to
             `(k+1) + (bits + sqir_modmult_rev_anc bits)`, plus the MSB/LSB `revPerm` frame
      (b2)   the H layer: the rotation IR's `hLayerMat` is built from the UNNORMALISED `hadSum`,
             while `shorProgramOp`'s prep is `uc_eval (BaseUCom.npar_H (k+1))`
      (b3)   the input: an arbitrary unit `ψ` versus `Shor_initial_state`
      (b4)   `WidthTransport.bitRevResidual` — a bit-reversal RELABELLING of the phase index,
             PROVED ≠ identity for `2 ≤ m` (`bitRevResidual_ne_one`)

  ## §1 closes (b2), and it was already 95% present

  `HLayerDict.hLayerMat_dictionary` (proved in an earlier round) relates `hLayerMat` to
  `uc_eval (HLayerDict.hLayerU n k)`.  What nobody noticed is that `hLayerU` and
  `BaseUCom.npar_H` are THE SAME RECURSION:

      hLayerU n 0       = SKIP                         npar_H 0     = npar 0 _        = SKIP
      hLayerU n (k+1)   = seq (hLayerU n k) (H k)      npar_H (k+1) = seq (npar k H) (H k)

  (`HLayerDict.lean:32` vs `Core/UnitaryOps.lean:829,861`).  So the existing dictionary entry
  applies to `npar_H` verbatim, and (b2) is not a discrepancy needing new mathematics — it is
  exactly the factor `(√2/2)^k` together with the bit-reversal frame, both already accounted.

  ## Honest scope — what this file does NOT close

  * **(b1b) OPEN.**  `WidthTransport.denoteSeq_width_transport` supplies the `denoteSeq` half
    (`revPerm (m+r) * denoteSeq (m+r) rs * revPerm (m+r) = kronSq (revPerm m * denoteSeq m rs * revPerm m) 1`),
    but the `famWidth` register additionally carries `ctrlAnc`'s ~one-ancilla-per-Toffoli block, and
    transporting the CONTROLLED stage across that padding is not done here.
  * **(b3) OPEN.**  Nothing here specialises `ψ` to `Shor_initial_state`.
  * **(b4) accounted, not eliminated.**  The relabelling is real and irremovable per-outcome;
    `PPMSuccessFam.sum_range_bitReverseVal` handles it at the level of the acceptance SUM, because
    `bitReverseVal (k+1)` is a bijection of `[0, 2^(k+1))`.  ⚠ Do NOT restate that as
    "`r_found` is bit-reversal invariant" — `WidthTransport`'s own header records that it is not,
    in general, per outcome.
  * A clean-control-ancilla hypothesis is IRREMOVABLE in this construction: on a dirty ancilla
    `ctrlAnc`'s uncompute leaves it flipped, so the `ctrlAnc`↔`control` agreement is an equality of
    VECTORS ON A SECTOR, never a matrix identity.  That is physics, not proof debt.
  * No `sorry`, no `axiom`, no `native_decide`, no `by decide`.
-/
import FormalRV.Descent.HLayerDict
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.PPMBridgeResiduals

open FormalRV.Framework FormalRV.PauliRotation FormalRV.Descent
open FormalRV.Descent.Dictionary (revPerm)

/-! ## §1. Residual (b2): the H layer. -/

/-- **`hLayerU` IS `npar_H`.**  Same recursion, so the dictionary entry proved for one transfers to
the other with no new content.  (`HLayerDict.lean:32` vs `Core/UnitaryOps.lean:829,861`.) -/
theorem hLayerU_eq_npar_H (n : Nat) :
    ∀ k, HLayerDict.hLayerU n k = (BaseUCom.npar_H k : BaseUCom n) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      show UCom.seq (HLayerDict.hLayerU n k) (BaseUCom.H k) = _
      rw [ih]; rfl

/-- **★★★ RESIDUAL (b2), CLOSED.**  The unnormalised rotation-IR H layer `hLayerMat` and the SQIR
prep `npar_H` that `WholeProgramExact.shorProgramOp` actually applies differ by EXACTLY `(√2/2)^k`
and the bit-reversal frame — there is no further discrepancy to account for.

This is the (b2) entry of `PPMSuccessFam` §7's residual list. -/
theorem uc_eval_npar_H_eq_hLayerMat (n : Nat) (hn : 0 < n) :
    ∀ k, k ≤ n →
      (uc_eval (BaseUCom.npar_H k : BaseUCom n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
        = (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ k • (revPerm n * hLayerMat n k * revPerm n) := by
  intro k hk
  rw [← hLayerU_eq_npar_H n k]
  exact HLayerDict.hLayerMat_dictionary n hn k hk

/-- The same fact with the scalar moved to the other side — the orientation the bridge's LHS wants
(`hLayerMat` in terms of `uc_eval (npar_H)`), so a consumer need not re-derive the inversion. -/
theorem hLayerMat_eq_uc_eval_npar_H (n : Nat) (hn : 0 < n) (k : Nat) (hk : k ≤ n) :
    revPerm n * hLayerMat n k * revPerm n
      = (((Real.sqrt 2 / 2 : ℝ) : ℂ))⁻¹ ^ k
          • (uc_eval (BaseUCom.npar_H k : BaseUCom n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  have h2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0:ℝ) < Real.sqrt 2 / 2 := by
      have := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2); linarith
    exact_mod_cast ne_of_gt this
  rw [uc_eval_npar_H_eq_hLayerMat n hn k hk, smul_smul, ← mul_pow,
      inv_mul_cancel₀ h2, one_pow, one_smul]

#verify_clean FormalRV.Descent.PPMBridgeResiduals.hLayerU_eq_npar_H
#verify_clean FormalRV.Descent.PPMBridgeResiduals.uc_eval_npar_H_eq_hLayerMat
#verify_clean FormalRV.Descent.PPMBridgeResiduals.hLayerMat_eq_uc_eval_npar_H

end FormalRV.Descent.PPMBridgeResiduals
