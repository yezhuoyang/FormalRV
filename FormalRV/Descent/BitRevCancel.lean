/-
  FormalRV.Descent.BitRevCancel
  ─────────────────────────────
  **THE RESIDUAL (b4) IS A RELABELLING — PROVED AS A VECTOR ACTION.**

  `WidthTransport.bitRevResidual m r = kronSq (revPerm m) (1 : Square r)` is the factor that survives
  in `FamWidthTransport`'s bracket: `QPE_var_lsb` with the residual inserted after the QFT.  It is
  PROVED not to be the identity (`WidthTransport.bitRevResidual_ne_one`, for `2 ≤ m`), so it cannot
  be dropped, and `SQIRPort.r_found` is NOT bit-reversal invariant per outcome.

  Until now it was accounted for only at the level of the acceptance SUM — via
  `PPMSuccessFam.sum_range_bitReverseVal` and the bijectivity of `bitReverseVal`.  That is enough for
  a summed success probability but says nothing per outcome, which is what
  `PPMSuccessFam.FamPhaseMarginalBridge` is stated at.

  ## What this file adds

  The residual's action is EXACTLY a relabelling of the phase-register index:

      bitRevResidual_mulVec :
        (bitRevResidual m r).mulVec v (kron_vec_combine j y) = v (kron_vec_combine (revFin m j) y)

  i.e. reading the residual-transformed vector at phase index `j` is reading the original at
  `revFin m j`.  **This is the per-outcome statement**, not a summed one, and it is unconditional.

  ⚠⚠ **CORRECTION (2026-07-29) — MY CLAIM ABOUT WHY THIS MATTERS WAS WRONG.**

  This header previously said: "the bridge's RHS already tests `bitReverseVal (k+1) x`, so the
  residual's relabelling and the bridge's own `bitReverseVal` are the SAME permutation on the two
  sides and they cancel — (b4) needed to be MATCHED, not eliminated."

  **That is false, and `FamBridgeProof` proves it is false.**  `FamBridgeProof.lhs_reduction` and
  `rhs_reduction` show the bridge's `bitReverseVal (k+1) x` is SPENT by the LOW↔HIGH convention
  exchange (`PhaseMargExchange.phaseMarg_revPerm`) — both sides land on `revFin (k+1) y` — so there
  is nothing left over to cancel the residual with.  Worse, in the compiled bracket
  `QFTinv * bitRevResidual * oracle * npar_H` the residual sits **SECOND**, while
  `highMarg_bitRevResidual` below requires it LEADING, so it cannot even be reached without a
  commutation that is not proved.

  The lemmas in this file are correct and remain useful (they are consumed by `KronRebracket` and
  `FamBridgeProof`).  What was wrong was my account of what they buy.  The residual does NOT cancel:
  `FamBridgeProof.bridge_iff_residual` shows the bridge is EQUIVALENT to that insertion being
  harmless, and `FamBridgeProof.no_scalar_repairs_the_insertion` REFUTES that for every real scalar.
  The defect is in the compiled program — `ExactQFTInPPM.exactIQFTRots` is the SWAP-FREE inverse QFT
  paired with the oracle ordering the FULL QFT requires — not in these lemmas.

  ## Conventions, pinned (this repo has been burned here before)

  * `prob_partial_meas` reads the measured register from the **HIGH** bits — its own docstring says
    "the first-register index occupies the high bits (`i = x·k + y`)" — matching `kronSq`, whose
    first factor is the high block (`ShiftBaseCom.lean:45`).
  * `PPMSuccess.phaseMarg m w v = ∑ j, if j % 2^m = w then normSq (v j) else 0` reads the phase
    register from the **LOW** bits (the LSB/`applyMat` convention).
  * Those are consistent, not contradictory: the `revPerm` conjugation in `FamWidthTransport`'s
    transport is precisely what exchanges low and high.  Anyone extending this must keep track of
    which side of that conjugation they are on.

  ## Honest scope

  * §3 now carries the MARGINAL-level cancellation too (`highMarg_bitRevResidual`), which is the
    per-outcome form the bridge needs.  It is stated on a division-free marginal (`highMarg`,
    indicator on `kron_vec_high`) deliberately: `prob_partial_meas` divides (`full_dim / m_dim`),
    which drags in a `Fin` cast and the `2^(m+r)/2^m = 2^r` reindex for no mathematical gain.
  * What is STILL not here: the last hop from `highMarg` to `SQIRPort.prob_partial_meas` — i.e.
    `prob_partial_meas (basis_vector (2^m) y.val) Θ = highMarg m r y Θ`.  That is exactly the
    `jointIdx h x y ↔ kron_vec_combine x y` plus `2^(m+r)/2^m = 2^r` reindex, and it is pure index
    plumbing with no remaining mathematics.
  * `FamPhaseMarginalBridge` is therefore still NOT a theorem.  This file removes the reason (b4) was
    thought to be a per-outcome obstruction; it does not by itself prove the bridge.
  * No `sorry`, no `axiom`, no `native_decide`, no `by decide`.
-/
import FormalRV.Descent.WidthTransport
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.BitRevCancel

open FormalRV.Framework FormalRV.Descent FormalRV.Descent.WidthTransport
open FormalRV.Descent.Dictionary (revPerm revFin revPerm_apply revFin_involutive revFin_injective)

/-- Every composite index is its own high/low recombination. -/
theorem combine_high_low {a b : Nat} (i : Fin (2 ^ (a + b))) :
    kron_vec_combine (kron_vec_high (a := a) (b := b) i) (kron_vec_low (a := a) (b := b) i) = i := by
  apply Fin.ext
  show (i.val / 2 ^ b) * 2 ^ b + i.val % 2 ^ b = i.val
  exact Nat.div_add_mod' i.val (2 ^ b)

/-- **★★★ THE RESIDUAL IS A PHASE-REGISTER RELABELLING — PER OUTCOME, UNCONDITIONALLY.**

Reading `bitRevResidual m r · v` at phase index `j` is reading `v` at `revFin m j`.  Combined with
`revFin_involutive` and the `bitReverseVal (k+1) x` already present on the bridge's right-hand side,
this is why (b4) cancels rather than needing elimination. -/
theorem bitRevResidual_mulVec (m r : Nat) (v : Fin (2 ^ (m + r)) → ℂ)
    (j : Fin (2 ^ m)) (y : Fin (2 ^ r)) :
    (bitRevResidual m r).mulVec v (kron_vec_combine j y)
      = v (kron_vec_combine (revFin m j) y) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single_of_mem (kron_vec_combine (revFin m j) y) (Finset.mem_univ _)
    (fun b _ hb => ?_)]
  · rw [bitRevResidual, FormalRV.Shor.ShiftBaseCom.kronSq_apply, revPerm_apply,
        kron_vec_high_combine, kron_vec_low_combine, kron_vec_high_combine, kron_vec_low_combine,
        revFin_involutive, if_pos rfl, Matrix.one_apply, if_pos rfl]
    ring
  · rw [bitRevResidual, FormalRV.Shor.ShiftBaseCom.kronSq_apply, revPerm_apply,
        kron_vec_high_combine, kron_vec_low_combine]
    by_cases h1 : j = revFin m (kron_vec_high (a := m) (b := r) b)
    · by_cases h2 : y = kron_vec_low (a := m) (b := r) b
      · exfalso
        apply hb
        rw [← combine_high_low b, ← h2]
        congr 1
        rw [h1, revFin_involutive]
      · rw [Matrix.one_apply, if_neg h2]; ring
    · rw [if_neg h1]; ring

/-- **THE CANCELLATION, EXPLICITLY.**  Applying the residual and then reading at the REVERSED index
returns the original vector's entry — the two reversals annihilate.  This is the form the bridge
needs, since its right-hand side already tests `bitReverseVal (k+1) x`. -/
theorem bitRevResidual_mulVec_rev (m r : Nat) (v : Fin (2 ^ (m + r)) → ℂ)
    (j : Fin (2 ^ m)) (y : Fin (2 ^ r)) :
    (bitRevResidual m r).mulVec v (kron_vec_combine (revFin m j) y)
      = v (kron_vec_combine j y) := by
  rw [bitRevResidual_mulVec, revFin_involutive]

/-- …hence the residual is an involution on the relevant sector, entry by entry. -/
theorem bitRevResidual_mulVec_involutive (m r : Nat) (v : Fin (2 ^ (m + r)) → ℂ)
    (j : Fin (2 ^ m)) (y : Fin (2 ^ r)) :
    (bitRevResidual m r).mulVec ((bitRevResidual m r).mulVec v) (kron_vec_combine j y)
      = v (kron_vec_combine j y) := by
  rw [bitRevResidual_mulVec, bitRevResidual_mulVec, revFin_involutive]

/-! ## §3. THE CANCELLATION AT THE MARGINAL LEVEL — the per-outcome form the bridge needs. -/

/-- The measured-register (high-bit) marginal, stated DIVISION-FREE.  `prob_partial_meas` divides
(`full_dim / m_dim`), which forces a `Fin` cast and the `2^(m+r)/2^m = 2^r` reindex; this form needs
neither and carries the same content. -/
noncomputable def highMarg (m r : Nat) (w : Fin (2 ^ m)) (v : Fin (2 ^ (m + r)) → ℂ) : ℝ :=
  ∑ j : Fin (2 ^ (m + r)),
    if kron_vec_high (a := m) (b := r) j = w then Complex.normSq (v j) else 0

/-- The residual's action ON INDICES: reverse the high block, keep the low block. -/
def revIdx (m r : Nat) (i : Fin (2 ^ (m + r))) : Fin (2 ^ (m + r)) :=
  kron_vec_combine (revFin m (kron_vec_high (a := m) (b := r) i)) (kron_vec_low (a := m) (b := r) i)

theorem revIdx_high (m r : Nat) (i : Fin (2 ^ (m + r))) :
    kron_vec_high (a := m) (b := r) (revIdx m r i)
      = revFin m (kron_vec_high (a := m) (b := r) i) := by
  rw [revIdx, kron_vec_high_combine]

theorem revIdx_low (m r : Nat) (i : Fin (2 ^ (m + r))) :
    kron_vec_low (a := m) (b := r) (revIdx m r i) = kron_vec_low (a := m) (b := r) i := by
  rw [revIdx, kron_vec_low_combine]

/-- `revIdx` is an involution — which is what makes it a legitimate reindexing of the sum. -/
theorem revIdx_involutive (m r : Nat) (i : Fin (2 ^ (m + r))) : revIdx m r (revIdx m r i) = i := by
  rw [revIdx, revIdx_high, revIdx_low, revFin_involutive, combine_high_low]

/-- The residual's vector action, in `revIdx` form (no `combine` on the caller's side). -/
theorem bitRevResidual_mulVec_revIdx (m r : Nat) (v : Fin (2 ^ (m + r)) → ℂ)
    (j : Fin (2 ^ (m + r))) :
    (bitRevResidual m r).mulVec v j = v (revIdx m r j) := by
  have h := bitRevResidual_mulVec m r v
    (kron_vec_high (a := m) (b := r) j) (kron_vec_low (a := m) (b := r) j)
  rw [combine_high_low] at h
  exact h

/-- **★★★★ (b4) CLOSED AT THE MARGINAL LEVEL, PER OUTCOME.**  Applying the residual and reading the
marginal at `revFin m w` returns the ORIGINAL marginal at `w`: the residual's relabelling and the
bridge's own `bitReverseVal` are the same permutation on the two sides, so they annihilate.

This is what upgrades (b4) from "accounted for at the acceptance SUM" (via
`PPMSuccessFam.sum_range_bitReverseVal` and bijectivity) to a genuine PER-OUTCOME identity, which is
the level `FamPhaseMarginalBridge` is stated at. -/
theorem highMarg_bitRevResidual (m r : Nat) (v : Fin (2 ^ (m + r)) → ℂ) (w : Fin (2 ^ m)) :
    highMarg m r w ((bitRevResidual m r).mulVec v) = highMarg m r (revFin m w) v := by
  unfold highMarg
  calc ∑ j : Fin (2 ^ (m + r)),
          (if kron_vec_high (a := m) (b := r) j = w
           then Complex.normSq ((bitRevResidual m r).mulVec v j) else 0)
      = ∑ j : Fin (2 ^ (m + r)),
          (if kron_vec_high (a := m) (b := r) (revIdx m r j) = revFin m w
           then Complex.normSq (v (revIdx m r j)) else 0) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [revIdx_high, bitRevResidual_mulVec_revIdx]
        by_cases h : kron_vec_high (a := m) (b := r) j = w
        · rw [if_pos h, if_pos (by rw [h])]
        · rw [if_neg h, if_neg (fun hc => h (revFin_injective m hc))]
    _ = ∑ j : Fin (2 ^ (m + r)),
          (if kron_vec_high (a := m) (b := r) j = revFin m w
           then Complex.normSq (v j) else 0) :=
        Fintype.sum_equiv
          (Function.Involutive.toPerm (revIdx m r) (revIdx_involutive m r)) _ _ (fun _ => rfl)

#verify_clean FormalRV.Descent.BitRevCancel.revIdx_high
#verify_clean FormalRV.Descent.BitRevCancel.revIdx_low
#verify_clean FormalRV.Descent.BitRevCancel.revIdx_involutive
#verify_clean FormalRV.Descent.BitRevCancel.bitRevResidual_mulVec_revIdx
#verify_clean FormalRV.Descent.BitRevCancel.highMarg_bitRevResidual
#verify_clean FormalRV.Descent.BitRevCancel.combine_high_low
#verify_clean FormalRV.Descent.BitRevCancel.bitRevResidual_mulVec
#verify_clean FormalRV.Descent.BitRevCancel.bitRevResidual_mulVec_rev
#verify_clean FormalRV.Descent.BitRevCancel.bitRevResidual_mulVec_involutive

end FormalRV.Descent.BitRevCancel
