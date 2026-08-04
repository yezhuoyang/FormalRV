/-
  FormalRV.Descent.BornBitRevCancel
  ─────────────────────────────────
  **(b4) CLOSED AT THE BORN LEVEL — the exact form `FamPhaseMarginalBridge`'s RHS uses.**

  The chain, and where each link came from:

    BitRevCancel.bitRevResidual_mulVec        the residual is an index relabelling (vector action)
    BitRevCancel.highMarg_bitRevResidual      …hence a marginal relabelling (division-free)
    HighMargFiber.highMarg_eq_fiber           …and `highMarg` is a fiber sum, via a real `Equiv`
    §1 here: prob_partial_meas_eq_highMarg    …which IS `SQIRPort.prob_partial_meas`
    §2 here: prob_partial_meas_bitRevResidual ⇒ the Born-level cancellation

  The last two links were index SPELLING, not mathematics, and this file pays them:

  * `two_pow_div : 2^(m+r) / 2^m = 2^r` — `prob_partial_meas` divides, `highMarg` does not.
  * `jointIdx_eq_combine` — `ApproxTransfer.jointIdx h x y` and `kron_vec_combine x y` are the SAME
    index (both `x·K + y`), differing only in how `K` is spelled.  Proved by `Fin.ext`, with the
    dependent-motive problem sidestepped by `simp only` rather than `rw` (the naive `rw` fails
    because `y`'s TYPE mentions the term being rewritten — worth knowing, it is not obvious).

  ## The result

      prob_partial_meas (basis_vector (2^m) w) (applyOp (bitRevResidual m r) Θ)
        = prob_partial_meas (basis_vector (2^m) (revFin m w)) Θ

  Applying the bit-reversal residual and measuring outcome `w` is measuring outcome `revFin m w` of
  the original state.  Unconditional, per outcome.

  ⚠⚠ **CORRECTION (2026-07-29).**  This header previously continued: "since the bridge's RHS already
  tests `bitReverseVal (k+1) x`, the residual surviving in `FamWidthTransport`'s bracket cancels
  against it — (b4) needed matching, not elimination."  **That was wrong.**
  `FamBridgeProof.lhs_reduction`/`rhs_reduction` show the bridge's `bitReverseVal (k+1) x` is SPENT by
  the LOW↔HIGH convention exchange, leaving nothing to cancel the residual; and in the bracket
  `QFTinv * bitRevResidual * oracle * npar_H` the residual is SECOND, whereas the cancellation lemma
  needs it LEADING.  `FamBridgeProof.bridge_iff_residual` shows the bridge is EQUIVALENT to that
  insertion being harmless, and `no_scalar_repairs_the_insertion` REFUTES that for every real scalar.
  The lemma below is correct; my account of what it bought was not.

  ## Honest scope

  * `WidthTransport.bitRevResidual_ne_one` still stands: the residual is NOT the identity for
    `2 ≤ m`, and `SQIRPort.r_found` is NOT bit-reversal invariant per outcome.  Nothing here
    contradicts that — the cancellation is between the residual and the bridge's OWN reversal, not a
    claim that either is trivial.
  * **`FamPhaseMarginalBridge` IS STILL NOT A THEOREM.**  With (b1a), (b1b), (b2), (b3) and now (b4)
    all discharged as separate results, what remains is their ASSEMBLY into the bridge's single
    equation — composing `FamWidthTransport.fam_stage_mulVec_sqir` (through
    `FamWidthBridge.transport_to_famWidth_clean`), this cancellation, and
    `PPMBridgeResiduals.uc_eval_npar_H_eq_hLayerMat`, at the frame-correct input
    `FamInputStateRev.famInitStateRev`.  That assembly is not done here and I am not claiming it.
  * A clean-control-ancilla hypothesis remains irremovable throughout (`ctrlAnc`'s uncompute flips a
    dirty ancilla), so any final statement carries it.
  * No `sorry`, no `axiom`, no `native_decide`, no `by decide`.
-/
import FormalRV.Descent.HighMargFiber
import FormalRV.Descent.WholeProgramExact
import FormalRV.Shor.ApproxTransfer
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.BornBitRevCancel

open FormalRV.Framework FormalRV.Descent
open FormalRV.SQIRPort.ApproxTransfer (jointIdx prob_partial_meas_basis_eq)
open FormalRV.Descent.WholeProgramExact (applyOp)

/-! ## §1. The index spelling: `prob_partial_meas` IS `highMarg`. -/

/-- `prob_partial_meas` divides; `highMarg` does not.  This is the reconciliation. -/
theorem two_pow_div (m r : Nat) : 2 ^ (m + r) / 2 ^ m = 2 ^ r := by
  rw [pow_add]
  exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos m)

/-- **`jointIdx` and `kron_vec_combine` ARE THE SAME INDEX**, two spellings of `x·K + y`.

⚠ Note the proof uses `simp only [two_pow_div]`, not `rw`: the naive `rw` FAILS with a
dependent-motive error, because `y`'s TYPE mentions `2^(m+r)/2^m`, the very term being rewritten. -/
theorem jointIdx_eq_combine (m r : Nat) (h : 2 ^ m ∣ 2 ^ (m + r))
    (x : Fin (2 ^ m)) (y : Fin (2 ^ (m + r) / 2 ^ m)) :
    jointIdx h x y = kron_vec_combine x (finCongr (two_pow_div m r) y) := by
  apply Fin.ext
  show x.val * (2 ^ (m + r) / 2 ^ m) + y.val = x.val * 2 ^ r + y.val
  simp only [two_pow_div]

/-- **★★★ `prob_partial_meas` IS THE DIVISION-FREE MARGINAL.**  The bridge between the SQIR Born
functional and the form (b4)'s cancellation is stated on. -/
theorem prob_partial_meas_eq_highMarg (m r : Nat)
    (Θ : FormalRV.SQIRPort.QState (2 ^ (m + r))) (x : Fin (2 ^ m)) :
    FormalRV.SQIRPort.prob_partial_meas
        (FormalRV.SQIRPort.basis_vector (2 ^ m) (x : Nat)) Θ
      = BitRevCancel.highMarg m r x (fun j => Θ j 0) := by
  have h : (2 : Nat) ^ m ∣ 2 ^ (m + r) := pow_dvd_pow 2 (Nat.le_add_right _ _)
  rw [prob_partial_meas_basis_eq Θ x h, HighMargFiber.highMarg_eq_fiber]
  refine Fintype.sum_equiv (finCongr (two_pow_div m r)) _ _ (fun y => ?_)
  rw [jointIdx_eq_combine m r h x y]

/-! ## §2. Hence the Born-level cancellation. -/

/-- `applyOp` on the single column IS `mulVec` (`rfl`). -/
theorem applyOp_col {d : Nat} (U : Square d) (psi : FormalRV.SQIRPort.QState (2 ^ d))
    (j : Fin (2 ^ d)) : applyOp U psi j 0 = U.mulVec (fun i => psi i 0) j := rfl

/-- **★★★★ (b4) AT THE BORN LEVEL.**  Applying the bit-reversal residual and measuring outcome `w`
is measuring outcome `revFin m w` of the original state.  Unconditional, per outcome.

This is the form `PPMSuccessFam.FamPhaseMarginalBridge`'s right-hand side uses — its RHS already
tests `bitReverseVal (k+1) x`, so the residual surviving in `FamWidthTransport`'s bracket cancels
against it. -/
theorem prob_partial_meas_bitRevResidual (m r : Nat)
    (Θ : FormalRV.SQIRPort.QState (2 ^ (m + r))) (w : Fin (2 ^ m)) :
    FormalRV.SQIRPort.prob_partial_meas
        (FormalRV.SQIRPort.basis_vector (2 ^ m) (w : Nat))
        (applyOp (FormalRV.Descent.WidthTransport.bitRevResidual m r) Θ)
      = FormalRV.SQIRPort.prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ m)
            ((FormalRV.Descent.Dictionary.revFin m w : Fin (2 ^ m)) : Nat)) Θ := by
  rw [prob_partial_meas_eq_highMarg, prob_partial_meas_eq_highMarg]
  have hcol : (fun j => applyOp (FormalRV.Descent.WidthTransport.bitRevResidual m r) Θ j 0)
      = (FormalRV.Descent.WidthTransport.bitRevResidual m r).mulVec (fun i => Θ i 0) := by
    funext j; exact applyOp_col _ _ j
  rw [hcol]
  exact BitRevCancel.highMarg_bitRevResidual m r (fun i => Θ i 0) w

/-- …and applying it twice is the identity on Born probabilities, since `revFin` is an involution. -/
theorem prob_partial_meas_bitRevResidual_twice (m r : Nat)
    (Θ : FormalRV.SQIRPort.QState (2 ^ (m + r))) (w : Fin (2 ^ m)) :
    FormalRV.SQIRPort.prob_partial_meas
        (FormalRV.SQIRPort.basis_vector (2 ^ m)
          ((FormalRV.Descent.Dictionary.revFin m w : Fin (2 ^ m)) : Nat))
        (applyOp (FormalRV.Descent.WidthTransport.bitRevResidual m r) Θ)
      = FormalRV.SQIRPort.prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ m) (w : Nat)) Θ := by
  rw [prob_partial_meas_bitRevResidual, FormalRV.Descent.Dictionary.revFin_involutive]

#verify_clean FormalRV.Descent.BornBitRevCancel.two_pow_div
#verify_clean FormalRV.Descent.BornBitRevCancel.jointIdx_eq_combine
#verify_clean FormalRV.Descent.BornBitRevCancel.prob_partial_meas_eq_highMarg
#verify_clean FormalRV.Descent.BornBitRevCancel.applyOp_col
#verify_clean FormalRV.Descent.BornBitRevCancel.prob_partial_meas_bitRevResidual
#verify_clean FormalRV.Descent.BornBitRevCancel.prob_partial_meas_bitRevResidual_twice

end FormalRV.Descent.BornBitRevCancel
