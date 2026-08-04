/-
  FormalRV.Descent.PhaseMargExchange
  ──────────────────────────────────
  **THE CONVENTION RECONCILIATION: `phaseMarg` ↔ `highMarg` ↔ `prob_partial_meas`.**

  Three marginals appear in this development, in three different conventions, and reconciling them
  was the last structural obstacle to assembling `PPMSuccessFam.FamPhaseMarginalBridge`:

    | functional                              | reads the measured register from | lives on |
    |-----------------------------------------|----------------------------------|----------|
    | `PPMSuccess.phaseMarg m w v`            | the LOW `m` bits (`j % 2^m`)     | the bridge's LHS (rotation IR, LSB) |
    | `BitRevCancel.highMarg m r w v`         | the HIGH `m` bits (`kron_vec_high`) | (b4)'s cancellation |
    | `SQIRPort.prob_partial_meas`            | the HIGH bits (its own docstring) | the bridge's RHS (SQIR, MSB) |

  `BornBitRevCancel.prob_partial_meas_eq_highMarg` already joined the last two.  This file joins the
  first two, which is the genuinely non-obvious step: the LOW block of a `revPerm`-reversed index is
  the BIT-REVERSAL of the HIGH block, so the exchange is not a relabelling of *which* block but a
  reversal *within* it.

  The bit identity is the repo's own — `WidthTransport.bitReverseVal_mod_pow`:

      bitReverseVal (m + r) I % 2 ^ m = bitReverseVal m (I / 2 ^ r)

  which is exactly "low block of the reversal = reversal of the high block".  It was already proved,
  for the `denoteSeq` transport, and applies here unchanged.

  ## What this gives

      phaseMarg_revPerm : phaseMarg m w ((revPerm (m+r)).mulVec v) = highMarg m r (revFin m w) v

  So the bridge's LHS convention and the (b4)/Born convention are now connected, and the whole
  marginal chain is available:

      phaseMarg  --phaseMarg_revPerm-->  highMarg  --prob_partial_meas_eq_highMarg-->  prob_partial_meas

  with `BitRevCancel.highMarg_bitRevResidual` supplying the residual cancellation in the middle.

  ## Honest scope

  * These are CONVERSION lemmas.  They do not prove `FamPhaseMarginalBridge`; they remove the reason
    its two sides could not be compared.  The bridge remains a `def … : Prop`.
  * What is still missing for the bridge is the ASSEMBLY: chaining
    `FamWidthTransport.fam_stage_mulVec_sqir` (through `FamWidthBridge.transport_to_famWidth_clean`),
    this exchange, `BitRevCancel.highMarg_bitRevResidual`,
    `BornBitRevCancel.prob_partial_meas_eq_highMarg`, and
    `PPMBridgeResiduals.uc_eval_npar_H_eq_hLayerMat`, at the frame-correct input
    `FamInputStateRev.famInitStateRev`, into one equation.  Every link exists; the chain is not built.
  * `revPerm_mulVec` is stated here because the repo had no lemma for `revPerm` acting on a vector —
    grep-verified before writing.
  * No `sorry`, no `axiom`, no `native_decide`, no `by decide`.
-/
import FormalRV.Descent.BornBitRevCancel
import FormalRV.Descent.PPMSuccess
import FormalRV.Descent.FamInputStateRev
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.PhaseMargExchange

open FormalRV.Framework FormalRV.Descent
open FormalRV.Descent.Dictionary (revPerm revFin revPerm_apply revFin_involutive revFin_val)
open FormalRV.Descent.PPMSuccess (phaseMarg)
open FormalRV.Descent.FamInputStateRev (sum_comp_revFin)

/-! ## §1. `revPerm` acting on a vector. -/

/-- **`revPerm` reverses the index.**  The repo had no lemma for this (grep-verified). -/
theorem revPerm_mulVec (W : Nat) (v : Fin (2 ^ W) → ℂ) (i : Fin (2 ^ W)) :
    (revPerm W).mulVec v i = v (revFin W i) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single_of_mem (revFin W i) (Finset.mem_univ _) (fun b _ hb => ?_)]
  · rw [revPerm_apply, revFin_involutive, if_pos rfl]; ring
  · rw [revPerm_apply, if_neg (fun hc => hb (by rw [hc, revFin_involutive]))]; ring

/-! ## §2. The block identity: LOW block of a reversal = reversal of the HIGH block. -/

/-- The bridge between the two measured-register conventions, at the level of the index condition.
Rests on `WidthTransport.bitReverseVal_mod_pow`, which was proved for the `denoteSeq` transport and
applies here unchanged. -/
theorem revFin_mod_eq_iff (m r : Nat) (j : Fin (2 ^ (m + r))) (w : Fin (2 ^ m)) :
    ((revFin (m + r) j : Fin (2 ^ (m + r))) : Nat) % 2 ^ m = (w : Nat)
      ↔ kron_vec_high (a := m) (b := r) j = revFin m w := by
  rw [revFin_val, WidthTransport.bitReverseVal_mod_pow m r (j : Nat)]
  constructor
  · intro h
    have hrev : revFin m (kron_vec_high (a := m) (b := r) j) = w := by
      apply Fin.ext; rw [revFin_val]; exact h
    rw [← hrev, revFin_involutive]
  · intro h
    have hv : (j : Nat) / 2 ^ r = ((revFin m w : Fin (2 ^ m)) : Nat) := congrArg Fin.val h
    rw [hv]
    have h2 := congrArg Fin.val (revFin_involutive m w)
    simp only [revFin_val] at h2
    exact h2

/-! ## §3. THE EXCHANGE. -/

/-- **★★★★ THE LOW↔HIGH EXCHANGE.**  `phaseMarg` reads the LOW `m` bits; after `revPerm`
conjugation those are the BIT-REVERSAL of the HIGH block, which is what `highMarg` reads.

This connects the bridge's left-hand-side convention (rotation IR, LSB-first) to the convention
`BitRevCancel.highMarg_bitRevResidual` and `BornBitRevCancel.prob_partial_meas_eq_highMarg` are
stated in — the reconciliation that was blocking their composition. -/
theorem phaseMarg_revPerm (m r : Nat) (v : Fin (2 ^ (m + r)) → ℂ) (w : Fin (2 ^ m)) :
    phaseMarg m (w : Nat) ((revPerm (m + r)).mulVec v)
      = BitRevCancel.highMarg m r (revFin m w) v := by
  unfold phaseMarg BitRevCancel.highMarg
  calc ∑ j : Fin (2 ^ (m + r)),
          (if (j : Nat) % 2 ^ m = (w : Nat)
           then Complex.normSq ((revPerm (m + r)).mulVec v j) else 0)
      = ∑ j : Fin (2 ^ (m + r)),
          (if (j : Nat) % 2 ^ m = (w : Nat)
           then Complex.normSq (v (revFin (m + r) j)) else 0) :=
        Finset.sum_congr rfl (fun j _ => by rw [revPerm_mulVec])
    _ = ∑ j : Fin (2 ^ (m + r)),
          (if ((revFin (m + r) j : Fin (2 ^ (m + r))) : Nat) % 2 ^ m = (w : Nat)
           then Complex.normSq (v j) else 0) := by
        rw [← sum_comp_revFin (m + r) (fun j => if (j : Nat) % 2 ^ m = (w : Nat)
              then Complex.normSq (v (revFin (m + r) j)) else 0)]
        exact Finset.sum_congr rfl (fun j _ => by rw [revFin_involutive])
    _ = ∑ j : Fin (2 ^ (m + r)),
          (if kron_vec_high (a := m) (b := r) j = revFin m w then Complex.normSq (v j) else 0) :=
        Finset.sum_congr rfl (fun j _ => by
          by_cases h : kron_vec_high (a := m) (b := r) j = revFin m w
          · rw [if_pos h, if_pos ((revFin_mod_eq_iff m r j w).mpr h)]
          · rw [if_neg h, if_neg (fun hc => h ((revFin_mod_eq_iff m r j w).mp hc))])

/-- **★★★★ THE FULL MARGINAL CHAIN.**  `phaseMarg` of a `revPerm`-conjugated vector IS the SQIR Born
probability at the bit-reversed outcome.  This is the shape the bridge's two sides must be compared
in, and it now holds unconditionally. -/
theorem phaseMarg_revPerm_eq_prob_partial_meas (m r : Nat)
    (Θ : FormalRV.SQIRPort.QState (2 ^ (m + r))) (w : Fin (2 ^ m)) :
    phaseMarg m (w : Nat) ((revPerm (m + r)).mulVec (fun j => Θ j 0))
      = FormalRV.SQIRPort.prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ m)
            ((revFin m w : Fin (2 ^ m)) : Nat)) Θ := by
  rw [phaseMarg_revPerm, BornBitRevCancel.prob_partial_meas_eq_highMarg]

#verify_clean FormalRV.Descent.PhaseMargExchange.revPerm_mulVec
#verify_clean FormalRV.Descent.PhaseMargExchange.revFin_mod_eq_iff
#verify_clean FormalRV.Descent.PhaseMargExchange.phaseMarg_revPerm
#verify_clean FormalRV.Descent.PhaseMargExchange.phaseMarg_revPerm_eq_prob_partial_meas

end FormalRV.Descent.PhaseMargExchange
