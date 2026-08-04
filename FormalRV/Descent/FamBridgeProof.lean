/-
  FormalRV.Descent.FamBridgeProof
  ───────────────────────────────
  **THE ASSEMBLY OF `PPMSuccessFam.FamPhaseMarginalBridge` — AND WHAT IT FOUND.**

  The task was to chain `FamWidthTransport.fam_stage_mulVec_sqir`,
  `KronRebracket`'s re-bracketing, `PhaseMargExchange.phaseMarg_revPerm`,
  `BitRevCancel.highMarg_bitRevResidual`, `BornBitRevCancel.prob_partial_meas_eq_highMarg` and
  `PPMBridgeResiduals.uc_eval_npar_H_eq_hLayerMat` into ONE equation and so turn the bridge into a
  theorem.  **The chain assembles.  The bridge does not follow, and the reason is not proof debt —
  it is a defect in the compiled program.**

  ## ANSWER, UP FRONT

  * `FamPhaseMarginalBridge` is **NOT** a theorem here.  What IS a theorem is §6's
    `bridge_iff_residual`: at the frame-correct input `FamInputStateRev.famInitStateRev`, the bridge
    is **logically EQUIVALENT** to one explicit per-outcome marginal identity,
    `SwapCascadeResidual` — every width, frame, padding, input, low↔high-convention and Born step is
    discharged, in both directions.
  * `SwapCascadeResidual` says: *inserting `WidthTransport.bitRevResidual (k+1) (bits+anc)` between
    the inverse-QFT factor and the oracle stage does not change the phase-register Born marginal.*
    §3 proves that insertion is EXACTLY the difference between the compiled bracket and the verified
    `WholeProgramExact.shorProgramOp` operator (`famBracket_eq_verifiedOp_iff_insert`,
    `famBracket_eq_verifiedOp_of_residual_one`), and `WidthTransport.bitRevResidual_ne_one` proves
    the inserted factor is not the identity for `2 ≤ k+1`.
  * §7 refutes the residual's SHAPE in exact arithmetic, in the smallest model,
    **scalar-independently**: at `m = 2`, outcome `0` pins the prefactor to `1` (both marginals are
    `4` there), and outcome `1` then demands `2 = 0`, because the 2-bit inverse QFT sends the
    period-2 comb to amplitude `0` while sending its bit-reversal to `1 - I`.  No prefactor,
    however chosen, can repair a per-outcome mismatch that turns a zero into a non-zero.
  * Therefore `famSuccessProb_ge_kappa` is **NOT** unconditional, and §8's
    `famSuccessProb_ge_kappa_at_famInitStateRev` — the conditional capstone with the residual named,
    which is the strongest honest form of the requested endpoint — is expected to be **VACUOUS**.
    ⚠ Read §8's warning before citing it.  The fix is in the PROGRAM, not the proof.

  ## WHAT THE DEFECT IS, PRECISELY

  `ExactQFTInPPM.uc_eval_QFTinv_eq_exactIQFT` reads
  `uc_eval (QFTinv m) = c • (revPerm m * denoteSeq m (exactIQFTRots m))` — with **ONE** `revPerm`,
  not the two a pure MSB/LSB frame conversion would carry.  `WidthTransport`'s own header records
  why: that single factor "absorbed the circuit's own `bit_reversal_swaps m`".  So the rotation list
  `exactIQFTRots` is the SWAP-FREE inverse QFT, and the compiled family program's QFT stage is the
  swap-free network while the verified `QPE_var_lsb` runs the full `QFTinv`, swaps included.  Both
  sides use the SAME oracle stage (`WholeProgramExact.shorOracleStage`, with its `revIndex m i =
  m-1-i` ordering) — `FamWidthTransport` §7 proves that.  A swap-free QFT paired with the ordering
  that the full QFT requires is off by exactly one bit-reversal of the phase register, applied on the
  INPUT side of the QFT, which no relabelling of the OUTCOME can absorb.

  ⚠ This is the point at which `BitRevCancel`'s and `BornBitRevCancel`'s headers are **too
  optimistic**.  They say (b4) "cancels against the bridge's own `bitReverseVal`".  It does not: the
  bridge's `bitReverseVal (k+1) x` is consumed by the LOW↔HIGH convention exchange
  (`PhaseMargExchange.phaseMarg_revPerm` reads the low `m` bits, `prob_partial_meas` the high ones) —
  §4 and §5 here are exactly those two steps and both are the repo's own proved lemmas, so the
  accounting is forced.  Nothing is left over to cancel the residual, and the residual then sits
  SECOND in the bracket (`QFTinv * bitRevResidual * oracle * npar_H`), where
  `BitRevCancel.highMarg_bitRevResidual` — which needs it LEADING — cannot reach it.  That is
  `KronRebracket`'s own caveat 1, and it is not a technicality: it is where the defect lives.

  ## EVIDENCE FOR FALSITY, AND ITS LIMITS — stated as evidence, not as proof

  * **Machine-checked (§7).**  The residual's shape fails in exact arithmetic at `m = 2`,
    scalar-independently.  This refutes the residual as a general identity of that shape.  It does
    **not** prove `SwapCascadeResidual k bits N a ainv` false at the repo's parameters — the real
    objects cannot be evaluated (`famWidth 7 5 15 2 8` overflows the elaborator).
  * **Measured OUTSIDE Lean, reported as such.**  Simulating the reduced form
    (`F·B·O·H·u` versus `F·O·H·u`, `F` the exact inverse QFT, `B` the phase-register bit reversal,
    `O` the controlled powers of `a`) at `(m,N,a)` = (4,15,7), (6,15,7), (8,15,7), (10,15,7),
    (8,21,2): the verified operator puts mass 1.0000, 1.0000, 1.0000, 1.0000, 0.3334 on the
    order-finding peaks, the compiled one 0.2500, 0.2500, 0.2500, 0.2500, 0.1667, with
    `max |ΔP| = 0.25, 0.25, 0.25, 0.25, 0.17`.  The compiled distribution has mass where the
    verified one has an exact zero and vice versa.  ⚠ This is a numerical simulation, NOT a Lean
    proof, and it is a model of the reduced form, not of the repo's objects.

  ## HONEST SCOPE

  * Nothing here proves the bridge, and nothing here proves it false.  §6 is an EQUIVALENCE; §7
    refutes the residual's shape; the two together are why I say the bridge is expected to be false
    and must not be advertised as closable.
  * The clean-control-ancilla hypothesis is IRREMOVABLE and is discharged here only because
    `FamInputStateRev.famInitStateRev_clean` supplies it for this particular input.  A bridge for an
    arbitrary `ψ` would still carry it.
  * §1/§2 are general and reusable: padding a narrow operator by `1_s` is inert for the phase
    marginal, and the frame reversal of a low-block-supported bit-reversed state IS the padded narrow
    state.  These are the two rungs the assembly needed and the repo did not have (grep-verified: no
    `padVec`, no `bitReverseVal_zero`, no `bitReverseVal_lt_iff_low_zero`).
  * No `sorry`, no `axiom`, no `native_decide`, no `by decide` in any parameter-binding theorem.
-/
import FormalRV.Descent.KronRebracket
import FormalRV.Descent.FamWidthBridge
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1000000

namespace FormalRV.Descent.FamBridgeProof

open FormalRV.Framework FormalRV.PauliRotation FormalRV.BQAlgo FormalRV.Descent
open FormalRV.Descent.RotN (denoteSeq)
open FormalRV.Descent.ExactQFTInPPM (exactIQFTRots exactIQFTPhase)
open FormalRV.Descent.Dictionary (revPerm revFin revFin_val)
open FormalRV.Descent.WidthTransport (bitRevResidual bitReverseVal_mod_pow bitReverseVal_div_pow)
open FormalRV.Descent.FamWidthTransport (famAnc stageScalar CleanAncSupported)
open FormalRV.Descent.PPMSuccessFam (famWidth famOracleGate)
open FormalRV.Descent.PPMSuccess (phaseMarg)
open FormalRV.Descent.BitRevCancel (highMarg)
open FormalRV.Descent.KronRebracket (wcast scast)
open FormalRV.Shor.ShiftBaseCom (kronSq kronSq_apply)

/-! ## §1. PADDING BY `1_s` IS INERT FOR THE PHASE MARGINAL.

The bracket `FamWidthTransport.fam_stage_mulVec_sqir` delivers is `kronSq M (1 : Square s)` with
`M` the narrow (verified-register) operator and `s = famAnc …` the `ctrlAnc` block.  §1 says the
`ctrlAnc` block contributes nothing once the input is zero on it: the padded operator preserves the
padded form, and the padded form has the same high-block marginal as the narrow one.

`kronSq`'s FIRST factor is the HIGH block (`ShiftBaseCom.kronSq_apply`), so `1_s` sits on the LOW
`s` bits and "clean ancilla" means the low block is `0`. -/

/-- **The padded vector**: a narrow vector on the high `V` bits, zero unless the low `s` bits vanish.
This is `kron_vec u e₀` written as a function so it composes with `Matrix.mulVec`. -/
noncomputable def padVec (V s : Nat) (u : Fin (2 ^ V) → ℂ) : Fin (2 ^ (V + s)) → ℂ :=
  fun i => if (kron_vec_low (a := V) (b := s) i : Nat) = 0
           then u (kron_vec_high (a := V) (b := s) i) else 0

theorem padVec_combine (V s : Nat) (u : Fin (2 ^ V) → ℂ) (p : Fin (2 ^ V)) (q : Fin (2 ^ s)) :
    padVec V s u (kron_vec_combine p q) = if (q : Nat) = 0 then u p else 0 := by
  rw [padVec]; simp only [kron_vec_high_combine, kron_vec_low_combine]

/-- **★★ THE PADDED OPERATOR PRESERVES THE PADDED FORM.**  `kronSq M 1_s` acting on `padVec u` is
`padVec (M u)` — the `ctrlAnc` block never mixes into the narrow register. -/
theorem padVec_mulVec (V s : Nat) (M : Square V) (u : Fin (2 ^ V) → ℂ) :
    (kronSq M (1 : Square s)).mulVec (padVec V s u) = padVec V s (M.mulVec u) := by
  funext i
  have hq : ∀ p : Fin (2 ^ V), (∑ q : Fin (2 ^ s),
      kronSq M (1 : Square s) i (kron_vec_combine p q) * padVec V s u (kron_vec_combine p q))
      = M (kron_vec_high (a := V) (b := s) i) p
          * padVec V s u (kron_vec_combine p (kron_vec_low (a := V) (b := s) i)) := by
    intro p
    refine (Finset.sum_eq_single_of_mem (kron_vec_low (a := V) (b := s) i) (Finset.mem_univ _)
      (fun b _ hb => ?_)).trans ?_
    · rw [kronSq_apply, kron_vec_high_combine, kron_vec_low_combine, Matrix.one_apply,
          if_neg (fun hc => hb hc.symm)]
      ring
    · rw [kronSq_apply, kron_vec_high_combine, kron_vec_low_combine, Matrix.one_apply,
          if_pos rfl, mul_one]
  show ∑ j, kronSq M (1 : Square s) i j * padVec V s u j = _
  calc ∑ j, kronSq M (1 : Square s) i j * padVec V s u j
      = ∑ p : Fin (2 ^ V) × Fin (2 ^ s),
          kronSq M (1 : Square s) i (kron_vec_combine p.1 p.2)
            * padVec V s u (kron_vec_combine p.1 p.2) :=
        (Fintype.sum_equiv (kronEquiv V s) _ _ (fun _ => rfl)).symm
    _ = ∑ p : Fin (2 ^ V), ∑ q : Fin (2 ^ s),
          kronSq M (1 : Square s) i (kron_vec_combine p q)
            * padVec V s u (kron_vec_combine p q) := Fintype.sum_prod_type _
    _ = ∑ p : Fin (2 ^ V), M (kron_vec_high (a := V) (b := s) i) p
          * padVec V s u (kron_vec_combine p (kron_vec_low (a := V) (b := s) i)) :=
        Finset.sum_congr rfl (fun p _ => hq p)
    _ = padVec V s (M.mulVec u) i := by
        by_cases h : (kron_vec_low (a := V) (b := s) i : Nat) = 0
        · rw [padVec, if_pos h]
          exact (Finset.sum_congr rfl (fun p _ => by rw [padVec_combine, if_pos h])).trans rfl
        · rw [padVec, if_neg h]
          exact (Finset.sum_congr rfl (fun p _ => by
            rw [padVec_combine, if_neg h, mul_zero])).trans Finset.sum_const_zero

/-- The padded vector at the RE-BRACKETED width `m + (r + s)`, which is where the marginal lives.
`wcast` is value-preserving (`KronRebracket.wcast_symm_val`), so this is the same function. -/
noncomputable def padAt (m r s : Nat) (u : Fin (2 ^ (m + r)) → ℂ) :
    Fin (2 ^ (m + (r + s))) → ℂ :=
  fun i => padVec (m + r) s u ((wcast (Nat.add_assoc m r s)).symm i)

/-- …and the re-bracketed padded operator still preserves it. -/
theorem scast_kronSq_pad_mulVec (m r s : Nat) (M : Square (m + r)) (u : Fin (2 ^ (m + r)) → ℂ) :
    (scast (Nat.add_assoc m r s) (kronSq M (1 : Square s))).mulVec (padAt m r s u)
      = padAt m r s (M.mulVec u) := by
  funext i
  show (scast (Nat.add_assoc m r s) (kronSq M (1 : Square s))).mulVec
        (fun j => padVec (m + r) s u ((wcast (Nat.add_assoc m r s)).symm j)) i
      = padVec (m + r) s (M.mulVec u) ((wcast (Nat.add_assoc m r s)).symm i)
  rw [KronRebracket.scast_mulVec, padVec_mulVec]

/-- A scalar factors out of the marginal as its squared modulus. -/
theorem highMarg_smul (m r : Nat) (c : ℂ) (v : Fin (2 ^ (m + r)) → ℂ) (y : Fin (2 ^ m)) :
    highMarg m r y (c • v) = Complex.normSq c * highMarg m r y v := by
  unfold highMarg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : kron_vec_high (a := m) (b := r) j = y
  · rw [if_pos h, if_pos h]
    show Complex.normSq (c * v j) = _
    rw [Complex.normSq_mul]
  · rw [if_neg h, if_neg h, mul_zero]

/-- **★★★ THE `ctrlAnc` BLOCK IS INVISIBLE TO THE PHASE MARGINAL.**  The high-`m`-bit marginal at the
fused split `m | (r+s)` of a padded vector IS the narrow marginal at `m | r`.  This is what lets the
bridge's right-hand side live at the verified register while its left-hand side lives at
`famWidth`. -/
theorem highMarg_padAt (m r s : Nat) (u : Fin (2 ^ (m + r)) → ℂ) (y : Fin (2 ^ m)) :
    highMarg m (r + s) y (padAt m r s u) = highMarg m r y u := by
  unfold highMarg
  calc ∑ i : Fin (2 ^ (m + (r + s))),
          (if kron_vec_high (a := m) (b := r + s) i = y
           then Complex.normSq (padAt m r s u i) else 0)
      = ∑ i' : Fin (2 ^ (m + r + s)),
          (if kron_vec_high (a := m) (b := r + s) (wcast (Nat.add_assoc m r s) i') = y
           then Complex.normSq (padVec (m + r) s u i') else 0) :=
        (Fintype.sum_equiv (wcast (Nat.add_assoc m r s)) _ _ (fun _ => rfl)).symm
    _ = ∑ i' : Fin (2 ^ (m + r + s)),
          (if kron_vec_high (a := m) (b := r) (kron_vec_high (a := m + r) (b := s) i') = y
           then Complex.normSq (padVec (m + r) s u i') else 0) :=
        Finset.sum_congr rfl (fun i' _ => by rw [KronRebracket.high_block_pad_right])
    _ = ∑ p : Fin (2 ^ (m + r)) × Fin (2 ^ s),
          (if kron_vec_high (a := m) (b := r) p.1 = y
           then Complex.normSq (padVec (m + r) s u (kron_vec_combine p.1 p.2)) else 0) :=
        (Fintype.sum_equiv (kronEquiv (m + r) s) _ _ (fun p => by
          rw [show ((kronEquiv (m + r) s) p : Fin (2 ^ (m + r + s)))
                = kron_vec_combine p.1 p.2 from rfl, kron_vec_high_combine])).symm
    _ = ∑ p : Fin (2 ^ (m + r)), ∑ q : Fin (2 ^ s),
          (if kron_vec_high (a := m) (b := r) p = y
           then Complex.normSq (padVec (m + r) s u (kron_vec_combine p q)) else 0) :=
        Fintype.sum_prod_type _
    _ = ∑ p : Fin (2 ^ (m + r)),
          (if kron_vec_high (a := m) (b := r) p = y then Complex.normSq (u p) else 0) :=
        Finset.sum_congr rfl (fun p _ => by
          refine (Finset.sum_eq_single_of_mem (⟨0, Nat.two_pow_pos s⟩ : Fin (2 ^ s))
            (Finset.mem_univ _) (fun b _ hb => ?_)).trans ?_
          · rw [padVec_combine, if_neg (fun hc => hb (Fin.ext hc))]
            simp
          · rw [padVec_combine, if_pos rfl])

/-! ## §2. THE FRAME REVERSAL OF THE FRAME-CORRECT INPUT IS THE PADDED SQIR STATE.

`FamInputStateRev`'s whole point is that its state's `revPerm`-transported narrow block is
`Shor_initial_state`.  §2 proves exactly that, in the form the assembly consumes: the frame reversal
of a state supported on `[0, 2^A)` and read through `revFin A` IS `padVec A s`.

The three `Nat` bit facts it rests on are new (grep-verified absent); they are the `A | s` companions
of `WidthTransport.bitReverseVal_mod_pow` / `bitReverseVal_div_pow`. -/

/-- Reversing the all-zero word gives zero. -/
theorem bitReverseVal_zero (n : Nat) : bitReverseVal n 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < n
  · rw [bitReverseVal_testBit n 0 t ht]; simp
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitReverseVal_lt n 0)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp

theorem bitReverseVal_eq_zero_iff (s w : Nat) (hw : w < 2 ^ s) :
    bitReverseVal s w = 0 ↔ w = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, bitReverseVal_zero]⟩
  rw [← bitReverseVal_involutive s w hw, h, bitReverseVal_zero]

/-- **The support test, transported.**  A reversed word lies in the low block exactly when the
original's low `s` bits vanish — i.e. "clean `ctrlAnc`" on one side of the frame is "supported on the
verified register" on the other. -/
theorem bitReverseVal_lt_iff_low_zero (A s v : Nat) :
    bitReverseVal (A + s) v < 2 ^ A ↔ v % 2 ^ s = 0 := by
  have hd := bitReverseVal_div_pow A s v
  have hdm := Nat.div_add_mod (bitReverseVal (A + s) v) (2 ^ A)
  have hmlt : bitReverseVal (A + s) v % 2 ^ A < 2 ^ A := Nat.mod_lt _ (Nat.two_pow_pos A)
  have hiff := bitReverseVal_eq_zero_iff s (v % 2 ^ s) (Nat.mod_lt _ (Nat.two_pow_pos s))
  refine ⟨fun hlt => hiff.mp (by rw [← hd]; exact Nat.div_eq_of_lt hlt), fun h => ?_⟩
  rw [hiff.mpr h] at hd
  rw [hd, Nat.mul_zero, Nat.zero_add] at hdm
  omega

/-- …and on that sector the wide reversal IS the narrow reversal of the high block. -/
theorem bitReverseVal_of_low_zero (A s v : Nat) (h : v % 2 ^ s = 0) :
    bitReverseVal (A + s) v = bitReverseVal A (v / 2 ^ s) := by
  have hd := bitReverseVal_div_pow A s v
  have hm := bitReverseVal_mod_pow A s v
  have hdm := Nat.div_add_mod (bitReverseVal (A + s) v) (2 ^ A)
  rw [h, bitReverseVal_zero] at hd
  rw [hd, Nat.mul_zero, Nat.zero_add] at hdm
  omega

/-- **★★★ (b3), THE FRAME HALF.**  The frame reversal of `FamInputStateRev`'s state shape IS the
padded narrow state.  The two bit reversals annihilate on the support, which is why
`FamInputStateRev` (and not `FamInputState`) is the composable representative. -/
theorem revPerm_mulVec_eq_padVec (A s : Nat) (u : Fin (2 ^ A) → ℂ)
    (ψ : Fin (2 ^ (A + s)) → ℂ)
    (hψ : ∀ i : Fin (2 ^ (A + s)), ψ i
            = if h : (i : Nat) < 2 ^ A then u (revFin A ⟨(i : Nat), h⟩) else 0) :
    (revPerm (A + s)).mulVec ψ = padVec A s u := by
  funext i
  rw [PhaseMargExchange.revPerm_mulVec, hψ, padVec]
  by_cases hlo : ((kron_vec_low (a := A) (b := s) i : Fin (2 ^ s)) : Nat) = 0
  · have hlo' : (i : Nat) % 2 ^ s = 0 := hlo
    have hlt : ((revFin (A + s) i : Fin (2 ^ (A + s))) : Nat) < 2 ^ A := by
      rw [revFin_val]; exact (bitReverseVal_lt_iff_low_zero A s _).mpr hlo'
    rw [dif_pos hlt, if_pos hlo]
    congr 1
    apply Fin.ext
    rw [revFin_val]
    show bitReverseVal A ((revFin (A + s) i : Fin (2 ^ (A + s))) : Nat) = (i : Nat) / 2 ^ s
    rw [revFin_val, bitReverseVal_of_low_zero A s _ hlo',
        bitReverseVal_involutive A _ (Nat.div_lt_of_lt_mul (by
          rw [← pow_add, Nat.add_comm s A]; exact i.isLt))]
  · have hlo' : (i : Nat) % 2 ^ s ≠ 0 := hlo
    have hnlt : ¬ ((revFin (A + s) i : Fin (2 ^ (A + s))) : Nat) < 2 ^ A := by
      rw [revFin_val]; exact fun hc => hlo' ((bitReverseVal_lt_iff_low_zero A s _).mp hc)
    rw [dif_neg hnlt, if_neg hlo]

/-- The same at a width that is only PROPOSITIONALLY `A + s` — the shape the re-bracketed chain
needs.  `subst` retypes the bound vector, which a `rw` cannot (the idiom of
`FamWidthBridge.transport_to_famWidth`). -/
theorem revPerm_mulVec_eq_padVec_at (V A s : Nat) (hV : V = A + s) (u : Fin (2 ^ A) → ℂ)
    (ψ : Fin (2 ^ V) → ℂ)
    (hψ : ∀ i : Fin (2 ^ V), ψ i
            = if h : (i : Nat) < 2 ^ A then u (revFin A ⟨(i : Nat), h⟩) else 0)
    (i : Fin (2 ^ V)) (j : Fin (2 ^ (A + s))) (hij : (i : Nat) = (j : Nat)) :
    (revPerm V).mulVec ψ i = padVec A s u j := by
  subst hV
  have hE : i = j := Fin.ext hij
  subst hE
  exact congrFun (revPerm_mulVec_eq_padVec A s u ψ hψ) i

/-! ## §3. ★★★★★ THE DIAGNOSIS: THE COMPILED BRACKET IS THE VERIFIED OPERATOR WITH ONE
`bitRevResidual` INSERTED.

Both objects are named so the difference can be stated as a theorem rather than as prose. -/

/-- **THE COMPILED BRACKET.**  Verbatim the narrow factor `FamWidthTransport.fam_stage_conj_sqir`
produces for the compiled family program's stage. -/
noncomputable def famBracket (k bits N a ainv : Nat) :
    Square ((k + 1) + (bits + sqir_modmult_rev_anc bits)) :=
  (uc_eval (BaseUCom.QFTinv (k + 1)
      : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits))))
    * bitRevResidual (k + 1) (bits + sqir_modmult_rev_anc bits)
    * (uc_eval (FormalRV.Descent.WholeProgramExact.shorOracleStage (k + 1)
          (bits + sqir_modmult_rev_anc bits)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)))
    * (uc_eval (BaseUCom.npar_H (k + 1)
        : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits))))

theorem famBracket_def (k bits N a ainv : Nat) :
    famBracket k bits N a ainv
      = (uc_eval (BaseUCom.QFTinv (k + 1)
          : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits))))
        * bitRevResidual (k + 1) (bits + sqir_modmult_rev_anc bits)
        * (uc_eval (FormalRV.Descent.WholeProgramExact.shorOracleStage (k + 1)
              (bits + sqir_modmult_rev_anc bits)
              (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)))
        * (uc_eval (BaseUCom.npar_H (k + 1)
            : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits)))) := rfl

/-- **THE VERIFIED OPERATOR.**  Verbatim the operator
`PPMSuccessFam.FamPhaseMarginalBridge`'s right-hand side feeds to
`WholeProgramExact.finalStateOfOp`. -/
noncomputable def verifiedOp (k bits N a ainv : Nat) :
    Square ((k + 1) + (bits + sqir_modmult_rev_anc bits)) :=
  FormalRV.Descent.WholeProgramExact.shorProgramOp (k + 1)
    (bits + sqir_modmult_rev_anc bits)
    (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
    (((Real.sqrt 2 / 2 : ℂ) ^ (k + 1) / exactIQFTPhase (k + 1))
      • (revPerm (k + 1) * denoteSeq (k + 1) (exactIQFTRots (k + 1))))

/-- **The verified operator is `QFTinv · oracle · npar_H`** at the full register — the exact QFT
stage IS the shipped circuit's, by `WholeProgramExact.uc_eval_QFTinv_eq_exactIQFTStage`. -/
theorem verifiedOp_eq (k bits N a ainv : Nat) :
    verifiedOp k bits N a ainv
      = (uc_eval (BaseUCom.QFTinv (k + 1)
            : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits))))
        * (uc_eval (FormalRV.Descent.WholeProgramExact.shorOracleStage (k + 1)
              (bits + sqir_modmult_rev_anc bits)
              (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)))
        * (uc_eval (BaseUCom.npar_H (k + 1)
            : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits)))) := by
  rw [verifiedOp, FormalRV.Descent.WholeProgramExact.shorProgramOp,
      FormalRV.Descent.WholeProgramExact.uc_eval_QFTinv_eq_exactIQFTStage (k + 1)
        (bits + sqir_modmult_rev_anc bits) (Nat.succ_pos k),
      FormalRV.Descent.WholeProgramExact.exactIQFTStage]

/-- **★★★★★ THE DEFECT, LOCALISED.**  The compiled bracket is the verified operator with
`bitRevResidual (k+1) (bits+anc)` inserted between the inverse-QFT factor and the oracle stage —
nothing else differs: same `QFTinv`, same `shorOracleStage`, same `npar_H`, same scalars. -/
theorem famBracket_eq_verifiedOp_iff_insert (k bits N a ainv : Nat) :
    famBracket k bits N a ainv
      = (uc_eval (BaseUCom.QFTinv (k + 1)
            : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits))))
        * bitRevResidual (k + 1) (bits + sqir_modmult_rev_anc bits)
        * ((uc_eval (FormalRV.Descent.WholeProgramExact.shorOracleStage (k + 1)
              (bits + sqir_modmult_rev_anc bits)
              (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)))
          * (uc_eval (BaseUCom.npar_H (k + 1)
              : BaseUCom ((k + 1) + (bits + sqir_modmult_rev_anc bits))))) := by
  rw [famBracket_def, Matrix.mul_assoc]

/-- …and the insertion is the ONLY difference: were the residual the identity, the two operators
would be equal.  `WidthTransport.bitRevResidual_ne_one` proves the antecedent FALSE for `2 ≤ k+1`,
so this is a sharp statement of the gap, not a discharge of it. -/
theorem famBracket_eq_verifiedOp_of_residual_one (k bits N a ainv : Nat)
    (h : bitRevResidual (k + 1) (bits + sqir_modmult_rev_anc bits)
          = (1 : Square ((k + 1) + (bits + sqir_modmult_rev_anc bits)))) :
    famBracket k bits N a ainv = verifiedOp k bits N a ainv := by
  rw [verifiedOp_eq, famBracket_def, h, Matrix.mul_one]

/-- **THE ANTECEDENT IS FALSE.**  On the record, at the bridge's own widths. -/
theorem residual_ne_one (k bits : Nat) (hk : 1 ≤ k) :
    bitRevResidual (k + 1) (bits + sqir_modmult_rev_anc bits)
      ≠ (1 : Square ((k + 1) + (bits + sqir_modmult_rev_anc bits))) :=
  FormalRV.Descent.WidthTransport.bitRevResidual_ne_one (k + 1)
    (bits + sqir_modmult_rev_anc bits) (by omega)

/-! ## §4. THE BRIDGE'S LEFT-HAND SIDE, FULLY REDUCED.

Width transport (`FamWidthBridge.transport_to_famWidth_clean`) → the stage identity
(`FamWidthTransport.fam_stage_mulVec_sqir`, which already contains (b1a), (b1b) and (b2)) →
re-bracketing (`KronRebracket.phaseMarg_revPerm_resplit`, which contains the LOW↔HIGH exchange
`PhaseMargExchange.phaseMarg_revPerm`) → §2's input identification → §1's padding.

⚠ Note where the bridge's `bitReverseVal` goes: it is consumed HERE, by the convention exchange
(`revFin (k+1) w` on the right-hand side below).  It is therefore NOT available to cancel the
`bitRevResidual` sitting inside `famBracket`. -/

/-- **★★★★ THE LEFT-HAND SIDE IS THE COMPILED BRACKET'S BORN MARGINAL.**  At the frame-correct
input, the bridge's literal left-hand-side marginal at outcome `w` equals
`normSq (stageScalar (k+1))` times the narrow marginal, at the bit-reversed outcome, of the compiled
bracket applied to the SQIR initial state.

Every width, frame and padding step is discharged; the clean-ancilla side condition is discharged by
`FamInputStateRev.famInitStateRev_clean` for this input. -/
theorem lhs_reduction (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (w : Fin (2 ^ (k + 1))) :
    phaseMarg (k + 1) (w : Nat)
        ((denoteSeq (famWidth k bits N a ainv) (exactIQFTRots (k + 1))
            * applyMat (famWidth k bits N a ainv) (famOracleGate k bits N a ainv)
            * hLayerMat (famWidth k bits N a ainv) (k + 1)).mulVec
          (FamInputStateRev.famInitStateRev k bits N a ainv))
      = Complex.normSq (stageScalar (k + 1))
        * highMarg (k + 1) (bits + sqir_modmult_rev_anc bits) (revFin (k + 1) w)
            ((famBracket k bits N a ainv).mulVec
              (FamInputState.shorInitReal k bits)) := by
  have hclean : CleanAncSupported (FormalRV.Descent.RealOracleInstance.realWidth k bits)
      (FamInputStateRev.famInitStateRev k bits N a ainv) := by
    intro y q hq hqt
    by_contra hne
    rw [FamInputStateRev.famInitStateRev_clean k bits N a ainv y hne q hq] at hqt
    exact Bool.noConfusion hqt
  refine FamWidthBridge.transport_to_famWidth_clean
    (P := fun W ψ =>
      (∀ i : Fin (2 ^ W), ψ i = FamInputStateRev.famInitAtRev k bits (i : Nat)) →
      phaseMarg (k + 1) (w : Nat)
          ((denoteSeq W (exactIQFTRots (k + 1))
            * applyMat W (famOracleGate k bits N a ainv)
            * hLayerMat W (k + 1)).mulVec ψ)
        = Complex.normSq (stageScalar (k + 1))
          * highMarg (k + 1) (bits + sqir_modmult_rev_anc bits) (revFin (k + 1) w)
              ((famBracket k bits N a ainv).mulVec (FamInputState.shorInitReal k bits)))
    k bits N a ainv _ hclean ?_ (fun _ => rfl)
  intro ψ hcl hval
  rw [FamWidthTransport.fam_stage_mulVec_sqir k bits N a ainv hbits hN_pos hN hN2 ψ hcl,
      ← famBracket_def, Matrix.mul_assoc,
      KronRebracket.phaseMarg_revPerm_resplit (k + 1) (bits + sqir_modmult_rev_anc bits)
        (famAnc k bits N a ainv) _ ψ w,
      KronRebracket.scast_mul, KronRebracket.scast_smul, KronRebracket.scast_revPerm,
      ← Matrix.mulVec_mulVec]
  have hpad : (revPerm ((k + 1)
        + ((bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv))).mulVec
      (fun j => ψ ((wcast (Nat.add_assoc (k + 1) (bits + sqir_modmult_rev_anc bits)
          (famAnc k bits N a ainv))).symm j))
      = padAt (k + 1) (bits + sqir_modmult_rev_anc bits) (famAnc k bits N a ainv)
          (FamInputState.shorInitReal k bits) := by
    funext i
    refine revPerm_mulVec_eq_padVec_at _ _ _
      (Nat.add_assoc (k + 1) (bits + sqir_modmult_rev_anc bits)
        (famAnc k bits N a ainv)).symm
      (FamInputState.shorInitReal k bits) _ (fun j => by rw [hval]; rfl) i _ rfl
  rw [hpad, Matrix.smul_mulVec, scast_kronSq_pad_mulVec, highMarg_smul, highMarg_padAt]

/-! ## §5. THE BRIDGE'S RIGHT-HAND SIDE, FULLY REDUCED. -/

/-- **★★★ THE RIGHT-HAND SIDE IS THE OPERATOR'S BORN MARGINAL.**  `prob_partial_meas` of
`finalStateOfOp` IS `highMarg` of the operator applied to the SQIR initial state — the dimension cast
(`SQIRPort.prob_partial_meas_cast`) and the index spelling
(`BornBitRevCancel.prob_partial_meas_eq_highMarg`) are the whole content. -/
theorem rhs_reduction (k bits : Nat) (y : Fin (2 ^ (k + 1)))
    (U : Square ((k + 1) + (bits + sqir_modmult_rev_anc bits))) :
    FormalRV.SQIRPort.prob_partial_meas
        (FormalRV.SQIRPort.basis_vector (2 ^ (k + 1))
          ((revFin (k + 1) y : Fin (2 ^ (k + 1))) : Nat))
        (FormalRV.Descent.WholeProgramExact.finalStateOfOp (k + 1) bits
          (sqir_modmult_rev_anc bits) U)
      = highMarg (k + 1) (bits + sqir_modmult_rev_anc bits) (revFin (k + 1) y)
          (U.mulVec (FamInputState.shorInitReal k bits)) := by
  rw [FormalRV.Descent.WholeProgramExact.finalStateOfOp,
      FormalRV.SQIRPort.prob_partial_meas_cast,
      BornBitRevCancel.prob_partial_meas_eq_highMarg]
  exact congrArg (highMarg (k + 1) (bits + sqir_modmult_rev_anc bits) (revFin (k + 1) y))
    (funext fun j => BornBitRevCancel.applyOp_col U _ j)

/-! ## §6. ★★★★★ THE ASSEMBLY: THE BRIDGE IS EQUIVALENT TO ONE MARGINAL IDENTITY. -/

/-- **⚠ THE RESIDUAL — the whole of what the bridge still asks for.**

Read it as: *the compiled bracket and the verified operator have the same phase-register Born
marginal on the SQIR initial state, up to the branch-free prefactor.*  §3 proves those two operators
differ by exactly one inserted `bitRevResidual`; §7 refutes the shape of this identity in exact
arithmetic, scalar-independently.

Falsifiable, per outcome, mentions no `r_found`, no `κ`.  Its content is the QFT SWAP CASCADE that
`exactIQFTRots` omits — NOT the (b4) relabelling, which §4 shows is already spent on the LOW↔HIGH
convention exchange. -/
def SwapCascadeResidual (k bits N a ainv : Nat) : Prop :=
  ∀ y : Fin (2 ^ (k + 1)),
    Complex.normSq
        (gphase (famOracleGate k bits N a ainv)
          * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
      * (Complex.normSq (stageScalar (k + 1))
          * highMarg (k + 1) (bits + sqir_modmult_rev_anc bits) (revFin (k + 1) y)
              ((famBracket k bits N a ainv).mulVec (FamInputState.shorInitReal k bits)))
      = highMarg (k + 1) (bits + sqir_modmult_rev_anc bits) (revFin (k + 1) y)
          ((verifiedOp k bits N a ainv).mulVec (FamInputState.shorInitReal k bits))

/-- **★★★★★ THE ASSEMBLY.**  At the frame-correct input, `FamPhaseMarginalBridge` is EQUIVALENT to
`SwapCascadeResidual`.  Both directions; nothing is assumed.

So the widths (b1b), the frames, the H layer (b2), the input (b3), the (b4) relabelling, the
LOW↔HIGH convention exchange, the `ctrlAnc` padding and the Born-functional spelling are ALL
discharged, and what is left is one per-outcome marginal identity whose content is the omitted swap
cascade.  ⚠ An equivalence is not a discharge: see §7 and the header. -/
theorem bridge_iff_residual (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    FormalRV.Descent.PPMSuccessFam.FamPhaseMarginalBridge k bits N a ainv
        (FamInputStateRev.famInitStateRev k bits N a ainv)
      ↔ SwapCascadeResidual k bits N a ainv := by
  constructor
  · intro h y
    have hy := h (y : Nat) y.isLt
    rw [lhs_reduction k bits N a ainv hbits hN_pos hN hN2 y, ← revFin_val (k + 1) y,
        rhs_reduction k bits y _] at hy
    exact hy
  · intro h x hx
    have hy := h ⟨x, hx⟩
    rw [lhs_reduction k bits N a ainv hbits hN_pos hN hN2 ⟨x, hx⟩,
        ← revFin_val (k + 1) ⟨x, hx⟩, rhs_reduction k bits ⟨x, hx⟩ _]
    exact hy

/-! ## §7. ★★★★ THE RESIDUAL'S SHAPE FAILS — exact arithmetic, smallest model, SCALAR-INDEPENDENT.

The residual asks that inserting the phase-register bit reversal before the inverse QFT leave the
per-outcome marginal unchanged (up to one fixed real prefactor).  At `m = 2`, with the period-2 comb
— which is exactly the fibre of a QPE oracle at order `2` — the inverse QFT's amplitude at outcome
`1` is `0`, and at the bit-reversed comb it is `1 - I`.  A zero cannot be scaled to a non-zero, so no
prefactor repairs it.

⚠ HONEST READING.  This refutes the residual's SHAPE.  It does NOT prove
`SwapCascadeResidual k bits N a ainv` false at the repo's parameters — those objects cannot be
evaluated (`famWidth 7 5 15 2 8` overflows the elaborator).  The header reports a numerical
simulation of the reduced form at real Shor parameters; that simulation is not machine-checked. -/

/-- The 2-bit inverse-QFT row at outcome `z`: `k ↦ (-I)^(z·k)`.  `(-I) = exp(-2πi/4)`. -/
private def iqft2Row (z kk : Nat) : ℂ := (-Complex.I) ^ (z * kk)

/-- The period-2 comb: the QPE oracle's data fibre at order `2`. -/
private def comb2 (j : Nat) : ℂ := if j % 2 = 0 then 1 else 0

-- the repo's own bit reversal at `m = 2`, computed
#guard bitReverseVal 2 0 == 0
#guard bitReverseVal 2 1 == 2
#guard bitReverseVal 2 2 == 1
#guard bitReverseVal 2 3 == 3
-- NEGATIVE CONTROL: it is not the identity, so the model is not the `B = 1` case
#guard ¬ ((List.range 4).all (fun j => bitReverseVal 2 j == j))
-- the comb and its reversal are DIFFERENT functions on `[0,4)`
#guard ¬ ((List.range 4).all (fun j => (j % 2 == 0) == (bitReverseVal 2 j % 2 == 0)))

/-- At outcome `0` the comb and its bit reversal have the SAME amplitude — which is what pins the
prefactor to `1` in §7's refutation. -/
theorem iqft2_amp0_comb : (∑ j : Fin 4, iqft2Row 0 (j : Nat) * comb2 (j : Nat)) = 2 := by
  rw [Fin.sum_univ_four]
  norm_num [iqft2Row, comb2]

theorem iqft2_amp0_comb_rev :
    (∑ j : Fin 4, iqft2Row 0 (j : Nat) * comb2 (bitReverseVal 2 (j : Nat))) = 2 := by
  have h0 : bitReverseVal 2 0 = 0 := by decide
  have h1 : bitReverseVal 2 1 = 2 := by decide
  have h2 : bitReverseVal 2 2 = 1 := by decide
  have h3 : bitReverseVal 2 3 = 3 := by decide
  rw [Fin.sum_univ_four]
  norm_num [iqft2Row, comb2, h0, h1, h2, h3]

/-- The inverse QFT kills the comb at outcome `1` — the exact zero the verified program relies on. -/
theorem iqft2_amp1_comb : (∑ j : Fin 4, iqft2Row 1 (j : Nat) * comb2 (j : Nat)) = 0 := by
  rw [Fin.sum_univ_four]
  norm_num [iqft2Row, comb2, Complex.ext_iff]

/-- …but not at the BIT-REVERSED comb, where the same amplitude is `1 - I`. -/
theorem iqft2_amp1_comb_rev :
    (∑ j : Fin 4, iqft2Row 1 (j : Nat) * comb2 (bitReverseVal 2 (j : Nat))) = 1 - Complex.I := by
  have h0 : bitReverseVal 2 0 = 0 := by decide
  have h1 : bitReverseVal 2 1 = 2 := by decide
  have h2 : bitReverseVal 2 2 = 1 := by decide
  have h3 : bitReverseVal 2 3 = 3 := by decide
  rw [Fin.sum_univ_four]
  norm_num [iqft2Row, comb2, h0, h1, h2, h3, Complex.ext_iff]

/-- **★★★★ NO PREFACTOR REPAIRS THE INSERTION.**  Outcome `0` forces the scalar to be `1` (both
marginals are `4` there); outcome `1` then demands `2 = 0`.  So there is NO real `c` for which the
inserted bit reversal is invisible to the marginal — the residual's shape is refuted independently of
every scalar appearing in it.

⚠ This is the two-outcome argument, deliberately: a single outcome would admit `c = 0`. -/
theorem no_scalar_repairs_the_insertion :
    ¬ ∃ c : ℝ,
        c * Complex.normSq (∑ j : Fin 4,
              iqft2Row 0 (j : Nat) * comb2 (bitReverseVal 2 (j : Nat)))
            = Complex.normSq (∑ j : Fin 4, iqft2Row 0 (j : Nat) * comb2 (j : Nat))
      ∧ c * Complex.normSq (∑ j : Fin 4,
              iqft2Row 1 (j : Nat) * comb2 (bitReverseVal 2 (j : Nat)))
            = Complex.normSq (∑ j : Fin 4, iqft2Row 1 (j : Nat) * comb2 (j : Nat)) := by
  rintro ⟨c, hc0, hc1⟩
  rw [iqft2_amp0_comb, iqft2_amp0_comb_rev] at hc0
  rw [iqft2_amp1_comb, iqft2_amp1_comb_rev] at hc1
  have e4 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  have e2 : Complex.normSq (1 - Complex.I) = 2 := by norm_num [Complex.normSq_apply]
  rw [e4] at hc0
  rw [e2, Complex.normSq_zero] at hc1
  have hc : c = 1 := by linarith
  rw [hc] at hc1
  linarith

/-- The two marginals disagree at outcome `1`, full stop — the form that needs no scalar bookkeeping
at all. -/
theorem insertion_changes_the_marginal :
    Complex.normSq (∑ j : Fin 4, iqft2Row 1 (j : Nat) * comb2 (j : Nat))
      ≠ Complex.normSq (∑ j : Fin 4,
          iqft2Row 1 (j : Nat) * comb2 (bitReverseVal 2 (j : Nat))) := by
  rw [iqft2_amp1_comb, iqft2_amp1_comb_rev, Complex.normSq_zero]
  have h2 : Complex.normSq (1 - Complex.I) = 2 := by norm_num [Complex.normSq_apply]
  rw [h2]
  norm_num

/-! ## §8. THE REQUESTED ENDPOINT, WITH THE RESIDUAL NAMED.

⚠⚠ **READ BEFORE CITING.**  This is a CONDITIONAL result and its hypothesis is
`SwapCascadeResidual`, which §3 identifies as the omitted QFT swap cascade and §7 refutes in the
smallest model.  I expect this implication to be **VACUOUS** at every non-degenerate parameter.  It
is recorded because a conditional result with an honestly named residual is the strongest true thing
that can be said here — NOT because the capstone is closed.  `#verify_clean` cannot see vacuity. -/

/-- **THE CAPSTONE, UNDER THE NAMED RESIDUAL.**  `PPMSuccessFam.famSuccessProb` — the accepting Born
weight of the family program `PPMSuccessFam.exactShorPPMFam k bits N a ainv anc` over its total Born
weight — is `≥ κ/(log₂ N)⁴` at the frame-correct input, GIVEN `SwapCascadeResidual`.

Routed through `SuccessBound.compilerOracle_success_bound_relaxed` via
`PPMSuccessFam.famSuccessProb_ge_kappa`, i.e. the RELAXED setting that admits odd `N`.

⚠ VACUITY WARNING: see §8's preamble.  The hypothesis is believed FALSE. -/
theorem famSuccessProb_ge_kappa_at_famInitStateRev (a ainv r N bits k anc : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (hres : SwapCascadeResidual k bits N a ainv)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    FormalRV.Descent.PPMSuccessFam.famSuccessProb a ainv r N bits k anc
        (FamInputStateRev.famInitStateRev k bits N a ainv)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 :=
  FormalRV.Descent.PPMSuccessFam.famSuccessProb_ge_kappa a ainv r N bits k anc hbits hN_pos hN hN2
    _ (FamInputStateRev.nrm2_famInitStateRev k bits N a ainv hbits)
    ((bridge_iff_residual k bits N a ainv hbits hN_pos hN hN2).mpr hres)
    h_basic_r h_sizing h_inv

/-- **ANCHOR (`rfl`) — THE PROGRAM IS THE SUBJECT.**  The `PPMProg` that
`PPMSuccess.ppmSuccessProb` (hence `famSuccessProb`, hence §8) computes both Born weights of IS
`PPMSuccessFam.exactShorPPMFam`.  Recorded so that §8's conditional is visibly about the compiled
program and not about a look-alike. -/
theorem exactShorPPM_at_fam_is_exactShorPPMFam (k bits N a ainv anc : Nat) :
    FormalRV.Descent.ExactShorPPM.exactShorPPM (famWidth k bits N a ainv) k (k + 1) anc
        (famOracleGate k bits N a ainv)
      = FormalRV.Descent.PPMSuccessFam.exactShorPPMFam k bits N a ainv anc := rfl

/-! ## §9. Gates. -/

#verify_clean FormalRV.Descent.FamBridgeProof.padVec_combine
#verify_clean FormalRV.Descent.FamBridgeProof.padVec_mulVec
#verify_clean FormalRV.Descent.FamBridgeProof.scast_kronSq_pad_mulVec
#verify_clean FormalRV.Descent.FamBridgeProof.highMarg_smul
#verify_clean FormalRV.Descent.FamBridgeProof.highMarg_padAt
#verify_clean FormalRV.Descent.FamBridgeProof.bitReverseVal_zero
#verify_clean FormalRV.Descent.FamBridgeProof.bitReverseVal_eq_zero_iff
#verify_clean FormalRV.Descent.FamBridgeProof.bitReverseVal_lt_iff_low_zero
#verify_clean FormalRV.Descent.FamBridgeProof.bitReverseVal_of_low_zero
#verify_clean FormalRV.Descent.FamBridgeProof.revPerm_mulVec_eq_padVec
#verify_clean FormalRV.Descent.FamBridgeProof.revPerm_mulVec_eq_padVec_at
#verify_clean FormalRV.Descent.FamBridgeProof.famBracket_def
#verify_clean FormalRV.Descent.FamBridgeProof.verifiedOp_eq
#verify_clean FormalRV.Descent.FamBridgeProof.famBracket_eq_verifiedOp_iff_insert
#verify_clean FormalRV.Descent.FamBridgeProof.famBracket_eq_verifiedOp_of_residual_one
#verify_clean FormalRV.Descent.FamBridgeProof.residual_ne_one
#verify_clean FormalRV.Descent.FamBridgeProof.lhs_reduction
#verify_clean FormalRV.Descent.FamBridgeProof.rhs_reduction
#verify_clean FormalRV.Descent.FamBridgeProof.bridge_iff_residual
#verify_clean FormalRV.Descent.FamBridgeProof.iqft2_amp0_comb
#verify_clean FormalRV.Descent.FamBridgeProof.iqft2_amp0_comb_rev
#verify_clean FormalRV.Descent.FamBridgeProof.iqft2_amp1_comb
#verify_clean FormalRV.Descent.FamBridgeProof.iqft2_amp1_comb_rev
#verify_clean FormalRV.Descent.FamBridgeProof.no_scalar_repairs_the_insertion
#verify_clean FormalRV.Descent.FamBridgeProof.insertion_changes_the_marginal
#verify_clean FormalRV.Descent.FamBridgeProof.famSuccessProb_ge_kappa_at_famInitStateRev
#verify_clean FormalRV.Descent.FamBridgeProof.exactShorPPM_at_fam_is_exactShorPPMFam

end FormalRV.Descent.FamBridgeProof
