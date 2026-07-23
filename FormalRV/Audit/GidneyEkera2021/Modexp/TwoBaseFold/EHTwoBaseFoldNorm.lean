/-
  FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm — Round 44 Deliverable A: DISCHARGE the two `pmNorm ≤ 1`
  hypotheses of the Round-43 post-QFT measured good-outcome bound.

  Proves the exp-superposition normalization `pmNorm (cosetBandStateTwoExpSuperR R c)² = ∑ₑ‖c e‖²`
  (the two-coset states `cosetBandStateTwo (0, R e, e)` are ORTHONORMAL across the exponent `e`, via the
  kron factorization `cosetBandStateTwo_eq_kron` + `expBasis` orthonormality + `cosetBandStateTwo_normalized`,
  fed to the Parseval identity `normSq_sum_apply_orth`), then specializes it to `foldIdealState … 0` and
  `twoBaseFoldIdealTargetState`, turning the Round-43 headline's two `pmNorm ≤ 1` hypotheses into the single
  normalization `∑ₓ∑ᵧ‖c x y‖² ≤ 1`.

  Kernel-clean; no `sorry`/`native_decide`/new axioms.  Resource counting remains forbidden.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldPmDist
namespace FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Framework
  (bitReverseVal bitReverseVal_lt bitReverseVal_involutive f_to_vec_lsb_testBit_eq_basis_bitReverse
   normSq_sum_apply_orth)
open FormalRV.SQIRPort (kron_vec_inner_split prob_partial_meas)
open FormalRV.Shor.WindowedCircuit (expTopIdx eBaseDefault)
open FormalRV.Shor.CosetBornWeight (bornWeightOn)
open FormalRV.Shor.Approx (pmNorm)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (expBasis expBasis_at_bitRev mulResidue cosetBandSwap)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset
  (cosetBandStateTwo cosetBandStateTwoExpSuperR cosetBandStateTwo_eq_kron cosetBandStateTwo_normalized
   dataBandStateTwo)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold
  (foldIdealState mulResidue_lt ehWindowInPlaceReducedFold)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold
  (mixedSchedule mixedInvSchedule cFlat cFlat_normSq_sum ehTwoBaseWindowedInPlaceReducedFold
   twoBaseFoldIdealTargetState foldIdealState_mixedSchedule_eq_twoBaseTarget)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT (postqft_dim_eq)

/-- The full pointwise value of `expBasis`: it is the basis vector `|bitReverseVal e⟩`. -/
theorem expBasis_apply (ctrlBits e : Nat) (x : Fin (2 ^ ctrlBits)) :
    expBasis ctrlBits e x 0 = if x.val = bitReverseVal ctrlBits e then 1 else 0 := by
  unfold expBasis
  rw [f_to_vec_lsb_testBit_eq_basis_bitReverse, FormalRV.Framework.basis_vector_apply]

/-- **★ The exponent basis states are ORTHONORMAL** on `[0, 2^ctrlBits)` (`|bitReverseVal e⟩` with
    `bitReverseVal` an involution/bijection).  Nat-indexed so it can be fed with `e = j.val` for a
    `Fin` running over the exponent superposition. -/
theorem expBasis_orth (ctrlBits e e' : Nat) (he : e < 2 ^ ctrlBits) (he' : e' < 2 ^ ctrlBits) :
    (∑ x : Fin (2 ^ ctrlBits), starRingEnd ℂ (expBasis ctrlBits e' x 0) * expBasis ctrlBits e x 0)
      = if e = e' then 1 else 0 := by
  simp only [expBasis_apply, apply_ite (starRingEnd ℂ), map_one, map_zero]
  by_cases hee : e = e'
  · subst hee
    rw [if_pos rfl, Finset.sum_eq_single ⟨bitReverseVal ctrlBits e, bitReverseVal_lt _ _⟩]
    · simp
    · intro x _ hx
      rw [if_neg (fun hc => hx (Fin.ext hc)), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [if_neg hee]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases h1 : x.val = bitReverseVal ctrlBits e'
    · by_cases h2 : x.val = bitReverseVal ctrlBits e
      · -- both hold ⇒ bitReverseVal e = bitReverseVal e' ⇒ e = e' (involution), contra `hee`
        refine absurd ?_ hee
        have hbr : bitReverseVal ctrlBits e = bitReverseVal ctrlBits e' := h2.symm.trans h1
        calc e = bitReverseVal ctrlBits (bitReverseVal ctrlBits e) :=
                (bitReverseVal_involutive ctrlBits e he).symm
          _ = bitReverseVal ctrlBits (bitReverseVal ctrlBits e') := by rw [hbr]
          _ = e' := bitReverseVal_involutive ctrlBits e' he'
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- **★★ The two-coset exponent-superposition summands are ORTHONORMAL across the exponent `e`.**
    Diagonal (`e = e'`): the total Born mass is `1` (`cosetBandStateTwo_normalized`).  Off-diagonal
    (`e ≠ e'`): the exponent registers `|e⟩`, `|e'⟩` are orthogonal, so the kron inner product factors
    (`kron_vec_inner_split`) through the vanishing exponent factor (`expBasis_orth`).  Fed to
    `normSq_sum_apply_orth` to discharge the exp-superposition norm. -/
theorem cosetBandStateTwo_orth (wE wM bits numWin numExpWin N cm : Nat) (R : ℕ → ℕ)
    (hbits : numWin * wM = bits) (hN : 0 < N)
    (hfit : ∀ ee, R ee + (2 ^ cm - 1) * N < 2 ^ bits)
    (e e' : Nat) (he : e < 2 ^ (numExpWin * wE)) (he' : e' < 2 ^ (numExpWin * wE)) :
    (∑ y : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin),
        starRingEnd ℂ (cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (R e') e' y 0)
          * cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (R e) e y 0)
      = if e = e' then 1 else 0 := by
  by_cases hee : e = e'
  · subst hee
    rw [if_pos rfl]
    have hnorm := cosetBandStateTwo_normalized wE wM bits numWin numExpWin N cm 0 (R e) e hbits hN
      (by have := hfit e; omega) (hfit e)
    have hconv : (∑ y : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin),
          starRingEnd ℂ (cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (R e) e y 0)
            * cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (R e) e y 0)
        = ((bornWeightOn (cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (R e) e)
              Finset.univ : ℝ) : ℂ) := by
      unfold bornWeightOn
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun y _ => Complex.normSq_eq_conj_mul_self.symm)
    rw [hconv, hnorm, Complex.ofReal_one]
  · rw [if_neg hee, cosetBandStateTwo_eq_kron, cosetBandStateTwo_eq_kron]
    have hsplit := kron_vec_inner_split
      (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 (R e) e (fun v => v))
      (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 (R e') e' (fun v => v))
      (expBasis (numExpWin * wE) e) (expBasis (numExpWin * wE) e')
    rw [expBasis_orth (numExpWin * wE) e e' he he', if_neg hee, mul_zero] at hsplit
    exact hsplit

/-- **★★★ Deliverable A — the exp-superposition NORMALIZATION.**  The genuine ℓ²-norm² of the two-coset
    exponent superposition equals the coefficient mass `∑ₑ‖c e‖²`: the summand states are orthonormal
    across `e` (`cosetBandStateTwo_orth`), so the Parseval identity `normSq_sum_apply_orth` collapses the
    cross terms.  This is the tool that discharges the Round-43 headline's two `pmNorm ≤ 1` hypotheses. -/
theorem pmNorm_cosetBandStateTwoExpSuperR_sq (wE wM bits numWin numExpWin N cm : Nat)
    (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hbits : numWin * wM = bits) (hN : 0 < N)
    (hfit : ∀ ee, R ee + (2 ^ cm - 1) * N < 2 ^ bits) :
    pmNorm (cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm R c) ^ 2
      = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e) := by
  have hcard : (2 ^ wE) ^ numExpWin = 2 ^ (numExpWin * wE) := by rw [← pow_mul, Nat.mul_comm]
  have hpt : ∀ y : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin),
      (cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm R c) y 0
        = ∑ j : Fin ((2 ^ wE) ^ numExpWin),
            c j.val * (cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (R j.val) j.val) y 0 := by
    intro y
    unfold cosetBandStateTwoExpSuperR
    rw [Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range
        (fun e => (c e • cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (R e) e) y 0)]
    exact Finset.sum_congr rfl (fun j _ => by rw [Matrix.smul_apply, smul_eq_mul])
  unfold pmNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _))]
  simp_rw [hpt]
  rw [normSq_sum_apply_orth
      (fun j : Fin ((2 ^ wE) ^ numExpWin) =>
        cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (R j.val) j.val)
      (fun j j' => by
        rw [cosetBandStateTwo_orth wE wM bits numWin numExpWin N cm R hbits hN hfit j.val j'.val
              (hcard ▸ j.isLt) (hcard ▸ j'.isLt)]
        simp only [Fin.val_eq_val])
      (fun j => c j.val)]
  exact Fin.sum_univ_eq_sum_range (fun e => Complex.normSq (c e)) _

/-- **★★ Deliverable A — the fold ideal state at ANY pass `t` is `ℓ²`-normalized** whenever the
    coefficient mass is `≤ 1`.  `foldIdealState … t` is definitionally the exp superposition with
    per-branch residue `mulResidue … t` (bounded `< N` by `mulResidue_lt`, so the fit hypothesis holds
    under the resource budget); `pmNorm_cosetBandStateTwoExpSuperR_sq` then gives `pmNorm² = ∑ₑ‖c e‖² ≤ 1`. -/
theorem pmNorm_foldIdealState_le (wE wM bits numWin numExpWin N cm : Nat) (gSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (t : Nat) (hbits : numWin * wM = bits) (hN : 0 < N) (hN1 : 1 < N)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hnorm : (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) ≤ 1) :
    pmNorm (foldIdealState wE wM bits numWin numExpWin N cm gSchedule c t) ≤ 1 := by
  have hfit : ∀ ee, mulResidue wE gSchedule N ee t + (2 ^ cm - 1) * N < 2 ^ bits := fun ee => by
    have := mulResidue_lt wE gSchedule N ee t hN1; omega
  have hsq := pmNorm_cosetBandStateTwoExpSuperR_sq wE wM bits numWin numExpWin N cm
    (fun e => mulResidue wE gSchedule N e t) c hbits hN hfit
  unfold foldIdealState
  have hle1 : pmNorm (cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm
      (fun e => mulResidue wE gSchedule N e t) c) ^ 2 ≤ 1 := by rw [hsq]; exact hnorm
  nlinarith [hle1, sq_nonneg (pmNorm (cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm
      (fun e => mulResidue wE gSchedule N e t) c) - 1)]

/-- **★★★ Deliverable A — the NORMALIZED post-QFT measured good-outcome bound.**  The Round-43 headline with
    its two `pmNorm ≤ 1` side conditions DISCHARGED into the single coefficient-normalization
    `∑ₓ∑ᵧ ‖c x y‖² ≤ 1`: both the input fold state (`t = 0`) and the ideal EH target state
    (`= foldIdealState … (nE1+nE2)`) are exp superpositions of the SAME coefficients `cFlat wE nE2 c`, whose
    mass reindexes (`cFlat_normSq_sum`) to `∑ₓ∑ᵧ ‖c x y‖²`.  Same physical circuit, same Round-43 error. -/
theorem ehTwoBaseWindowedInPlaceReducedFold_post_qft_measured_good_transfer_normalized
    (wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwE : 0 < wE) (hwM : 0 < wM) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N) (hnE1 : 0 < nE1) (hnE2 : 0 < nE2)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : (nE1 + nE2) * wE ≤ expTopIdx wE wM bits numWin (nE1 + nE2))
    (hcnorm : (∑ x ∈ Finset.range ((2 ^ wE) ^ nE1), ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2),
        Complex.normSq (c x y)) ≤ 1)
    (Good : Finset (Fin (2 ^ (nE1 * wE + nE2 * wE)))) :
    (∑ x ∈ Good, prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (nE1 * wE + nE2 * wE)) x.val)
        (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
          * colReindex (postqft_dim_eq wE wM bits numWin (nE1 + nE2) (nE1 * wE) (nE2 * wE)
                (by rw [← Nat.add_mul])).symm
              (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c))))
      - 2 * (↑(nE1 + nE2)) * Real.sqrt (4 * ((∑ x ∈ Finset.range ((2 ^ wE) ^ nE1),
          ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2), Complex.normSq (c x y)) * (2 * (numWin : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ Good, prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (nE1 * wE + nE2 * wE)) x.val)
          (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
            * colReindex (postqft_dim_eq wE wM bits numWin (nE1 + nE2) (nE1 * wE) (nE2 * wE)
                  (by rw [← Nat.add_mul])).symm
                (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                  (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
                      (ehTwoBaseWindowedInPlaceReducedFold wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv))
                    * foldIdealState wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2)
                        (cFlat wE nE2 c) 0))) := by
  have hmass : (∑ e ∈ Finset.range ((2 ^ wE) ^ (nE1 + nE2)), Complex.normSq (cFlat wE nE2 c e)) ≤ 1 := by
    rw [cFlat_normSq_sum wE nE1 nE2 c]; exact hcnorm
  have hnorm_input : pmNorm (foldIdealState wE wM bits numWin (nE1 + nE2) N cm
      (mixedSchedule g y_inv wE nE2) (cFlat wE nE2 c) 0) ≤ 1 :=
    pmNorm_foldIdealState_le wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2)
      (cFlat wE nE2 c) 0 hbits hN hN1 hbudget hmass
  have hnorm_ideal : pmNorm (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c) ≤ 1 := by
    rw [← foldIdealState_mixedSchedule_eq_twoBaseTarget wE wM bits numWin nE1 nE2 N cm g y_inv c hN hnE1]
    exact pmNorm_foldIdealState_le wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2)
      (cFlat wE nE2 c) (nE1 + nE2) hbits hN hN1 hbudget hmass
  exact EHTwoBaseFoldPmDist.ehTwoBaseWindowedInPlaceReducedFold_post_qft_measured_good_transfer
    wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv cm c hwE hwM hwEM hb1 hbits hN hnw hN1 hnE1 hnE2
    hgg hyi hbudget hle hnorm_input hnorm_ideal Good

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm.expBasis_orth
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm.cosetBandStateTwo_orth
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm.pmNorm_cosetBandStateTwoExpSuperR_sq
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm.pmNorm_foldIdealState_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm.ehTwoBaseWindowedInPlaceReducedFold_post_qft_measured_good_transfer_normalized

end FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm
