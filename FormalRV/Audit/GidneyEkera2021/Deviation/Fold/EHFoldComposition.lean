/-
  FormalRV.Audit.GidneyEkera2021.EHFoldComposition — Deliverable B: compose the round-24 one-pass
  pre-QFT `DataRelabelAgreeOff` with the Deliverable-A TOTAL bad-mass bounds through the summed
  good-outcome transfer engine of `EHSelectedRepOffBad`.

  This is an INTERFACE CHECK (not the final paper theorem): it demonstrates that the round-24 agreement
  (`σ = 1`, `badY = dataBadY.image cast`) and the two total masses `≤ (∑_e ‖c e‖²)·numWin/2^cm` feed the
  summed transfer verbatim.  `summed_good_outcome_transfer` is the exact engine
  `control_qft_summed_good_transfer` wraps (the latter additionally inserts `liftedTwoRegQFT` and a
  register-order dimension cast `2^(eBase+ctrlBits) = 2^(ctrlBits+eBase)` — the QFT-invariance of the total
  mass and the phase-locality of the agreement are already proven, `control_qft_preserves_total_badY_mass`
  / `control_qft_lifts_offBad_agreement`).

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.ExpWindowPassReduced
import FormalRV.Audit.GidneyEkera2021.Modexp.CosetEncoded.EHSelectedRepOffBad
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceTwoCoset
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHFoldComposition

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Shor.WindowedCircuit (expTopIdx)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced
open FormalRV.Audit.GidneyEkera2021.EHSelectedRepOffBad (summed_good_outcome_transfer)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced (ehWindowInPlaceReduced)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset
  (cosetBandStateTwoExpSuperR cosetBandStateTwoIdealSuperR twoCosetDataBadY
   ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R
   ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_phys_badMass_R
   ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_ideal_badMass_R)

/-- **★★ Deliverable B — the PRE-QFT summed good-outcome transfer** (interface check).  The round-24
    one-pass `DataRelabelAgreeOff` (`ehWindowPassReduced_onePass_pre_qft_DataRelabelAgreeOff`, `σ = 1`,
    `badY = dataBadY.image cast`) plus the Deliverable-A total bad-mass bounds
    (`ehWindowPassReduced_onePass_pre_qft_phys_badMass` / `_ideal_badMass`) feed
    `summed_good_outcome_transfer` verbatim, yielding, over any good-outcome set `Good`,
    `∑_good ideal − 2ε ≤ ∑_good phys` with `ε = (∑_e ‖c e‖²)·numWin/2^cm`.  This literally mentions the
    actual reduced gate `uc_eval (Gate.toUCom … (ehWindowPassReduced …))` under `permState cosetBandSwap`. -/
theorem ehWindowPassReduced_onePass_pre_qft_summed_good_transfer
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : 1 + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (Good : Finset (Fin (2 ^ (numExpWin * wE)))) :
    (∑ x ∈ Good, prob_partial_meas (basis_vector (2 ^ (numExpWin * wE)) x.val)
        (permState (cosetBandSwap wE wM bits numWin numExpWin)
          (cosetBandIdealSuper wE wM bits g_k N numWin numExpWin cm y k c)))
      - (((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (numWin : ℝ) / 2 ^ cm)
         + ((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (numWin : ℝ) / 2 ^ cm))
      ≤ ∑ x ∈ Good, prob_partial_meas (basis_vector (2 ^ (numExpWin * wE)) x.val)
          (permState (cosetBandSwap wE wM bits numWin numExpWin)
            (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
                (ehWindowPassReduced wE wM bits g_k N numWin k))
              * cosetBandExpSuper wE wM bits numWin numExpWin N cm 1 y c)) :=
  summed_good_outcome_transfer (pow_dvd_pow 2 hle) _ _ 1
    ((dataBadY wE wM bits numWin numExpWin N cm y).image
      (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm))
    (ehWindowPassReduced_onePass_pre_qft_DataRelabelAgreeOff wE wM bits g_k N numWin numExpWin cm y k c
      hwM hk hwEM hb1 hN hnw hbudget hle)
    Good _ _
    (ehWindowPassReduced_onePass_pre_qft_phys_badMass wE wM bits g_k N numWin numExpWin cm y k c
      hwM hk hwEM hb1 hN hnw hbudget hle)
    (ehWindowPassReduced_onePass_pre_qft_ideal_badMass wE wM bits g_k N numWin numExpWin cm y k c
      hwM hk hwEM hb1 hN hnw hbudget hle)

#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldComposition.ehWindowPassReduced_onePass_pre_qft_summed_good_transfer

/-- **★★ Deliverable A_R — the ARBITRARY-BASE (`R e < N`) pre-QFT summed good-outcome transfer.**  The
    branch-residue one-pass `DataRelabelAgreeOff_R` + the Deliverable-A_R total masses feed
    `summed_good_outcome_transfer` at the per-branch input residue `R e` — the composable transfer a
    multiply-chain fold would iterate (each pass carries the reduced residue `R` forward). -/
theorem ehWindowPassReduced_onePass_pre_qft_summed_good_transfer_R
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hR : ∀ e, R e < N)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (Good : Finset (Fin (2 ^ (numExpWin * wE)))) :
    (∑ x ∈ Good, prob_partial_meas (basis_vector (2 ^ (numExpWin * wE)) x.val)
        (permState (cosetBandSwap wE wM bits numWin numExpWin)
          (cosetBandIdealSuperR wE wM bits g_k N numWin numExpWin cm y k R c)))
      - (((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (numWin : ℝ) / 2 ^ cm)
         + ((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (numWin : ℝ) / 2 ^ cm))
      ≤ ∑ x ∈ Good, prob_partial_meas (basis_vector (2 ^ (numExpWin * wE)) x.val)
          (permState (cosetBandSwap wE wM bits numWin numExpWin)
            (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
                (ehWindowPassReduced wE wM bits g_k N numWin k))
              * cosetBandExpSuperR wE wM bits numWin numExpWin N cm y R c)) :=
  summed_good_outcome_transfer (pow_dvd_pow 2 hle) _ _ 1
    ((dataBadY wE wM bits numWin numExpWin N cm y).image
      (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm))
    (ehWindowPassReduced_onePass_pre_qft_DataRelabelAgreeOff_R wE wM bits g_k N numWin numExpWin cm y k
      R c hwM hk hwEM hb1 hN hnw hR hbudget hle)
    Good _ _
    (ehWindowPassReduced_onePass_pre_qft_phys_badMass_R wE wM bits g_k N numWin numExpWin cm y k R c
      hwM hk hwEM hb1 hN hnw hR hbudget hle)
    (ehWindowPassReduced_onePass_pre_qft_ideal_badMass_R wE wM bits g_k N numWin numExpWin cm y k R c
      hwM hk hwEM hb1 hN hnw hR hbudget hle)

#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldComposition.ehWindowPassReduced_onePass_pre_qft_summed_good_transfer_R

/-- **★★★ Deliverable E (Round 37) — the genuinely TWO-COSET pre-QFT summed good-outcome transfer.**
    The branch-residue two-coset one-pass `DataRelabelAgreeOff_R` (σ=1, `badY = twoCosetDataBadY.image cast`)
    plus the two TOTAL two-coset bad-mass bounds `≤ (∑_e‖c e‖²)·(2·numWin/2^cm)` (the `2·` is the joint-coset
    constant) feed `summed_good_outcome_transfer` verbatim, yielding, over any good-outcome set `Good`,
    `∑_good ideal − 2ε ≤ ∑_good phys` with `ε = (∑_e‖c e‖²)·(2·numWin/2^cm)`.  This literally mentions the
    ACTUAL reduced in-place gate `uc_eval (Gate.toUCom … (ehWindowInPlaceReduced …))` — BOTH registers
    coset-represented — under `permState cosetBandSwap`.  This is the composable transfer a multiply-chain
    fold would iterate (each pass carries the reduced residue `R` forward). -/
theorem ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_summed_good_transfer_R
    (wE wM bits g_k g_kinv N numWin numExpWin cm k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hR : ∀ e, R e < N)
    (hgg : g_k * g_kinv % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (Good : Finset (Fin (2 ^ (numExpWin * wE)))) :
    (∑ x ∈ Good, prob_partial_meas (basis_vector (2 ^ (numExpWin * wE)) x.val)
        (permState (cosetBandSwap wE wM bits numWin numExpWin)
          (cosetBandStateTwoIdealSuperR wE wM bits numWin numExpWin N cm g_k k R c)))
      - (((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (2 * (numWin : ℝ) / 2 ^ cm))
         + ((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (2 * (numWin : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ Good, prob_partial_meas (basis_vector (2 ^ (numExpWin * wE)) x.val)
          (permState (cosetBandSwap wE wM bits numWin numExpWin)
            (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
                (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
              * cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm R c)) :=
  summed_good_outcome_transfer (pow_dvd_pow 2 hle) _ _ 1
    ((twoCosetDataBadY wE wM bits numWin numExpWin N cm).image
      (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm))
    (ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R wE wM bits g_k g_kinv N numWin
      numExpWin cm k R c hwM hk hwEM hb1 hbits hN hnw hR (by omega) hgg hle)
    Good _ _
    (ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_phys_badMass_R wE wM bits g_k g_kinv N numWin numExpWin
      cm k R c hwM hk hwEM hb1 hbits hN hnw hR hgg hbudget hle)
    (ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_ideal_badMass_R wE wM bits g_k N numWin numExpWin cm k
      R c hbits hN hnw hbudget hle)

#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldComposition.ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_summed_good_transfer_R

end FormalRV.Audit.GidneyEkera2021.EHFoldComposition
