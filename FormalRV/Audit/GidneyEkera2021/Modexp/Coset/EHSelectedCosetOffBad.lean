/-
  FormalRV.Audit.GidneyEkera2021.EHSelectedCosetOffBad — the GE2021 EH selected-coset/runway OFF-BAD marginal
  transfer frontier, composed onto the existing group-fibre ledger.

  The exact coherent ideal-QFT bridge (`EHCosetEncodedMarginal.ehCosetEncoded_ideal_qft_marginal_finN` +
  `ehCoset_finN_fibreSum_eq_group_fibreSum`) closes the marginal of the IDEAL coset-encoded QFT state as the
  EH group-fibre sum.  But the PHYSICAL selected-coset/runway output is NOT that ideal state (see
  `SelectedCosetDataRefute.cosetState_ne_basisVector`): non-modular coset arithmetic is an APPROXIMATE encoded
  permutation.  The paper-faithful route (Gidney arXiv:1905.08488) transfers the control marginal from the
  ideal to the physical state, up to the Born weight the states place on a finite wrap "bad set".

  This file states that transfer as a small, typed frontier theorem built directly on the existing
  probability model (`prob_partial_meas`, `jointIdx`, `CosetMarginalShorBound.prob_partial_meas_basis_dataPerm_
  offBad`) — NO parallel model — and composes it onto the exact group-fibre marginal.

  HONEST STATUS: the physical↔ideal off-bad AGREEMENT (`hagree`), the permutation `σ`, the bad set `badY`, and
  the wrap-mass bounds (`hmass1`/`hmass2`) are kept as EXPLICIT HYPOTHESES.  They are the still-open content —
  the analogue of `windowedCosetMul_correct` at the data-register/off-wrap granularity
  (`EHSelectedCosetStatePrep`'s named milestone `selectedCoset_accumulator_wrap_offBad`).  This file does NOT
  discharge them; it only shows what they buy once discharged: physical control marginal ≥ (group-fibre sum)
  − 2ε.  This is coset/runway DEVIATION, strictly weaker than the exact ideal-QFT bridge, and is NOT the
  same-object GE2021 resource/schedule weld.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.CosetMarginalShorBound
import FormalRV.Audit.GidneyEkera2021.Modexp.CosetEncoded.EHCosetEncodedMarginal
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHSelectedCosetOffBad

open FormalRV.Framework (uc_eval basis_vector kron_vec_combine)
open FormalRV.SQIRPort (QState prob_partial_meas)
open FormalRV.SQIRPort.ApproxTransfer (jointIdx)
open FormalRV.Shor.CosetMarginalShorBound (prob_partial_meas_basis_dataPerm_offBad)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT fiberCtrl twoRegLabelEncodedOracleState)
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)
open FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal
  (ehCosetLabel ehCosetEncoded_ideal_qft_marginal_finN ehCoset_finN_fibreSum_eq_group_fibreSum)

/-- **★ Off-bad marginal transfer (generic, on the existing Born model).**  Two full two-register states
    `φ_phys`, `φ_ideal` whose data slices at control outcome `x` agree under a data permutation `σ` OFF a
    finite bad set `badY`, with wrap-mass on `badY` bounded by `ε` on each side, have control marginals within
    `2ε`; in particular the physical marginal is at least the ideal marginal minus `2ε`.  Thin consequence of
    `prob_partial_meas_basis_dataPerm_offBad`. -/
theorem selectedCoset_marginal_offBad_transfer
    {full_dim ctrl_dim : Nat} (hdvd : ctrl_dim ∣ full_dim)
    (φ_phys φ_ideal : QState full_dim) (x : Fin ctrl_dim)
    (σ : Equiv.Perm (Fin (full_dim / ctrl_dim)))
    (badY : Finset (Fin (full_dim / ctrl_dim))) (ε : ℝ)
    (hagree : ∀ y, y ∉ badY → φ_phys (jointIdx hdvd x y) 0 = φ_ideal (jointIdx hdvd x (σ y)) 0)
    (hmass1 : (∑ y ∈ badY, Complex.normSq (φ_phys (jointIdx hdvd x y) 0)) ≤ ε)
    (hmass2 : (∑ y ∈ badY, Complex.normSq (φ_ideal (jointIdx hdvd x (σ y)) 0)) ≤ ε) :
    prob_partial_meas (basis_vector ctrl_dim x.val) φ_ideal - 2 * ε
      ≤ prob_partial_meas (basis_vector ctrl_dim x.val) φ_phys := by
  have hb := prob_partial_meas_basis_dataPerm_offBad hdvd φ_phys φ_ideal x σ badY hagree
  have hle : |prob_partial_meas (basis_vector ctrl_dim x.val) φ_phys
        - prob_partial_meas (basis_vector ctrl_dim x.val) φ_ideal| ≤ 2 * ε :=
    le_trans hb (by linarith [hmass1, hmass2])
  linarith [(abs_le.mp hle).1]

/-- The ideal coset-encoded EH QFT state (the exact runway representation): control ⊗ coset-encoded group
    residue, then the two-register QFT. -/
noncomputable def ehIdealCosetQFTState (a b dimT g y_inv N cm : Nat) (hN : 0 < N) (c : ℕ → ℕ → ℂ) :
    QState (2 ^ ((a + b) + dimT)) :=
  uc_eval (liftedTwoRegQFT a b dimT)
    * twoRegLabelEncodedOracleState a b dimT (ehCosetLabel g y_inv N hN) c
        (fun r => cosetState (2 ^ dimT) N cm r.val)

/-- **★★ Physical selected-coset control marginal ≥ group-fibre sum − 2ε (composed onto the ledger).**  Under
    the EXPLICIT off-bad agreement (`hagree`) between the physical state `φ_phys` and the ideal coset-encoded
    QFT state, with wrap-mass ≤ ε per side, the physical control marginal at outcome `(j,k)` is at least the
    EH group-fibre sum `∑_I ‖fiberCtrl … I‖²` (the exact ideal marginal, via
    `ehCosetEncoded_ideal_qft_marginal_finN` + `ehCoset_finN_fibreSum_eq_group_fibreSum`) minus `2ε`.

    This connects the physical selected-coset marginal to the SAME group-fibre quantity the EH no-wrap ledger
    (`EHNoWrapReindex.groupFibreSum_eq_ehCircuitMeasProb_of_noWrap`) bounds below — no parallel model.  The
    off-bad hypotheses are the still-open deviation content (`selectedCoset_accumulator_wrap_offBad`), not
    discharged here. -/
theorem ehSelectedCoset_physical_marginal_ge_groupFibre
    (a b dimT g y_inv N cm : Nat) (ha : 0 < a) (hb : 0 < b) (c : ℕ → ℕ → ℂ)
    (hN : 0 < N) (hfit : ∀ r, r < N → r + (2 ^ cm - 1) * N < 2 ^ dimT)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b)
    (φ_phys : QState (2 ^ ((a + b) + dimT)))
    (σ : Equiv.Perm (Fin (2 ^ ((a + b) + dimT) / 2 ^ (a + b))))
    (badY : Finset (Fin (2 ^ ((a + b) + dimT) / 2 ^ (a + b)))) (ε : ℝ)
    (hagree : ∀ y, y ∉ badY →
      φ_phys (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) dimT))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) y) 0
        = ehIdealCosetQFTState a b dimT g y_inv N cm hN c
            (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) dimT))
              (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) (σ y)) 0)
    (hmass1 : (∑ y ∈ badY, Complex.normSq
        (φ_phys (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) dimT))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) y) 0)) ≤ ε)
    (hmass2 : (∑ y ∈ badY, Complex.normSq
        (ehIdealCosetQFTState a b dimT g y_inv N cm hN c
          (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) dimT))
            (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) (σ y)) 0)) ≤ ε) :
    (∑ I : Fin (2 ^ dimT), Complex.normSq
        (fiberCtrl a b dimT c (fun x y => ehModexpGroupTarget g y_inv N x y) I
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0)) - 2 * ε
      ≤ prob_partial_meas
          (basis_vector (2 ^ (a + b))
            (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
          φ_phys := by
  have hideal : prob_partial_meas
        (basis_vector (2 ^ (a + b))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (ehIdealCosetQFTState a b dimT g y_inv N cm hN c)
      = ∑ I : Fin (2 ^ dimT), Complex.normSq
          (fiberCtrl a b dimT c (fun x y => ehModexpGroupTarget g y_inv N x y) I
            (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
    unfold ehIdealCosetQFTState
    rw [ehCosetEncoded_ideal_qft_marginal_finN a b dimT g y_inv N cm ha hb c hN hfit j k hj hk,
        ehCoset_finN_fibreSum_eq_group_fibreSum a b dimT g y_inv N cm c hN hfit
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b)))]
  rw [← hideal]
  exact selectedCoset_marginal_offBad_transfer (pow_dvd_pow 2 (Nat.le_add_right (a + b) dimT))
    φ_phys (ehIdealCosetQFTState a b dimT g y_inv N cm hN c)
    (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) σ badY ε hagree hmass1 hmass2

#verify_clean FormalRV.Audit.GidneyEkera2021.EHSelectedCosetOffBad.selectedCoset_marginal_offBad_transfer
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSelectedCosetOffBad.ehSelectedCoset_physical_marginal_ge_groupFibre

end FormalRV.Audit.GidneyEkera2021.EHSelectedCosetOffBad
