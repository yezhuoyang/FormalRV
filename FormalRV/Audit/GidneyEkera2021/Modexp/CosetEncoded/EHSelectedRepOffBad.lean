/-
  FormalRV.Audit.GidneyEkera2021.EHSelectedRepOffBad — GENERIC selected-representative / control-QFT
  infrastructure.  ⚠ NOT the physical GE2021 bridge (see the FEASIBILITY GATE below).

  FEASIBILITY GATE RESULT (proved, `SelectedCosetDataRefute.cosetState_not_dataPerm_of_basisVector`):  the
  paper-faithful physical selected-coset/runway state is the coset-WINDOW SUPERPOSITION
  `twoBaseAsymCosetInputState` (accumulator over the `2^cm` representatives of a residue — see
  `WindowedExpAsymCosetState.twoBaseWindowedExpGateAsym_on_cosetWindowState`, GE2021 "coset representation",
  main.tex ~540/1007), NOT a single representative.  A FIXED data permutation `σ` is a bijection, hence
  preserves support cardinality, so it CANNOT map a `2^cm`-live-representative coset state to a single selected
  representative `|sel r⟩`.  Therefore the selected-REPRESENTATIVE basis encoding below is **generic
  infrastructure only — it is NOT the physical σ-relabel target for the paper object.**  The physical off-bad
  relation must be to the coset-window / `cosetState` ideal (the `EHCosetEncodedMarginal` layer), where
  physical and ideal share the same `2^cm`-representative support and are related off the wrap set.

  What this file provides (all still valid as REUSABLE, encoding-generic lemmas):
  • `ehSelectedRep_ideal_qft_marginal_eq_groupFibre` — for ANY injective basis encoding `enc r = |sel r⟩`, the
    ideal-QFT control marginal is the EH group-fibre sum (orthonormality = `target_basis_orthonormal` +
    injectivity of `sel`; fibre sum via the enc-independent reindex `ehCoset_finN_fibreSum_eq_group_fibreSum`).
    (Reuse smell, acknowledged: it borrows `cm`/`hfit` from the coset reindex; a clean coset-free finite-label
    fibre-sum lemma would drop them.)
  • `control_qft_lifts_offBad_agreement` — top-level theorem: the control QFT lifts a PRE-QFT data-relabel
    agreement to the POST-QFT one (via `liftedTwoRegQFT_phaseLocal` + `phaseLocal_preserves_relabel_off`).
    Works for ANY `σ`/`badY`/states.
  • `control_qft_preserves_total_badY_mass` — the control QFT preserves TOTAL data-bad-set Born mass (summed
    over all control outcomes); the fact that makes a SUMMED transfer sound (avoids the per-outcome trap).  It
    handles ONE fixed data bad set; the actual wrap bad set must additionally be shown control-INDEPENDENT
    (a union of residue-shifted top-offset windows) before this applies to the physical state.

  STILL OPEN (the real physical bridge, now correctly aimed at the coset-window ideal): the pre-QFT off-bad
  agreement between `twoBaseAsymCosetInputState (finalY)` (the actual `uc_eval` output, reindexed to control⊗
  data) and the `cosetState`-encoded ideal, with a FIXED control-independent `σ` and the concrete wrap bad set
  `selectedCosetBad`; then the summed transfer to `≥ 1/8 − 2ε` via the `EHNoWrapReindex` ledger.

  Scope: exact coherent ideal-QFT semantic layer + the phase-local lift + generic infrastructure.  NOT
  coset/runway deviation closure, NOT semi-classical recycling, NOT the same-object resource/schedule weld.
  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.CosetEncoded.EHCosetEncodedMarginal
import FormalRV.Audit.GidneyEkera2021.Modexp.Runway.EHControlQFTPhaseLocal
import FormalRV.Shor.CosetMarginalShorBound
import FormalRV.Core.UComUnitary
import FormalRV.QPE.QPEAmplitude
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHSelectedRepOffBad

open FormalRV.Framework (uc_eval basis_vector kron_vec_combine normSq_sum_apply_orth
  uc_eval_unitary_of_wellTyped)
open FormalRV.SQIRPort (QState prob_partial_meas)
open FormalRV.SQIRPort.ApproxTransfer (jointIdx)
open FormalRV.QFT.TwoRegisterQFT
  (liftedTwoRegQFT twoRegQFT twoRegQFT_wellTyped fiberCtrl twoRegLabelEncodedOracleState
   prob_partial_meas_twoRegLabelEncodedQFTMeasState target_basis_orthonormal)
open FormalRV.Shor.GidneyInPlace.PhaseMarginalLift (DataRelabelAgreeOff phaseLocal_preserves_relabel_off)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)
open FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal (ehCosetLabel ehCoset_finN_fibreSum_eq_group_fibreSum)
open FormalRV.Audit.GidneyEkera2021.EHControlQFTPhaseLocal (liftedTwoRegQFT_phaseLocal liftedTwoRegQFT_acts)

/-- **★★ Deliverable A — selected-representative basis-encoded ideal QFT control marginal = group-fibre sum.**
    If the data register holds a per-representative BASIS state `|sel r⟩` (`sel : Fin N ↪ Fin (2^dimT)`
    injective) rather than a coset superposition, its two-register-QFT control Born marginal is the SAME EH
    group-fibre sum `∑_I ‖fiberCtrl … I‖²`.  Orthonormality is `target_basis_orthonormal` + injectivity of
    `sel`; the fibre sum reuses the enc-independent reindex `ehCoset_finN_fibreSum_eq_group_fibreSum`.

    ⚠ GENERIC INFRASTRUCTURE ONLY — NOT the physical GE2021 bridge.  The paper-faithful physical selected-coset
    output is the coset-WINDOW SUPERPOSITION (`twoBaseWindowedExpGateAsym_on_cosetWindowState`), NOT a single
    representative, and `SelectedCosetDataRefute.cosetState_not_dataPerm_selectedRep` proves no fixed data
    permutation can map that superposition to a `|sel r⟩`.  The physical σ-relatable ideal is the
    coset-window/`cosetState` ideal (the `EHCosetEncodedMarginal` layer); this basis-encoded theorem is a
    reusable marginal fact for any injective `enc`, not the physical bridge. -/
theorem ehSelectedRep_ideal_qft_marginal_eq_groupFibre
    (a b dimT g y_inv N cm : Nat) (ha : 0 < a) (hb : 0 < b) (c : ℕ → ℕ → ℂ)
    (hN : 0 < N) (hfit : ∀ r, r < N → r + (2 ^ cm - 1) * N < 2 ^ dimT)
    (sel : Fin N → Fin (2 ^ dimT)) (hsel : Function.Injective sel)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (liftedTwoRegQFT a b dimT)
          * twoRegLabelEncodedOracleState a b dimT (ehCosetLabel g y_inv N hN) c
              (fun r => basis_vector (2 ^ dimT) (sel r).val))
      = ∑ I : Fin (2 ^ dimT), Complex.normSq
          (fiberCtrl a b dimT c (fun x y => ehModexpGroupTarget g y_inv N x y) I
            (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
  have horth : ∀ i i' : Fin N,
      (∑ z : Fin (2 ^ dimT),
        starRingEnd ℂ ((fun r => basis_vector (2 ^ dimT) (sel r).val) i' z 0)
          * (fun r => basis_vector (2 ^ dimT) (sel r).val) i z 0)
        = if i = i' then (1 : ℂ) else 0 := by
    intro i i'
    show (∑ z : Fin (2 ^ dimT),
        starRingEnd ℂ (basis_vector (2 ^ dimT) (sel i').val z 0) * basis_vector (2 ^ dimT) (sel i).val z 0)
          = _
    rw [target_basis_orthonormal dimT (sel i) (sel i')]
    congr 1
    simp only [hsel.eq_iff]
  rw [prob_partial_meas_twoRegLabelEncodedQFTMeasState a b dimT ha hb (ehCosetLabel g y_inv N hN) c
        (fun r => basis_vector (2 ^ dimT) (sel r).val) horth j k hj hk,
      ehCoset_finN_fibreSum_eq_group_fibreSum a b dimT g y_inv N cm c hN hfit
        (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b)))]

/-- **★★ The control QFT lifts a pre-QFT off-bad agreement to a post-QFT one (top-level, GENERIC).**
    Given a PRE-QFT data-register relabel agreement between ANY two two-register states, off a data bad set
    `badY` under a FIXED data permutation `σ`, their control-QFT images agree under the SAME `σ`/`badY`.
    Direct consequence of the phase-locality of `liftedTwoRegQFT` (`liftedTwoRegQFT_phaseLocal`) via the
    existing keystone `phaseLocal_preserves_relabel_off`.

    ⚠ GENERIC INFRASTRUCTURE — nothing here is selected-representative-specific, and the intended physical
    GE2021 instantiation is NOT the selected-representative ideal: the paper-faithful ideal is the
    coset-state-encoded ideal (the `EHCosetEncodedMarginal` layer; `cosetState_not_dataPerm_selectedRep`
    refutes the |sel r⟩ route).  This theorem reduces the post-QFT `hagree` of
    `ehSelectedCoset_physical_marginal_ge_groupFibre` to a pre-QFT data-register agreement for whichever
    physical/ideal pair is eventually welded.  `ψ_phys`/`ψ_ideal` are `Matrix`-typed (defeq to `QState`) so
    the `uc_eval … * ψ` products typecheck in the signature. -/
theorem control_qft_lifts_offBad_agreement (a b dimT : Nat) (ha : 0 < a) (hb : 0 < b)
    (ψ_phys ψ_ideal : Matrix (Fin (2 ^ ((a + b) + dimT))) (Fin 1) ℂ)
    (σ : Equiv.Perm (Fin (2 ^ ((a + b) + dimT) / 2 ^ (a + b))))
    (badY : Finset (Fin (2 ^ ((a + b) + dimT) / 2 ^ (a + b))))
    (hpre : DataRelabelAgreeOff (pow_dvd_pow 2 (Nat.le_add_right (a + b) dimT)) ψ_phys ψ_ideal σ badY) :
    DataRelabelAgreeOff (pow_dvd_pow 2 (Nat.le_add_right (a + b) dimT))
      (uc_eval (liftedTwoRegQFT a b dimT) * ψ_phys)
      (uc_eval (liftedTwoRegQFT a b dimT) * ψ_ideal) σ badY :=
  phaseLocal_preserves_relabel_off (pow_dvd_pow 2 (Nat.le_add_right (a + b) dimT))
    (liftedTwoRegQFT_phaseLocal a b dimT ha hb) hpre

/-- **★★ Deliverable D (mass part) — the control QFT preserves TOTAL data-bad-set Born mass.**  Summed over ALL
    control outcomes `x`, the Born mass a state places on a fixed data bad set `badY` is unchanged by the control
    QFT: `∑_x ∑_{y∈badY} ‖(U φ)⟨x,y⟩‖² = ∑_x ∑_{y∈badY} ‖φ⟨x,y⟩‖²`.  Reason: for each FIXED data index `y`, the
    control QFT acts as the UNITARY `uc_eval (twoRegQFT a b)` on the control vector (`liftedTwoRegQFT_acts`), so
    its ℓ² norm is preserved (Parseval `normSq_sum_apply_orth` + column orthonormality
    `uc_eval_unitary_of_wellTyped`).

    This is the fact that makes a SUMMED good-outcome transfer sound: a pre-QFT total bad-mass bound (which the
    coset/`selectedCosetBad` machinery supplies) transfers to a post-QFT total bad-mass bound WITHOUT the
    per-outcome trap (the control QFT mixes individual `(j,k)` outcomes, but not the total). -/
theorem control_qft_preserves_total_badY_mass (a b dimT : Nat) (ha : 0 < a) (hb : 0 < b)
    (φ : Matrix (Fin (2 ^ ((a + b) + dimT))) (Fin 1) ℂ)
    (badY : Finset (Fin (2 ^ ((a + b) + dimT) / 2 ^ (a + b)))) :
    (∑ x : Fin (2 ^ (a + b)), ∑ y ∈ badY, Complex.normSq
        ((uc_eval (liftedTwoRegQFT a b dimT) * φ)
          (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) dimT)) x y) 0))
      = ∑ x : Fin (2 ^ (a + b)), ∑ y ∈ badY, Complex.normSq
          (φ (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) dimT)) x y) 0) := by
  set h := pow_dvd_pow 2 (Nat.le_add_right (a + b) dimT) with hh
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hM : ∀ x : Fin (2 ^ (a + b)),
      Complex.normSq ((uc_eval (liftedTwoRegQFT a b dimT) * φ) (jointIdx h x y) 0)
        = Complex.normSq (∑ x' : Fin (2 ^ (a + b)),
            φ (jointIdx h x' y) 0 * uc_eval (twoRegQFT a b) x x') := by
    intro x
    rw [liftedTwoRegQFT_acts a b dimT ha hb φ x y]
    exact congrArg Complex.normSq (Finset.sum_congr rfl (fun x' _ => mul_comm _ _))
  rw [Finset.sum_congr rfl (fun x _ => hM x)]
  exact normSq_sum_apply_orth
    (fun x' => (fun x (_ : Fin 1) => uc_eval (twoRegQFT a b) x x'))
    (fun j j' => by
      show (∑ y : Fin (2 ^ (a + b)),
          starRingEnd ℂ (uc_eval (twoRegQFT a b) y j') * uc_eval (twoRegQFT a b) y j)
          = if j = j' then (1 : ℂ) else 0
      have h0 := congrFun (congrFun
        (uc_eval_unitary_of_wellTyped (twoRegQFT a b) (twoRegQFT_wellTyped a b ha hb)) j') j
      rw [Matrix.mul_apply] at h0
      simp only [Matrix.conjTranspose_apply, Matrix.one_apply] at h0
      simp only [starRingEnd_apply]
      rw [h0]
      by_cases hjj : j = j'
      · rw [if_pos hjj, if_pos hjj.symm]
      · rw [if_neg hjj, if_neg (fun hc => hjj hc.symm)])
    (fun x' => φ (jointIdx h x' y) 0)

/-! ### SUMMED good-outcome transfer — the anti-per-outcome layer

  `ehSelectedCoset_physical_marginal_ge_groupFibre` consumes PER-OUTCOME `hmass1`/`hmass2` — the wrong shape
  for the coset wrap machinery, which supplies ONE uniform data bad set with a TOTAL mass bound.  The two
  theorems below fix that: a generic summed transfer over any good-outcome set from ONE uniform
  `DataRelabelAgreeOff` + TOTAL masses, and its control-QFT composition consuming PRE-QFT hypotheses only. -/

/-- **★★ SUMMED good-outcome transfer (generic, uniform `badY` — no per-outcome hypotheses).**  Given ONE
    uniform data relabel agreement (`DataRelabelAgreeOff`) and TOTAL bad-mass bounds (summed over ALL control
    outcomes), the summed physical probability over ANY good-outcome set dominates the summed ideal
    probability up to the total masses: `∑_good ideal − (ε₁ + ε₂) ≤ ∑_good phys`.  Per outcome the difference
    is bounded by that outcome's bad masses (`prob_partial_meas_basis_dataPerm_offBad`); the good-set sum of
    those masses is then bounded by the TOTAL over all outcomes (nonnegativity). -/
theorem summed_good_outcome_transfer {m_dim full_dim : Nat} (h : m_dim ∣ full_dim)
    (φ_phys φ_ideal : Matrix (Fin full_dim) (Fin 1) ℂ)
    (σ : Equiv.Perm (Fin (full_dim / m_dim)))
    (badY : Finset (Fin (full_dim / m_dim)))
    (hagree : DataRelabelAgreeOff h φ_phys φ_ideal σ badY)
    (Good : Finset (Fin m_dim)) (ε₁ ε₂ : ℝ)
    (hm1 : (∑ x : Fin m_dim, ∑ y ∈ badY, Complex.normSq (φ_phys (jointIdx h x y) 0)) ≤ ε₁)
    (hm2 : (∑ x : Fin m_dim, ∑ y ∈ badY, Complex.normSq (φ_ideal (jointIdx h x (σ y)) 0)) ≤ ε₂) :
    (∑ x ∈ Good, prob_partial_meas (basis_vector m_dim x.val) φ_ideal) - (ε₁ + ε₂)
      ≤ ∑ x ∈ Good, prob_partial_meas (basis_vector m_dim x.val) φ_phys := by
  have hper : ∀ x : Fin m_dim,
      prob_partial_meas (basis_vector m_dim x.val) φ_ideal
          - prob_partial_meas (basis_vector m_dim x.val) φ_phys
        ≤ (∑ y ∈ badY, Complex.normSq (φ_phys (jointIdx h x y) 0))
            + (∑ y ∈ badY, Complex.normSq (φ_ideal (jointIdx h x (σ y)) 0)) := fun x =>
    le_trans (le_trans (le_abs_self _) (le_of_eq (abs_sub_comm _ _)))
      (FormalRV.Shor.CosetMarginalShorBound.prob_partial_meas_basis_dataPerm_offBad h
        φ_phys φ_ideal x σ badY (fun y hy => hagree x y hy))
  have hGood : (∑ x ∈ Good, prob_partial_meas (basis_vector m_dim x.val) φ_ideal)
      - (∑ x ∈ Good, prob_partial_meas (basis_vector m_dim x.val) φ_phys)
      ≤ ∑ x ∈ Good, ((∑ y ∈ badY, Complex.normSq (φ_phys (jointIdx h x y) 0))
          + (∑ y ∈ badY, Complex.normSq (φ_ideal (jointIdx h x (σ y)) 0))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun x _ => hper x)
  have hTot : (∑ x ∈ Good, ((∑ y ∈ badY, Complex.normSq (φ_phys (jointIdx h x y) 0))
        + (∑ y ∈ badY, Complex.normSq (φ_ideal (jointIdx h x (σ y)) 0))))
      ≤ ε₁ + ε₂ :=
    calc (∑ x ∈ Good, ((∑ y ∈ badY, Complex.normSq (φ_phys (jointIdx h x y) 0))
          + (∑ y ∈ badY, Complex.normSq (φ_ideal (jointIdx h x (σ y)) 0))))
        ≤ ∑ x : Fin m_dim, ((∑ y ∈ badY, Complex.normSq (φ_phys (jointIdx h x y) 0))
            + (∑ y ∈ badY, Complex.normSq (φ_ideal (jointIdx h x (σ y)) 0))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good)
            (fun x _ _ => add_nonneg
              (Finset.sum_nonneg (fun y _ => Complex.normSq_nonneg _))
              (Finset.sum_nonneg (fun y _ => Complex.normSq_nonneg _)))
      _ = (∑ x : Fin m_dim, ∑ y ∈ badY, Complex.normSq (φ_phys (jointIdx h x y) 0))
          + (∑ x : Fin m_dim, ∑ y ∈ badY, Complex.normSq (φ_ideal (jointIdx h x (σ y)) 0)) :=
          Finset.sum_add_distrib
      _ ≤ ε₁ + ε₂ := add_le_add hm1 hm2
  linarith

/-- **★★ Control-QFT SUMMED good-outcome transfer (PRE-QFT hypotheses only).**  ONE uniform pre-QFT
    `DataRelabelAgreeOff` + PRE-QFT TOTAL bad-mass bounds imply the POST-QFT summed good-outcome transfer
    `∑_good ideal_QFT − (ε₁+ε₂) ≤ ∑_good phys_QFT`.  Composes `control_qft_lifts_offBad_agreement` (the
    agreement lifts through the control QFT) with `control_qft_preserves_total_badY_mass` (total bad masses
    are QFT-invariant; the σ-shifted ideal mass goes through the `badY.image σ` reindex).  This is the
    summed replacement for the per-outcome `hmass1`/`hmass2` pattern of
    `ehSelectedCoset_physical_marginal_ge_groupFibre` — exactly the shape the coset wrap machinery
    (`selectedCoset_accumulator_bornWeight_le`, `accMapState_shift_offBad_cosetState`) can feed. -/
theorem control_qft_summed_good_transfer (a b dimT : Nat) (ha : 0 < a) (hb : 0 < b)
    (ψ_phys ψ_ideal : Matrix (Fin (2 ^ ((a + b) + dimT))) (Fin 1) ℂ)
    (σ : Equiv.Perm (Fin (2 ^ ((a + b) + dimT) / 2 ^ (a + b))))
    (badY : Finset (Fin (2 ^ ((a + b) + dimT) / 2 ^ (a + b))))
    (hpre : DataRelabelAgreeOff (pow_dvd_pow 2 (Nat.le_add_right (a + b) dimT)) ψ_phys ψ_ideal σ badY)
    (Good : Finset (Fin (2 ^ (a + b)))) (ε₁ ε₂ : ℝ)
    (hm1 : (∑ x : Fin (2 ^ (a + b)), ∑ y ∈ badY, Complex.normSq
        (ψ_phys (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) dimT)) x y) 0)) ≤ ε₁)
    (hm2 : (∑ x : Fin (2 ^ (a + b)), ∑ y ∈ badY, Complex.normSq
        (ψ_ideal (jointIdx (pow_dvd_pow 2 (Nat.le_add_right (a + b) dimT)) x (σ y)) 0)) ≤ ε₂) :
    (∑ x ∈ Good, prob_partial_meas (basis_vector (2 ^ (a + b)) x.val)
        (uc_eval (liftedTwoRegQFT a b dimT) * ψ_ideal)) - (ε₁ + ε₂)
      ≤ ∑ x ∈ Good, prob_partial_meas (basis_vector (2 ^ (a + b)) x.val)
          (uc_eval (liftedTwoRegQFT a b dimT) * ψ_phys) := by
  set h := pow_dvd_pow 2 (Nat.le_add_right (a + b) dimT)
  have himg : ∀ (φ : Matrix (Fin (2 ^ ((a + b) + dimT))) (Fin 1) ℂ) (x : Fin (2 ^ (a + b))),
      (∑ y ∈ badY, Complex.normSq (φ (jointIdx h x (σ y)) 0))
        = ∑ y ∈ badY.image σ, Complex.normSq (φ (jointIdx h x y) 0) := by
    intro φ x
    rw [Finset.sum_image (fun y _ y' _ hσ => σ.injective hσ)]
  refine summed_good_outcome_transfer h _ _ σ badY
    (control_qft_lifts_offBad_agreement a b dimT ha hb ψ_phys ψ_ideal σ badY hpre) Good ε₁ ε₂ ?_ ?_
  · calc (∑ x : Fin (2 ^ (a + b)), ∑ y ∈ badY, Complex.normSq
          ((uc_eval (liftedTwoRegQFT a b dimT) * ψ_phys) (jointIdx h x y) 0))
        = ∑ x : Fin (2 ^ (a + b)), ∑ y ∈ badY, Complex.normSq (ψ_phys (jointIdx h x y) 0) :=
          control_qft_preserves_total_badY_mass a b dimT ha hb ψ_phys badY
      _ ≤ ε₁ := hm1
  · calc (∑ x : Fin (2 ^ (a + b)), ∑ y ∈ badY, Complex.normSq
          ((uc_eval (liftedTwoRegQFT a b dimT) * ψ_ideal) (jointIdx h x (σ y)) 0))
        = ∑ x : Fin (2 ^ (a + b)), ∑ y ∈ badY.image σ, Complex.normSq
            ((uc_eval (liftedTwoRegQFT a b dimT) * ψ_ideal) (jointIdx h x y) 0) :=
          Finset.sum_congr rfl (fun x _ => himg _ x)
      _ = ∑ x : Fin (2 ^ (a + b)), ∑ y ∈ badY.image σ, Complex.normSq (ψ_ideal (jointIdx h x y) 0) :=
          control_qft_preserves_total_badY_mass a b dimT ha hb ψ_ideal (badY.image σ)
      _ = ∑ x : Fin (2 ^ (a + b)), ∑ y ∈ badY, Complex.normSq (ψ_ideal (jointIdx h x (σ y)) 0) :=
          Finset.sum_congr rfl (fun x _ => (himg _ x).symm)
      _ ≤ ε₂ := hm2

#verify_clean FormalRV.Audit.GidneyEkera2021.EHSelectedRepOffBad.ehSelectedRep_ideal_qft_marginal_eq_groupFibre
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSelectedRepOffBad.control_qft_lifts_offBad_agreement
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSelectedRepOffBad.control_qft_preserves_total_badY_mass
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSelectedRepOffBad.summed_good_outcome_transfer
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSelectedRepOffBad.control_qft_summed_good_transfer

end FormalRV.Audit.GidneyEkera2021.EHSelectedRepOffBad
