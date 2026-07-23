/-
  FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone
  ════════════════════════════════════════════════════════════════════════════
  STEP 2–4 of flipping `EHResourceSeparatingMass`'s separating-mass capstone from an ABSTRACT
  `P : Fin (2^(ℓ+m)) → ℝ` to the REAL `ehTwoBaseWindowedInPlaceReducedFoldAtMul` circuit's Born
  probability, on the from-|0…0⟩ pipeline.

  ──────────────────────────────────────────────────────────────────────────────
  ★ STRATEGY (the honest, faithful path — pair-index first).
  Everything the repo proves at this level is indexed by the JOINT control `x : Fin (2^(prefixW wX +
  prefixW wY))` (the `(j, kPair j)`-pair register), NOT the first register `Fin (2^(ℓ+m))`:
   • lemma (A) `EHMulSuccess.adapter_post_qft_pmDist_leAtMul` — `pmDist(φ_core-real, ψ_core-ideal)`.
   • lemma (B) `EHFoldIdealComposedWeld.foldIdeal_post_qft_marginal_eq_composedGoodMeasProb` — the ideal
     ψ's marginal at the `kron_vec_combine (j, kPair j)` basis index `= composedGoodMeasProb`.
   • from-|0…0⟩ real circuit: `EHMulFromZeroCapstone` measures the REAL pipeline at the SAME
     `basis_vector (2^(prefixW wX + prefixW wY)) x.val` over `goodPairControls`.
   • the weighted 2-Lipschitz bridge `E2SuccessDeviation.prob_success_weighted_diff_le_two_dist`
     marginalizes the WHOLE joint register `Fin m_dim` with `[0,1]` weights.

  So the natural object is `Pjoint : Fin (2^(prefixW wX + prefixW wY)) → ℝ` = the REAL from-|0…0⟩
  circuit's `prob_partial_meas` at each joint control, and `Qjoint` = the ideal's marginal.  The
  weighted lemma + `sum_abs_le_two_of_weighted` give the FULL-register L1 bound
  `∑_x |Pjoint x − Qjoint x| ≤ 4·pmDist` — the STEP-3 engine, with the REAL circuit in `Pjoint`.

  ★ WHAT THIS FILE DELIVERS (kernel-clean, verified — STEP 2, 3 AND 4 CLOSED).
   • `pmNorm` ≤ 1 of the real-from-|0…0⟩ pipeline state and the ideal pipeline state, lifted through
     the (unitary) post-QFT stack (`pmNorm_phiCoreReal_le` / `pmNorm_psiCoreIdeal_le`).
   • STEP-3 WEIGHTED bound `Pjoint_Qjoint_weighted_diff_le`: `|∑ c·Pjoint − ∑ c·Qjoint| ≤ 2·pmDist` for
     `[0,1]` weights `c`, at the joint pair register, with `Pjoint` the REAL circuit's Born prob (real
     circuit literally in the proof term) — hence the FULL-register L1
     `∑_x |Pjoint − Qjoint| ≤ 4·pmDist` (`Pjoint_Qjoint_sum_abs_le`).
   • STEP-2 REAL-STATE identity `phiCoreReal_ehInput_eq_initState` (`φ` = the from-|0…0⟩ real circuit's
     core state via `foldIdealStateAtMul_ehInput_eq_initState`).
   • lemma-(B) pair-index bridge `Qjoint_pairIdx_eq_composedGoodMeasProb`: `Qjoint(pairIdx j) =
     composedGoodMeasProb j`.
   • STEP-4 `hdevL1` DISCHARGED (`Preg_composedGoodMeasProb_sum_abs_le`): the FIRST-REGISTER
     `P := Preg` (= the REAL circuit's canonical-partner Born prob, `Fin (2^(ℓ+m))`) satisfies
     `∑_x |Preg x − composedGoodMeasProb x| ≤ 4·(nY+nX)·√(…)` — off-good both vanish, on-good it is the
     joint L1 restricted to the injective good-pair image (`kron_vec_high_combine`).
   • HEADLINE `ge2021_realCircuit_multiRun_separating_end_to_end`: the REAL
     `ehTwoBaseWindowedInPlaceReducedFoldAtMul` circuit ⇒ (positive separating mass ∧ real
     `ehMultiRecover = d` ∧ RSA factors), with `hdevL1` DISCHARGED and `hdev` discharged from the coset
     pad √-threshold (`hcm`).  Remaining hyps = `EHNoWrap` + `hregime` + mechanical fit/schedule + the
     standard Born facts (`hP1`/`hQ0`/`hQ1`, carried as in the parent capstone) + `hcm`.

  ★ HONEST SCOPE.  `P := Preg` is NO LONGER abstract — the REAL fold gate is literally in its definition
  (`Preg → Pjoint → phiCoreReal`).  The `hdevL1` residual the parent file carried is now PROVEN here.
  The Born facts `hP1`/`hQ0`/`hQ1` (marginal masses `≤ 1`; standard) are carried as explicit hypotheses,
  exactly as the parent `ge2021_resourceCircuit_multiRun_separating_end_to_end` carries them — NOT a new
  gap.  `cm` LANDED: this uses the LOOSE √ bound with `dev = 4·pmDist` ⇒ `A = 4·(nY+nX)` (a factor 2 over
  the `≥ 1/16` object's `A = 2·(nY+nX)`), so the `hdev` √-threshold is ~2 bits looser: `cm ≈ 47–51`
  (pad delta ≈ +3..+7 qubits over GE2021's `cm ≈ 43.6`).  The `√(nY+nX)`-TIGHTER bound
  (`EHFoldTightPmDist`, modulo its `FoldTightAgreeOff`) would shave those pad qubits — orthogonal here.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulFromZeroCapstone
import FormalRV.Audit.GidneyEkera2021.Deviation.Fold.EHFoldIdealComposedWeld
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceSeparatingMass
import FormalRV.Shor.GidneyInPlace.Deviation.Proof.E2SuccessDeviation
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone

open scoped BigOperators
open FormalRV.BQAlgo
open FormalRV.Framework
  (uc_eval uc_eval_unitary_of_wellTyped kron_vec kron_vec_combine basis_vector)
open FormalRV.SQIRPort (prob_partial_meas QState)
open FormalRV.Shor.Approx (pmDist pmNorm)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW prefixW_widthsOf widthsOf numWindows concatWidths mixedScheduleV mixedInvScheduleV
   prefixW_succ prefixW_mono prefixW_concat_high widthsOf_pos_le)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul cosetBandSwapVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
  (ehTwoBaseWindowedInPlaceReducedFoldAtMul twoBaseFoldIdealTargetStateAtMul
   foldIdealStateAtMul foldIdealStateAtMul_mixedSchedule_eq_twoBaseTarget)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess
  (adapterDim_eqVMul adapter_post_qft_pmDist_leAtMul pmNorm_foldIdealStateAtMul_le)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist (pmNorm_matrix_unitary_invariant
  pmNorm_colReindex_invariant pmNorm_permState_invariant liftedTwoRegQFT_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse flatControlBitReverse_wellTyped)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV cFlatV_normSq_sum mulResidueV_lt)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (ehWindowInPlaceReducedFoldAtMul_wellTyped)
open FormalRV.BQAlgo (wellTyped_toUCom_of_Gate_WellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep
  (foldIdealStateAtMul_ehInput_eq_initState ehTwoBaseAtMulInitState)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Shor.GidneyInPlace.E2SuccessDeviation
  (prob_success_weighted_diff_le_two_dist)
open FormalRV.Audit.GidneyEkera2021.EHResourceSeparatingMass
  (sum_abs_le_two_of_weighted resource_multiSeparating_success_ge resource_multiSeparating_success_pos
   ge2021_resourceCircuit_multiRun_separating_end_to_end hdev_of_sqrt_dev)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHNoWrap)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair ekera_recover_actual)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples ehMultiRecover)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
  (EHWeldSetting mem_goodOutcomes_lt kPair_lt_of_mem_goodOutcomes)
open FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld (composedGoodMeasProb)
open FormalRV.Audit.GidneyEkera2021.EHFoldIdealComposedWeld
  (foldIdeal_post_qft_marginal_eq_composedGoodMeasProb)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes kPair)

/-! ## §1. The two post-QFT pipeline states (real fold vs ideal target), at the CORE dim. -/

/-- The REAL post-QFT pipeline state at the CORE dim: the full post-fold stack
    `liftedTwoRegQFT · flatControlBitReverse · colReindex · permState` applied to the REAL folded
    oracle `ehTwoBaseWindowedInPlaceReducedFoldAtMul` acting on `foldIdealStateAtMul (…) 0` — the
    exact `φ` of lemma (A) `adapter_post_qft_pmDist_leAtMul`.  (`foldIdealStateAtMul (…) 0 =
    ehTwoBaseAtMulInitState` via `foldIdealStateAtMul_ehInput_eq_initState`, so this state carries the
    REAL from-|0…0⟩ circuit; that identity is applied downstream.) -/
noncomputable def phiCoreReal (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ) :
    QState (2 ^ ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax bits)) :=
  uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
    * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
        * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
            (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
              (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                  (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv
                    y_inv y_inv_inv))
                * foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
                    (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
                    (cFlatV wY nY c) 0)))

/-- The IDEAL post-QFT pipeline state at the CORE dim: the same post-fold stack applied to
    `twoBaseFoldIdealTargetStateAtMul` — the exact `ψ` of lemma (A). -/
noncomputable def psiCoreIdeal (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g y_inv cm : Nat) (c : ℕ → ℕ → ℂ) :
    QState (2 ^ ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax bits)) :=
  uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
    * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
        * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
            (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
              (twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c)))

/-! ## §2. Both pipeline states are `ℓ²`-normalized (`pmNorm ≤ 1`). -/

/-- **`pmNorm (phiCoreReal …) ≤ 1`.**  The REAL fold oracle is a unitary gate; the post-QFT stack
    (`liftedTwoRegQFT`, `flatControlBitReverse`, `colReindex`, `permState`) is unitary/reindexing, so
    `pmNorm` propagates unchanged and reduces to `pmNorm (foldIdealStateAtMul … 0) ≤ 1`
    (`pmNorm_foldIdealStateAtMul_le`).  Same chain as `EHMulSuccess`'s `hnp`. -/
theorem pmNorm_phiCoreReal_le (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hN : 0 < N) (hN1 : 1 < N)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
        Complex.normSq (cFlatV wY nY c e)) ≤ 1) :
    pmNorm (phiCoreReal wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv cm c) ≤ 1 := by
  have hUq : (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultVMul wEmax wMmax bits))).conjTranspose
      * uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (liftedTwoRegQFT_wellTyped (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits) hLX hLY)
  have hUa : (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultVMul wEmax wMmax bits))).conjTranspose
      * uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (flatControlBitReverse_wellTyped (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits)
        (Nat.lt_of_lt_of_le hLX (Nat.le_add_right _ _)))
  have hUgate : (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv
          y_inv_inv))).conjTranspose
      * uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (wellTyped_toUCom_of_Gate_WellTyped _ _
        (ehWindowInPlaceReducedFoldAtMul_wellTyped wEmax wMmax bits N (prefixW wY nY + prefixW wX nX)
          (nY + nX) (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX)) (concatWidths wY wX nY)
          (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
          (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY) hwEM hb1 hwMmax hwC
          (fun k hk => by
            rw [← prefixW_succ (concatWidths wY wX nY) k]
            calc prefixW (concatWidths wY wX nY) (k + 1)
                ≤ prefixW (concatWidths wY wX nY) (nY + nX) := prefixW_mono (concatWidths wY wX nY) (by omega)
              _ = prefixW wY nY + prefixW wX nX := prefixW_concat_high wY wX nY nX)
          (le_of_eq rfl)))
  unfold phiCoreReal
  rw [pmNorm_matrix_unitary_invariant _ hUq, pmNorm_matrix_unitary_invariant _ hUa,
      pmNorm_colReindex_invariant, pmNorm_permState_invariant, pmNorm_matrix_unitary_invariant _ hUgate]
  exact pmNorm_foldIdealStateAtMul_le wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
    (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) 0
    hN hN1 hbudget hmass

/-- **`pmNorm (psiCoreIdeal …) ≤ 1`.**  Same unitary/reindex propagation; the ideal target's `pmNorm`
    reduces (via `foldIdealStateAtMul_mixedSchedule_eq_twoBaseTarget`, needs `0 < nX`) to the fold-ideal
    state at pass `nY + nX`, `≤ 1` by `pmNorm_foldIdealStateAtMul_le`.  Same chain as `EHMulSuccess`'s `hni`. -/
theorem pmNorm_psiCoreIdeal_le (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g y_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hN : 0 < N) (hN1 : 1 < N) (hnX : 0 < nX)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
        Complex.normSq (cFlatV wY nY c e)) ≤ 1) :
    pmNorm (psiCoreIdeal wEmax wMmax bits N wY wX nX nY g y_inv cm c) ≤ 1 := by
  have hUq : (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultVMul wEmax wMmax bits))).conjTranspose
      * uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (liftedTwoRegQFT_wellTyped (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits) hLX hLY)
  have hUa : (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultVMul wEmax wMmax bits))).conjTranspose
      * uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (flatControlBitReverse_wellTyped (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits)
        (Nat.lt_of_lt_of_le hLX (Nat.le_add_right _ _)))
  unfold psiCoreIdeal
  rw [pmNorm_matrix_unitary_invariant _ hUq, pmNorm_matrix_unitary_invariant _ hUa,
      pmNorm_colReindex_invariant, pmNorm_permState_invariant,
      ← foldIdealStateAtMul_mixedSchedule_eq_twoBaseTarget wEmax wMmax bits wY wX nX nY N cm g y_inv c
          hN hnX]
  exact pmNorm_foldIdealStateAtMul_le wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
    (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) (nY + nX)
    hN hN1 hbudget hmass

/-! ## §3. The joint-register per-outcome Born probabilities `Pjoint` (REAL) and `Qjoint` (ideal). -/

/-- **The REAL joint-control Born probability.**  `Pjoint x` is the REAL post-QFT pipeline state
    `phiCoreReal` (carrying the REAL `ehTwoBaseWindowedInPlaceReducedFoldAtMul` gate) measured at the
    joint control basis `|x⟩`.  This is the resource circuit's Born prob at the joint pair register. -/
noncomputable def Pjoint (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (x : Fin (2 ^ (prefixW wX nX + prefixW wY nY))) : ℝ :=
  prob_partial_meas (basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
    (phiCoreReal wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv cm c)

/-- **The IDEAL joint-control Born probability.**  `Qjoint x` is the ideal pipeline state
    `psiCoreIdeal` measured at `|x⟩`.  For a good outcome this equals `composedGoodMeasProb` (lemma B). -/
noncomputable def Qjoint (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g y_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (x : Fin (2 ^ (prefixW wX nX + prefixW wY nY))) : ℝ :=
  prob_partial_meas (basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
    (psiCoreIdeal wEmax wMmax bits N wY wX nX nY g y_inv cm c)

/-- **★★ STEP-3 WEIGHTED BOUND (the engine).**  For any `[0,1]` weight `c'` over the joint control
    register, the `c'`-weighted difference of the REAL and IDEAL Born distributions is `2`-Lipschitz in
    `pmDist`, hence bounded by lemma (A)'s deviation:
      `|∑ c'·Pjoint − ∑ c'·Qjoint| ≤ 2·pmDist(φ_real, ψ_ideal)
                                    ≤ 2·(nY+nX)·√(4·(∑‖c‖²·2·mulNumWin/2^cm))`.
    The REAL fold circuit is literally inside `Pjoint` (`phiCoreReal`).  Composes
    `prob_success_weighted_diff_le_two_dist` (`m_dim = 2^(prefixW wX + prefixW wY)` divides the core
    `full_dim`, `pmNorm ≤ 1` for both states) with lemma (A) `adapter_post_qft_pmDist_leAtMul`. -/
theorem Pjoint_Qjoint_weighted_diff_le
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
        Complex.normSq (cFlatV wY nY c e)) ≤ 1)
    (c' : Fin (2 ^ (prefixW wX nX + prefixW wY nY)) → ℝ)
    (hc'0 : ∀ x, 0 ≤ c' x) (hc'1 : ∀ x, c' x ≤ 1) :
    |(∑ x, c' x * Pjoint wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv cm c x)
        - (∑ x, c' x * Qjoint wEmax wMmax bits N wY wX nX nY g y_inv cm c x)|
      ≤ 2 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c xx yy))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)))) := by
  have hdvd : (2 ^ (prefixW wX nX + prefixW wY nY) : ℕ)
      ∣ 2 ^ ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax bits) :=
    pow_dvd_pow 2 (Nat.le_add_right _ _)
  have hφ : pmNorm (phiCoreReal wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv cm c) ≤ 1 :=
    pmNorm_phiCoreReal_le wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv cm c
      hwMmax hwEM hb1 hN hN1 hbudget hwC hLX hLY hmass
  have hψ : pmNorm (psiCoreIdeal wEmax wMmax bits N wY wX nX nY g y_inv cm c) ≤ 1 :=
    pmNorm_psiCoreIdeal_le wEmax wMmax bits N wY wX nX nY g y_inv cm c
      hN hN1 hnX hbudget hLX hLY hmass
  have hwt := prob_success_weighted_diff_le_two_dist hdvd c' hc'0 hc'1
    (phiCoreReal wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv cm c)
    (psiCoreIdeal wEmax wMmax bits N wY wX nX nY g y_inv cm c) hφ hψ
  have hpm := adapter_post_qft_pmDist_leAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv cm c
    hwMmax hwEM hb1 hN hnw hN1 hnX hgg hyi hwC hbudget hle hLX hLY
  -- `hwt` states the weighted diff of `Pjoint`,`Qjoint` (they are defeq to those `prob_partial_meas`);
  -- `hpm` bounds `pmDist φ ψ` (defeq to `pmDist phiCoreReal psiCoreIdeal`).
  have hpm' : pmDist (phiCoreReal wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv cm c)
      (psiCoreIdeal wEmax wMmax bits N wY wX nX nY g y_inv cm c)
      ≤ (↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c xx yy))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))) := hpm
  calc |(∑ x, c' x * Pjoint wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv cm c x)
          - (∑ x, c' x * Qjoint wEmax wMmax bits N wY wX nX nY g y_inv cm c x)|
      ≤ 2 * pmDist (phiCoreReal wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv cm c)
          (psiCoreIdeal wEmax wMmax bits N wY wX nX nY g y_inv cm c) := hwt
    _ ≤ 2 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c xx yy))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)))) := by linarith [hpm']

/-- **★★ STEP-3 FULL-REGISTER L1 BOUND.**  From the weighted bound (`Pjoint_Qjoint_weighted_diff_le`)
    via `sum_abs_le_two_of_weighted`: the per-outcome L1 distance between the REAL and IDEAL joint Born
    distributions over the WHOLE joint control register is `≤ 4·(nY+nX)·√(4·(∑‖c‖²·2·mulNumWin/2^cm))`.
    The REAL fold circuit is inside `Pjoint`.  This is the `hdevL1`-shaped deviation at the joint index. -/
theorem Pjoint_Qjoint_sum_abs_le
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
        Complex.normSq (cFlatV wY nY c e)) ≤ 1) :
    (∑ x, |Pjoint wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv cm c x
            - Qjoint wEmax wMmax bits N wY wX nX nY g y_inv cm c x|)
      ≤ 2 * (2 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c xx yy))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))))) :=
  sum_abs_le_two_of_weighted
    (Pjoint wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv cm c)
    (Qjoint wEmax wMmax bits N wY wX nX nY g y_inv cm c) _
    (fun c' hc'0 hc'1 => by
      have h := Pjoint_Qjoint_weighted_diff_le wEmax wMmax bits N wY wX nX nY g ginv y_inv
        y_inv_inv cm c hwMmax hwEM hb1 hN hnw hN1 hnX hgg hyi hwC hbudget hle hLX hLY hmass c' hc'0 hc'1
      simp_rw [mul_sub]
      rwa [Finset.sum_sub_distrib])

/-! ## §4. STEP 2 — `Pjoint` (at `c = ehInput`) IS the from-|0…0⟩ real circuit's Born probability. -/

/-- **★★ STEP-2 REAL-STATE IDENTITY.**  At the EH coefficient `c := ehInput S.ℓ S.m`, the REAL pipeline
    state `phiCoreReal` (which carries `foldIdealStateAtMul … 0`) EQUALS the from-|0…0⟩ real circuit's
    CORE pipeline state — the post-QFT stack over the real fold applied to `ehTwoBaseAtMulInitState` (the
    exact object `EHMulFromZeroCapstone` strips its scratch down to).  Immediate from
    `foldIdealStateAtMul_ehInput_eq_initState` (needs `0 < S.ℓ` and the schedule widths).  Hence
    `Pjoint … (ehInput …) x` = the REAL from-|0…0⟩ circuit's Born prob at joint control `x`. -/
theorem phiCoreReal_ehInput_eq_initState
    (S : FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld.EHWeldSetting)
    (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv cm : Nat)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ) :
    phiCoreReal wEmax wMmax bits S.N wY wX nX nY g ginv y_inv y_inv_inv cm (ehInput S.ℓ S.m)
      = uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
          * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                (eBaseDefaultVMul wEmax wMmax bits))
              * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
                  (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                    (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits S.N wY wX nX nY g ginv
                          y_inv y_inv_inv))
                      * ehTwoBaseAtMulInitState wEmax wMmax bits S.N cm wY wX nX nY))) := by
  unfold phiCoreReal
  rw [foldIdealStateAtMul_ehInput_eq_initState wEmax wMmax bits wY wX nX nY S.N cm S.ℓ S.m g y_inv
        S.h_ℓ hA hB]

/-! ## §5. STEP 4 — the FIRST-REGISTER `P`, `Qjoint(pair) = composedGoodMeasProb`, and `hdevL1`. -/

/-- The joint control (pair register `Fin (2^(prefixW wX + prefixW wY))`) associated with a good
    first-register outcome `j` at the canonical partner `kPair j`, under the lossless-windowing widths
    `hA : prefixW wX nX = S.ℓ+S.m`, `hB : prefixW wY nY = S.ℓ`. -/
noncomputable def pairIdx (S : EHWeldSetting) (wX wY : ℕ → ℕ) (nX nY : Nat)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (j : ℕ) (hj : j ∈ goodOutcomes S.ℓ S.m S.d) :
    Fin (2 ^ (prefixW wX nX + prefixW wY nY)) :=
  kron_vec_combine
    (⟨j, by rw [hA]; exact mem_goodOutcomes_lt S.ℓ S.m S.d j hj⟩ : Fin (2 ^ prefixW wX nX))
    (⟨kPair S.ℓ S.m S.d j, by rw [hB]; exact kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj⟩
      : Fin (2 ^ prefixW wY nY))

/-- **★★ STEP-4 IDEAL bridge (lemma B at the pair index).**  `Qjoint (at `c = ehInput`) evaluated at the
    good-pair joint control `pairIdx j` EQUALS `composedGoodMeasProb S w numWin ginv y_inv_inv j`.  This
    is lemma (B) `foldIdeal_post_qft_marginal_eq_composedGoodMeasProb`, whose measured state IS the
    `psiCoreIdeal` state (`c = ehInput`) and whose basis index IS `pairIdx j`. -/
theorem Qjoint_pairIdx_eq_composedGoodMeasProb
    (S : EHWeldSetting) (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY cm w numWin ginv y_inv_inv : Nat)
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY)
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax bits)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax bits = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (j : ℕ) (hj : j ∈ goodOutcomes S.ℓ S.m S.d) :
    Qjoint wEmax wMmax bits S.N wY wX nX nY S.g S.y_inv cm (ehInput S.ℓ S.m)
        (pairIdx S wX wY nX nY hA hB j hj)
      = composedGoodMeasProb S w numWin ginv y_inv_inv j := by
  unfold Qjoint psiCoreIdeal pairIdx
  exact foldIdeal_post_qft_marginal_eq_composedGoodMeasProb S wEmax wMmax bits wY wX nX nY cm w numWin
    ginv y_inv_inv hLX hLY hfit0 hfitAll hfitT hA hB ht hw hbits hN2 hg hyi j hj

/-- **The FIRST-REGISTER REAL Born probability `Preg`.**  For a good outcome `x`, the REAL from-|0…0⟩
    circuit's Born prob at the canonical partner joint control (`Pjoint` at `pairIdx x`); `0` off good
    outcomes (matching `composedGoodMeasProb`'s off-good `0`).  The REAL fold circuit is inside `Pjoint`,
    so `Preg` carries `ehTwoBaseWindowedInPlaceReducedFoldAtMul`. -/
noncomputable def Preg (S : EHWeldSetting) (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY ginv y_inv_inv cm : Nat) (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (x : Fin (2 ^ (S.ℓ + S.m))) : ℝ :=
  if hx : x.val ∈ goodOutcomes S.ℓ S.m S.d then
    Pjoint wEmax wMmax bits S.N wY wX nX nY S.g ginv S.y_inv y_inv_inv cm (ehInput S.ℓ S.m)
      (pairIdx S wX wY nX nY hA hB x.val hx)
  else 0

/-- **★★★ STEP-4 `hdevL1` — the FIRST-REGISTER per-outcome L1 deviation of the REAL circuit.**  The L1
    distance between `Preg` (the REAL from-|0…0⟩ circuit's canonical-partner Born prob, `Fin (2^(ℓ+m))`)
    and `composedGoodMeasProb` (the ideal) is at most the FULL joint-register L1 bound `4·(nY+nX)·√(…)`:
      `∑_{x:Fin(2^(ℓ+m))} |Preg x − composedGoodMeasProb x|
          ≤ ∑_{joint} |Pjoint − Qjoint| ≤ 4·(nY+nX)·√(4·(∑‖ehInput‖²·2·mulNumWin/2^cm))`.
    Off-good outcomes both sides vanish (`Preg = 0`, `composedGoodMeasProb = dif_neg = 0`); on good
    outcomes the term is `|Pjoint(pairIdx) − composedGoodMeasProb| = |Pjoint(pairIdx) − Qjoint(pairIdx)|`
    (lemma B, `Qjoint_pairIdx_eq_composedGoodMeasProb`); `pairIdx` injects the good outcomes into the
    joint register (`kron_vec_high_combine`), so the good sum is a subset of the full joint L1
    (`Finset.sum_le_sum_of_subset_of_nonneg`), bounded by `Pjoint_Qjoint_sum_abs_le`. -/
theorem Preg_composedGoodMeasProb_sum_abs_le
    (S : EHWeldSetting) (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY cm w numWin ginv y_inv_inv : Nat)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hnw : 0 < mulNumWin bits wMmax) (hnX : 0 < nX)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin bits wMmax * S.N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax bits)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax bits = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
        Complex.normSq (cFlatV wY nY (ehInput S.ℓ S.m) e)) ≤ 1) :
    (∑ x : Fin (2 ^ (S.ℓ + S.m)),
        |Preg S wEmax wMmax bits wY wX nX nY ginv y_inv_inv cm hA hB x
          - composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ)|)
      ≤ 2 * (2 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))))) := by
  classical
  have hN0 : 0 < S.N := by have := S.h_N; omega
  have hN1 : 1 < S.N := S.h_N
  have hLX : 0 < prefixW wX nX := by rw [hA]; have := S.h_ℓ; omega
  have hLY : 0 < prefixW wY nY := by rw [hB]; exact S.h_ℓ
  -- The full joint L1 bound (the STEP-3 engine at c = ehInput).
  have hjoint := Pjoint_Qjoint_sum_abs_le wEmax wMmax bits S.N wY wX nX nY S.g ginv S.y_inv y_inv_inv cm
    (ehInput S.ℓ S.m) hwMmax hwEM hb1 hN0 hnw hN1 hnX hgg hyi hwC hbudget hle hLX hLY hmass
  -- abbreviations
  set Pj := Pjoint wEmax wMmax bits S.N wY wX nX nY S.g ginv S.y_inv y_inv_inv cm (ehInput S.ℓ S.m) with hPjdef
  set Qj := Qjoint wEmax wMmax bits S.N wY wX nX nY S.g S.y_inv cm (ehInput S.ℓ S.m) with hQjdef
  -- STEP A: the LHS sum, restricted to good outcomes (off-good terms are 0), reindexed to `pairIdx`.
  -- The good-outcome subset of `Fin (2^(ℓ+m))`.
  set goodF : Finset (Fin (2 ^ (S.ℓ + S.m))) := Finset.univ.filter (fun x => x.val ∈ goodOutcomes S.ℓ S.m S.d)
    with hgoodF
  have hoffzero : ∀ x ∈ (Finset.univ : Finset (Fin (2 ^ (S.ℓ + S.m)))) \ goodF,
      |Preg S wEmax wMmax bits wY wX nX nY ginv y_inv_inv cm hA hB x
        - composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ)| = 0 := by
    intro x hx
    rw [Finset.mem_sdiff, hgoodF, Finset.mem_filter] at hx
    have hxnot : x.val ∉ goodOutcomes S.ℓ S.m S.d := fun h => hx.2 ⟨Finset.mem_univ _, h⟩
    unfold Preg composedGoodMeasProb
    rw [dif_neg hxnot, dif_neg hxnot, sub_zero, abs_zero]
  -- reduce the full sum to the good sum
  have hsplit : (∑ x : Fin (2 ^ (S.ℓ + S.m)),
        |Preg S wEmax wMmax bits wY wX nX nY ginv y_inv_inv cm hA hB x
          - composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ)|)
      = ∑ x ∈ goodF, |Preg S wEmax wMmax bits wY wX nX nY ginv y_inv_inv cm hA hB x
          - composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ)| := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x => x.val ∈ goodOutcomes S.ℓ S.m S.d)]
    have hz : (∑ x ∈ Finset.univ.filter (fun x => ¬ x.val ∈ goodOutcomes S.ℓ S.m S.d),
          |Preg S wEmax wMmax bits wY wX nX nY ginv y_inv_inv cm hA hB x
            - composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ)|) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_filter] at hx
      have hxnot := hx.2
      unfold Preg composedGoodMeasProb
      rw [dif_neg hxnot, dif_neg hxnot, sub_zero, abs_zero]
    rw [hz, add_zero]
  rw [hsplit]
  -- A total pairing map on ALL of `Fin (2^(ℓ+m))`: `pairIdx` on good outcomes, `0` off (never used
  -- on the good filter, but makes the map total so the image reindex has no membership in its type).
  set pm : Fin (2 ^ (S.ℓ + S.m)) → Fin (2 ^ (prefixW wX nX + prefixW wY nY)) := fun x =>
    if hx : x.val ∈ goodOutcomes S.ℓ S.m S.d then pairIdx S wX wY nX nY hA hB x.val hx else 0
    with hpmdef
  -- STEP B: each good term equals `|Pj (pm x) - Qj (pm x)|` (lemma B on the Q-side).
  have hgterm : ∀ x ∈ goodF,
      |Preg S wEmax wMmax bits wY wX nX nY ginv y_inv_inv cm hA hB x
        - composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ)|
      = |Pj (pm x) - Qj (pm x)| := by
    intro x hx
    have hxg : x.val ∈ goodOutcomes S.ℓ S.m S.d := by
      rw [hgoodF, Finset.mem_filter] at hx; exact hx.2
    have hpmx : pm x = pairIdx S wX wY nX nY hA hB x.val hxg := by rw [hpmdef]; simp [dif_pos hxg]
    have hPregx : Preg S wEmax wMmax bits wY wX nX nY ginv y_inv_inv cm hA hB x
        = Pj (pm x) := by unfold Preg; rw [dif_pos hxg, hpmx]
    have hQx : composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ) = Qj (pm x) := by
      rw [hpmx, hQjdef]
      exact (Qjoint_pairIdx_eq_composedGoodMeasProb S wEmax wMmax bits wY wX nX nY cm w numWin ginv
        y_inv_inv hLX hLY hfit0 hfitAll hfitT hA hB ht hw hbits hN2 hgg hyi x.val hxg).symm
    rw [hPregx, hQx]
  rw [Finset.sum_congr rfl hgterm]
  -- STEP C: reindex the good sum through the injective `pm`, then subset-bound by the joint sum.
  have hinj : Set.InjOn pm ↑goodF := by
    intro x hx y hy heq
    have hxg : x.val ∈ goodOutcomes S.ℓ S.m S.d := by
      rw [hgoodF, Finset.coe_filter, Set.mem_setOf_eq] at hx; exact hx.2
    have hyg : y.val ∈ goodOutcomes S.ℓ S.m S.d := by
      rw [hgoodF, Finset.coe_filter, Set.mem_setOf_eq] at hy; exact hy.2
    rw [hpmdef] at heq
    simp only [dif_pos hxg, dif_pos hyg] at heq
    apply Fin.ext
    have hh := congrArg Fin.val (congrArg FormalRV.Framework.kron_vec_high heq)
    simpa only [pairIdx, FormalRV.Framework.kron_vec_high_combine] using hh
  rw [← Finset.sum_image (f := fun z => |Pj z - Qj z|) (g := pm) hinj]
  refine le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => abs_nonneg _)) ?_
  -- the full joint L1 is exactly what `hjoint` bounds
  rwa [hPjdef, hQjdef] at hjoint

/-- `Preg` is nonnegative (a `prob_partial_meas`, or `0`). -/
theorem Preg_nonneg (S : EHWeldSetting) (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY ginv y_inv_inv cm : Nat) (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (x : Fin (2 ^ (S.ℓ + S.m))) :
    0 ≤ Preg S wEmax wMmax bits wY wX nX nY ginv y_inv_inv cm hA hB x := by
  unfold Preg
  by_cases hx : x.val ∈ goodOutcomes S.ℓ S.m S.d
  · rw [dif_pos hx]; unfold Pjoint; exact FormalRV.SQIRPort.prob_partial_meas_nonneg _ _
  · rw [dif_neg hx]

/-! ## §6. THE HEADLINE — the REAL from-|0…0⟩ circuit's multi-run SEPARATING capstone. -/

/-- **★★★ REAL-CIRCUIT MULTI-RUN SEPARATING END-TO-END (P is the REAL circuit's Born prob).**  On the
    SAME `ehTwoBaseWindowedInPlaceReducedFoldAtMul` resource circuit (whose T/Toffoli count is proven in
    `EHOracleTCount`), with `P := Preg` = the REAL from-|0…0⟩ circuit's canonical-partner Born
    probability (`ehTwoBaseWindowedInPlaceReducedFoldAtMul` LITERALLY inside `Preg`, via `Pjoint`,
    `phiCoreReal`), under `EHNoWrap` + the register regime `hregime` + the coset-pad √-threshold `hcm`
    (which discharges the `hdev` padding side-condition via `hdev_of_sqrt_dev`) + the mechanical fit
    hypotheses + the Born facts (`hP1`/`hQ0`/`hQ1`, carried as in the parent capstone):
      (1) [SEPARATING success] the REAL circuit's separating-tuple mass is at least the POSITIVE constant
          `(1/2)(1/8)^s − s·(4·(nY+nX)·√(…)) > 0`;
      (2) [REAL recovery] on every s-separating good tuple `ehMultiRecover … = S.d`;
      (3) [factors] `d = a+b` yields the RSA factors of `N = (2a+1)(2b+1)`.
    The per-run L1 deviation `hdevL1` is NOT a hypothesis here — it is DISCHARGED by
    `Preg_composedGoodMeasProb_sum_abs_le` (the STEP-3 weighted-bridge + STEP-4 good-pair reindex, both
    proven above), so `EHNoWrap` + `hregime` + the mechanical setup + the standard Born facts are the
    only remaining hypotheses.  `dev := 4·(nY+nX)·√(4·(∑‖ehInput‖²·2·mulNumWin/2^cm))`. -/
theorem ge2021_realCircuit_multiRun_separating_end_to_end
    (S : EHWeldSetting) (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY cm w numWin ginv y_inv_inv s : Nat)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hnw0 : 0 < mulNumWin bits wMmax) (hnX : 0 < nX)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin bits wMmax * S.N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax bits)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax bits = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
        Complex.normSq (cFlatV wY nY (ehInput S.ℓ S.m) e)) ≤ 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    -- carried Born facts (as in the parent capstone; `P := Preg`):
    (hP1 : ∑ x, Preg S wEmax wMmax bits wY wX nX nY ginv y_inv_inv cm hA hB x ≤ 1)
    (hQ0 : ∀ x : Fin (2 ^ (S.ℓ + S.m)), 0 ≤ composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ))
    (hQ1 : ∑ x : Fin (2 ^ (S.ℓ + S.m)), composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ) ≤ 1)
    -- the coset-pad √-threshold that discharges `hdev`:
    (hcm : (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)))
          < (((1 / 2 : ℝ) * (1 / 8) ^ s) / ((s : ℝ) * (4 * (nY + nX)))) ^ 2)
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1)) :
    let P := Preg S wEmax wMmax bits wY wX nX nY ginv y_inv_inv cm hA hB
    let dev := 4 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))))
    ((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1) := by
  intro P dev
  have hN0 : 0 < S.N := by have := S.h_N; omega
  have hN1 : 1 < S.N := S.h_N
  have hLX : 0 < prefixW wX nX := by rw [hA]; have := S.h_ℓ; omega
  have hLY : 0 < prefixW wY nY := by rw [hB]; exact S.h_ℓ
  -- STEP-4 hdevL1 (DISCHARGED, real circuit inside P).
  have hdevL1 : ∑ x : Fin (2 ^ (S.ℓ + S.m)),
      |P x - composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ)| ≤ dev := by
    show ∑ x : Fin (2 ^ (S.ℓ + S.m)),
      |Preg S wEmax wMmax bits wY wX nX nY ginv y_inv_inv cm hA hB x
        - composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ)| ≤ dev
    have h := Preg_composedGoodMeasProb_sum_abs_le S wEmax wMmax bits wY wX nX nY cm w numWin ginv
      y_inv_inv hwMmax hwEM hb1 hnw0 hnX hgg hyi hwC hbudget hle hfit0 hfitAll hfitT hA hB ht hw hbits
      hN2 hmass
    -- `2·(2·X) = 4·X = dev`
    calc _ ≤ 2 * (2 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
              ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
                * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))))) := h
      _ = dev := by show _ = 4 * _; ring
  -- P nonneg.
  have hP0 : ∀ x, 0 ≤ P x := fun x => Preg_nonneg S wEmax wMmax bits wY wX nX nY ginv y_inv_inv cm hA hB x
  -- √-threshold instance:  `A := 4·(nY+nX)`, `B := 8·mass·mulNumWin`, so `dev = A·√(B/2^cm)`.
  set mass : ℝ := (∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
      ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy)) with hmassdef
  have hmass0 : 0 ≤ mass := by
    rw [hmassdef]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  have hdev_eq : dev = (4 * (↑(nY + nX) : ℝ)) * Real.sqrt (8 * (mass * (mulNumWin bits wMmax : ℝ)) / 2 ^ cm) := by
    show 4 * ((↑(nY + nX)) * Real.sqrt (4 * (mass * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))))
        = (4 * (↑(nY + nX) : ℝ)) * Real.sqrt (8 * (mass * (mulNumWin bits wMmax : ℝ)) / 2 ^ cm)
    have harg : (4 : ℝ) * (mass * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))
          = 8 * (mass * (mulNumWin bits wMmax : ℝ)) / 2 ^ cm := by ring
    rw [harg]; ring
  -- discharge `hdev` from `hdev_of_sqrt_dev` + the √-threshold `hcm`.
  have hdevpad : (s : ℝ) * dev < (1 / 2 : ℝ) * (1 / 8) ^ s := by
    have hrat : (8 * (mass * (mulNumWin bits wMmax : ℝ))) / (2 : ℝ) ^ cm
        < (((1 / 2 : ℝ) * (1 / 8) ^ s) / ((s : ℝ) * (4 * (↑(nY + nX) : ℝ)))) ^ 2 := by
      have heq : (8 * (mass * (mulNumWin bits wMmax : ℝ))) / (2 : ℝ) ^ cm
          = 4 * (mass * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)) := by ring
      rw [heq, hmassdef]
      have hcast : ((s : ℝ) * (4 * (↑(nY + nX) : ℝ))) = (s : ℝ) * (4 * (nY + nX)) := by push_cast; ring
      rw [hcast]; exact hcm
    have hApos : (0 : ℝ) < 4 * (↑(nY + nX) : ℝ) := by
      have : 0 < nY + nX := by omega
      have : (0 : ℝ) < ↑(nY + nX) := by exact_mod_cast this
      linarith
    have hBpos : (0 : ℝ) ≤ 8 * (mass * (mulNumWin bits wMmax : ℝ)) := by
      have : (0 : ℝ) ≤ mass * (mulNumWin bits wMmax : ℝ) := mul_nonneg hmass0 (by positivity)
      linarith
    exact hdev_of_sqrt_dev s hs dev (4 * (↑(nY + nX) : ℝ)) (8 * (mass * (mulNumWin bits wMmax : ℝ)))
      ((1 / 2 : ℝ) * (1 / 8) ^ s) cm hApos hBpos (by positivity)
      (le_of_eq hdev_eq) hrat
  -- assemble the capstone via the parent's separating end-to-end (P := Preg).
  exact ge2021_resourceCircuit_multiRun_separating_end_to_end S w numWin ginv y_inv_inv s
    hw hbits hN2 hgg hyi hnw hs hregime P dev hP0 hP1 hQ0 hQ1 hdevL1 hdevpad a b' hab hd hNfac

/-! ## §7. Verification. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone.pmNorm_phiCoreReal_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone.pmNorm_psiCoreIdeal_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone.Pjoint_Qjoint_weighted_diff_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone.Pjoint_Qjoint_sum_abs_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone.phiCoreReal_ehInput_eq_initState
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone.Qjoint_pairIdx_eq_composedGoodMeasProb
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone.Preg_composedGoodMeasProb_sum_abs_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone.Preg_nonneg
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone.ge2021_realCircuit_multiRun_separating_end_to_end

end FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone
