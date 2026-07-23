/-
  FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryMultiRun
  ════════════════════════════════════════════════════════════════════════════
  CLOSING the multi-run residual that `EHMeasuredUnaryEndToEnd` left open — via the SOUND same-dim weld
  through the reversible twin oracle.

  The prior partial (`EHMeasuredUnaryEndToEnd`) delivered only the SINGLE-run good-set mass on the
  measured object, claiming the s-run separating PRODUCT could not be transported because welding
  `P_meas = P_phys` was "ill-posed (different Hilbert dims)".  That claim was WRONG: the two circuits are
  BOTH `init ; oracle ; U_post` AT THE SAME dim, differing ONLY in the oracle, and the reversible twin =
  original oracle weld (`EHGrayBennettPipelineWeld.oracleAction_BennettRev_eq`) bridges the oracle AT THE
  SAME dim.  This file uses that bridge.

  ──────────────────────────────────────────────────────────────────────────────
  THE SOUND BRIDGE (same-dim, NOT a cross-dim weld):
    • `EHMeasuredUnaryPipeline.measuredUnaryPipeline_channel` :
        `c_eval (measuredUnaryPipeline S …) (pureDensity (basis0 …)) = pureDensity (colReindex … phiTwin)`
      whose `phiTwin` inner post-oracle state uses the reversible TWIN oracle
      `ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev`.
    • `EHGrayBennettPipelineWeld.oracleAction_BennettRev_eq` proves, AT THE SAME core dim, that the twin
      oracle acts IDENTICALLY to the ORIGINAL oracle `ehTwoBaseWindowedInPlaceReducedFoldAtMul` on the
      clean-kron init `kron(ehTwoBaseAtMulInitState, basis0)`.
    • Track A's `EHResourceRealCircuitPhys.P_phys` measures that SAME ORIGINAL-oracle state, with the SAME
      init gate action and the SAME `U_post` stack (QFT ; bitRev ; colReindex ; cosetBandSwap).

  Hence `phiTwin = P_phys_inner_state` (STATE equality at the ONE consistent dim, `phiTwin_eq_pphys_inner`),
  so `P_meas x = P_phys x` per control (`P_meas_eq_P_phys`), and Track A's whole multi-run separating mass +
  recovery + factoring transports onto the LITERAL measured object (`ehMul_measuredUnary_from_zero_factors_end_to_end_FULL`).

  RESTS ON: `EHNoWrap` (sole analytic gap) + the SAME mechanical/regime/RSA side-conditions Track A carries.
  NO new assumption, NO A2, NO `sorry`, NO `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnaryEndToEnd
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceRealCircuitPhys
import FormalRV.Audit.GidneyEkera2021.Capstone.GE2021FromZeroEndToEnd
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryMultiRun

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Framework (uc_eval kron_vec BaseUCom uc_eval_seq_mul)
open FormalRV.SQIRPort (prob_partial_meas basis_vector map_qubits)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Shor.MeasuredQPE (pureDensity partialMeasDensity partialMeasDensity_outer)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW concatWidths widthsOf numWindows prefixW_widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
  (eBaseDefaultVMul expTopIdxVMul cosetBandSwapVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
  (foldIdealStateAtMul ehTwoBaseWindowedInPlaceReducedFoldAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess (adapterDim_eqVMul)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep
  (ehTwoBaseAtMulInitState foldIdealStateAtMul_ehInput_eq_initState)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone
  (ehTwoBaseAtMulInitGateWithScratch uc_eval_ehTwoBaseAtMulInitGateWithScratch liftPermLowFix)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity
  (U_post fullDim_eq_Bdim phiTwin wSched gSched cSched prob_partial_meas_colReindex)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettPipelineWeld (oracleAction_BennettRev_eq)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline
  (measuredUnaryPipeline measuredUnaryPipeline_channel)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys
  (P_phys ge2021_realCircuit_multiRun_separating_end_to_end_phys)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone (pairIdx)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples ehMultiRecover)
open FormalRV.Shor.EkeraHastad.EHExpectedShots (expectedShotsFull expectedShots_law)
open Matrix

noncomputable section

/-! ### §1. THE SOUND SAME-DIM BRIDGE: `phiTwin = P_phys_inner_state`.

At the concrete GE2021 windowing schedule (`wX = widthsOf (ℓ+m)`, `wY = widthsOf ℓ`), the twin-oracle
post-state `phiTwin` and the P_phys inner (ORIGINAL-oracle) post-state are byte-identical outer stacks
(QFT ; bitRev ; colReindex ; cosetBandSwap) applied to the oracle-on-init state; they differ ONLY in the
oracle, which the reversible weld `oracleAction_BennettRev_eq` collapses AT THE SAME dim. -/

/-- **★ THE STATE-LEVEL WELD.**  The twin-oracle post-state `phiTwin` EQUALS the P_phys inner
    ORIGINAL-oracle post-state (both at the SAME `fullDim`), via `oracleAction_BennettRev_eq` (twin =
    original on the clean-kron init) + the init-gate action match (`h_init`).  NOT a cross-dim weld —
    both live at `expTopIdxVMul … + 2·(cm+rest)`. -/
theorem phiTwin_eq_pphys_inner
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat)
    (ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)) :
    phiTwin S wEmax wMmax cm rest ginv y_inv_inv params
      = uc_eval (map_qubits (fun q => q)
            (liftedTwoRegQFT
              (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
              (eBaseDefaultVMul wEmax wMmax (cm + rest)))
          : BaseUCom (((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
              + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
              + eBaseDefaultVMul wEmax wMmax (cm + rest)) + 2 * (cm + rest)))
        * (uc_eval (map_qubits (fun q => q)
              (flatControlBitReverse
                (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                (eBaseDefaultVMul wEmax wMmax (cm + rest)))
            : BaseUCom (((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                + eBaseDefaultVMul wEmax wMmax (cm + rest)) + 2 * (cm + rest)))
            * colReindex
                (congrArg (· + 2 * (cm + rest))
                  (adapterDim_eqVMul wEmax wMmax (cm + rest)
                    (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                    (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)).symm)
                (permState
                  (liftPermLowFix
                    (cosetBandSwapVMul wEmax wMmax (cm + rest)
                      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                    (2 * (cm + rest)))
                  (uc_eval (map_qubits (fun q => q)
                        (FormalRV.BQAlgo.Gate.toUCom
                          (expTopIdxVMul wEmax wMmax (cm + rest)
                            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                          (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N
                            (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                            (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
                            S.g ginv S.y_inv y_inv_inv)))
                    * (uc_eval (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N restDim
                          (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
                          (by have := params.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
                          hbudget2 hstc)
                        * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest)
                              + (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                            + 2 * (cm + rest)))))) := by
  have hwEmax := params.hwEmax
  have hcmpos := params.hcm
  have hb1 : 1 ≤ cm + rest := by omega
  have hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m :=
    prefixW_widthsOf (S.ℓ + S.m) wEmax hwEmax
  have hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ :=
    prefixW_widthsOf S.ℓ wEmax hwEmax
  -- init-gate action of the P_phys (free-`restDim`) gate = kron(ehTwoBaseAtMulInitState, basis0).
  have hdimPhys : 1 + ((cm + rest) + ((cm + rest) + restDim))
      = eBaseDefaultVMul wEmax wMmax (cm + rest) := by
    have h := hstc; simp only [totalTC] at h; omega
  have h_init_phys :
      uc_eval (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N restDim
          (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
          (by omega) (lt_trans Nat.one_pos S.h_N) S.h_N hbudget2 hstc)
        * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest)
              + (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
            + 2 * (cm + rest))
      = kron_vec (ehTwoBaseAtMulInitState wEmax wMmax (cm + rest) S.N cm
            (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
            (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax))
          (basis0 (2 * (cm + rest))) :=
    uc_eval_ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N restDim
      (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
      hcmpos (by omega) (lt_trans Nat.one_pos S.h_N) S.h_N hbudget2
      (by rw [hA, hB]; have := S.h_ℓ; omega) hdimPhys hstc
  -- init-gate action of phiTwin's (restDim := 1+2(wEmax+wMmax)+(cm+rest)) gate = the SAME kron.
  have hstcPhi : totalTC (cm + rest) (1 + 2 * (wEmax + wMmax) + (cm + rest))
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest) := by
    unfold totalTC eBaseDefaultVMul; omega
  have hdimPhi : 1 + ((cm + rest) + ((cm + rest) + (1 + 2 * (wEmax + wMmax) + (cm + rest))))
      = eBaseDefaultVMul wEmax wMmax (cm + rest) := by unfold eBaseDefaultVMul; omega
  have h_init_phi :
      uc_eval (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
          (1 + 2 * (wEmax + wMmax) + (cm + rest))
          (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
          (by omega) (lt_trans Nat.one_pos S.h_N) S.h_N
          (by
            have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
            have hmul : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by omega)
            have hb := params.hbudget
            have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by rw [Nat.sub_one_mul]; omega
            omega)
          (by unfold totalTC eBaseDefaultVMul; omega))
        * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest)
              + (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
            + 2 * (cm + rest))
      = kron_vec (ehTwoBaseAtMulInitState wEmax wMmax (cm + rest) S.N cm
            (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
            (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax))
          (basis0 (2 * (cm + rest))) :=
    uc_eval_ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
      (1 + 2 * (wEmax + wMmax) + (cm + rest))
      (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
      hcmpos (by omega) (lt_trans Nat.one_pos S.h_N) S.h_N
      (by
        have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
        have hmul : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by omega)
        have hb := params.hbudget
        have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by rw [Nat.sub_one_mul]; omega
        omega)
      (by rw [hA, hB]; have := S.h_ℓ; omega) hdimPhi hstcPhi
  -- the two ∀k schedule-fit hypotheses of the oracle bridge.
  have hwk : ∀ k, k < numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax →
      concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) k ≤ wEmax := by
    intro k hk
    unfold concatWidths
    by_cases hkn : k < numWindows S.ℓ wEmax
    · rw [if_pos hkn]
      exact (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.widthsOf_pos_le S.ℓ wEmax hwEmax k hkn).2
    · rw [if_neg hkn]
      exact (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.widthsOf_pos_le (S.ℓ + S.m) wEmax hwEmax
        (k - numWindows S.ℓ wEmax) (by omega)).2
  -- the oracle swap TWIN → ORIGINAL on the clean-kron init, AT THE SAME dim.
  have h_oracle :
      uc_eval (map_qubits (fun q => q)
            (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
              (FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev
                wEmax wMmax (cm + rest) S.N
                (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv))
          : BaseUCom (expTopIdxVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
              + 2 * (cm + rest)))
        * kron_vec (ehTwoBaseAtMulInitState wEmax wMmax (cm + rest) S.N cm
              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax))
            (basis0 (2 * (cm + rest)))
      = uc_eval (map_qubits (fun q => q)
            (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
              (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N
                (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv))
          : BaseUCom (expTopIdxVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
              + 2 * (cm + rest)))
        * kron_vec (ehTwoBaseAtMulInitState wEmax wMmax (cm + rest) S.N cm
              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax))
            (basis0 (2 * (cm + rest))) :=
    oracleAction_BennettRev_eq wEmax wMmax cm rest S.N cm
      (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
      S.g ginv S.y_inv y_inv_inv S.ℓ S.m _ rfl
      (by have := params.hwMmax; omega) hb1 params.hwMmax hwk S.h_ℓ hA hB
  -- assemble: unfold phiTwin, rewrite the init-gate action, swap the oracle, fold back to the P_phys gate.
  unfold phiTwin
  rw [h_init_phi]
  erw [h_oracle]
  rw [← h_init_phys]
  rfl

/-! ### §2. `P_meas` (outcome-indexed) and `P_meas = P_phys`. -/

/-- The measured object's OWN Born probability, indexed by the REGISTER outcome `x : Fin(2^(ℓ+m))`
    (exactly like `P_phys`): at a good outcome `x`, the measured density `partialMeasDensity` of
    `c_eval (measuredUnaryPipeline S …) (pureDensity (basis0 …))` at the canonical joint control
    `pairIdx x`; `0` off good outcomes.  This is the measured object's OWN per-run good-outcome
    probability, in the SAME index shape Track A's multi-run product consumes. -/
noncomputable def P_meas (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (wY wX : ℕ → ℕ) (nX nY : Nat)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (x : Fin (2 ^ (S.ℓ + S.m))) : ℝ :=
  if hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d then
    partialMeasDensity
      (2 ^ (prefixW wX nX + prefixW wY nY)) (pairIdx S wX wY nX nY hA hB (x : ℕ) hx).val
      (FormalRV.Framework.BaseCom.c_eval
        (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
        (pureDensity
          (basis0 (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            + 2 * (cm + rest)))))
  else 0

/-- **★★★ A. `P_meas = P_phys` (per control).**  For each register outcome `x`, the measured object's
    OWN Born prob EQUALS the Track A physical circuit's Born prob.  Proven by (channel:
    `measuredUnaryPipeline_channel`) → (`partialMeasDensity_outer`: density Born = vector Born on the pure
    channel output) → (`prob_partial_meas_colReindex`: marginal invariant under the dimension regrouping)
    → (`phiTwin_eq_pphys_inner`: the SOUND same-dim twin=original state weld).  NO cross-dim weld. -/
theorem P_meas_eq_P_phys
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hb1 : 1 ≤ cm + rest) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ) :
    P_meas S wEmax wMmax cm rest ginv y_inv_inv params wY wX nX nY hA hB
      = P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1
          (lt_trans Nat.one_pos S.h_N) S.h_N hbudget2 hstc hA hB := by
  subst hwX hwY hnXeq hnYeq
  funext x
  unfold P_meas P_phys
  by_cases hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d
  · rw [dif_pos hx, dif_pos hx]
    -- the joint-control index is a `Fin`, so `< m_dim`; and `m_dim ∣ full_dim` since `prefixW … ≤ fullDim`.
    have hdvd : (2 : ℕ) ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
          + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
        ∣ 2 ^ (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            + 2 * (cm + rest)) := by
      apply pow_dvd_pow
      unfold expTopIdxVMul; omega
    have hlt : (pairIdx S (widthsOf (S.ℓ + S.m) wEmax) (widthsOf S.ℓ wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hA hB (x : ℕ) hx).val
        < 2 ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
            + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)) :=
      (pairIdx S (widthsOf (S.ℓ + S.m) wEmax) (widthsOf S.ℓ wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hA hB (x : ℕ) hx).isLt
    rw [measuredUnaryPipeline_channel, partialMeasDensity_outer _ _ hdvd hlt,
        prob_partial_meas_colReindex, phiTwin_eq_pphys_inner S wEmax wMmax cm rest restDim ginv y_inv_inv
          params hbudget2 hstc]
  · rw [dif_neg hx, dif_neg hx]

/-! ### §3. THE FULL measured-unary from-|0…0⟩ FACTORING END-TO-END (supersedes the PARTIAL). -/

/-- **★★★ THE FULL MEASURED-UNARY FROM-|0…0⟩ FACTORING END-TO-END — supersedes the PARTIAL.**

    The SAME 5-conjunct shape as Track A's `ge2021_from_zero_end_to_end`, but with the per-run probability
    the LITERAL count-optimal MEASURED object's OWN Born prob `P := P_meas` (the measured density
    `partialMeasDensity` of `c_eval (measuredUnaryPipeline S …) (pureDensity (basis0 …))` at the canonical
    joint control), and the circuit the count-optimal measured-unary pipeline `measuredUnaryPipeline S …`:

      (i)   the `s`-run separating QUANTUM success mass is `≥ (1/2)(1/8)^s − s·dev` (a positive constant
            floor) — the s-run separating PRODUCT `∑_{sepGoodTuples} ∏_i P_meas (J i)`, NOW delivered on
            the measured object (the residual the prior partial left OPEN);
      (ii)  that mass is STRICTLY POSITIVE;
      (iii) the EXPECTED-SHOTS LAW `E(shots) = (s+1)/((1 − P_deviant)·0.99)` (parametric, verbatim);
      (iv)  the REAL classical EH lattice recovery `ehMultiRecover … = S.d` on every separating good tuple,
            and the DETERMINISTIC RSA factor extraction `d = a+b' ⟹ N = (2a+1)(2b'+1)`.

    (i)+(ii) are Track A's `ge2021_realCircuit_multiRun_separating_end_to_end_phys` rewritten via
    `P_meas_eq_P_phys` (the SOUND same-dim twin=original weld through `oracleAction_BennettRev_eq`), NOT an
    ill-posed cross-dim weld and NOT a `sorry`.  (iii) is `expectedShots_law`; (iv) is transported verbatim.

    Rests on `EHNoWrap` (sole analytic gap) + the SAME mechanical/regime/RSA side-conditions Track A carries
    + the `params` mechanical side-conditions of the measured object.  NO new assumption, NO A2, NO axiom. -/
theorem ehMul_measuredUnary_from_zero_factors_end_to_end_FULL
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY w numWin ginv y_inv_inv s : Nat) (P_deviant : ℝ)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hnw0 : 0 < mulNumWin (cm + rest) wMmax) (hnX : 0 < nX)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest))
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hcmpos : 0 < cm) (hN : 0 < S.N) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hstc : totalTC (cm + rest) restDim = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
        Complex.normSq (cFlatV wY nY (ehInput S.ℓ S.m) e)) ≤ 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (hcm : (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
          < (((1 / 2 : ℝ) * (1 / 8) ^ s) / ((s : ℝ) * (4 * (nY + nX)))) ^ 2)
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1)) :
    let P := P_meas S wEmax wMmax cm rest ginv y_inv_inv params wY wX nX nY hA hB
    let dev := 4 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm))))
    -- (i) s-run separating quantum success mass floor (a positive constant), on the MEASURED object:
    ((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
    -- (ii) the mass is strictly positive:
      ∧ (0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
    -- (iii) the expected-shots law (parametric in P_deviant):
      ∧ (expectedShotsFull s (1 - P_deviant) (99 / 100)
          = ((s : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)))
    -- (iv) real classical EH recovery of the short DL on every separating good tuple:
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
    -- (iv, cont.) the deterministic RSA factor extraction:
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1) := by
  intro P dev
  -- Track A's physical multi-run + recovery + factoring, on the LITERAL physical `P_phys` object.
  have hphys := ge2021_realCircuit_multiRun_separating_end_to_end_phys S wEmax wMmax cm rest restDim
    wY wX nX nY w numWin ginv y_inv_inv s hwEmax hwMmax hwEM hb1 hnw0 hnX hgg hyi hwC hbudget hle
    hfit0 hfitAll hfitT hwX hwY hnXeq hnYeq hcmpos hN hbudget2 hdim hstc hA hB ht hw hbits hN2 hmass
    hnw hs hregime hcm a b' hab hd hNfac
  obtain ⟨hmassFloor, hmassPos, hrecover, hfactors⟩ := hphys
  -- the per-control weld `P = P_meas = P_phys` (SOUND same-dim, via `oracleAction_BennettRev_eq`).
  have hPeq : P = P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1
      (lt_trans Nat.one_pos S.h_N) S.h_N hbudget2 hstc hA hB :=
    P_meas_eq_P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv params
      hwX hwY hnXeq hnYeq hb1 hbudget2 hstc hA hB
  -- (i)+(ii) transport: rewrite the measured product/mass to the physical one.
  rw [hPeq]
  exact ⟨hmassFloor, hmassPos, expectedShots_law s P_deviant, hrecover, hfactors⟩

end -- noncomputable section

/-! ### §4. Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryMultiRun.phiTwin_eq_pphys_inner
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryMultiRun.P_meas_eq_P_phys
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryMultiRun.ehMul_measuredUnary_from_zero_factors_end_to_end_FULL

end FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryMultiRun
