/-
  FormalRV.Audit.GidneyEkera2021.EHGrayBennettPipelineWeld — pipeline weld (b)-final lifts:
  the Bennett reversible twin oracle acts identically to the faithful oracle on the from-|0…0⟩ init state.
  ════════════════════════════════════════════════════════════════════════════════════════════

  EHGrayBennettValueWeld.lean proved the twin oracle = the faithful oracle at the value level and on the
  ideal state `foldIdealStateAtMul` (`..._BennettRev_acts_eq_on_foldIdealState`).  This file lifts that to
  the from-|0…0⟩ pipeline inputs, EXACTLY mirroring the `_Gray` capstone lifts (EHGrayCapstone.lean):

    • `oracle_BennettRev_acts_eq_on_ehTwoBaseAtMulInitState` — the CORE state-equality: the twin oracle acts
      identically to the faithful oracle on `ehTwoBaseAtMulInitState` (= `foldIdealStateAtMul … 0` at the EH
      exponent input, via `foldIdealStateAtMul_ehInput_eq_initState`).  Mirrors
      `oracle_Gray_acts_eq_on_ehTwoBaseAtMulInitState`.

    • `oracleAction_BennettRev_eq` — the ORACLE-STAGE action on the clean-kron init state
      `kron(ehTwoBaseAtMulInitState, basis0(scratch))`: both oracles factor onto the core via
      `uc_eval_control_register_circuit_kron_vec` (scratch passes through), and agree on the core by the state
      equality.  Mirrors `oracleAction_Gray_eq`.

  Together these mean: swapping the faithful oracle for the Bennett twin in the from-|0…0⟩ EH pipeline does
  NOT change the output — so the proven success bound (`ehMul_from_zero_prepScratch_success_concrete`)
  applies to the twin, feeding `good_outcome_density_transport`'s `h_rev`.

  No `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayOracle.EHGrayCapstone
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettValueWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHGrayBennettPipelineWeld

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettValueWeld
  (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_wellTyped
   ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_acts_eq_on_foldIdealState)
open FormalRV.Audit.GidneyEkera2021.EHGrayOracle (ehTwoBaseWindowedInPlaceReducedFoldAtMul_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (foldIdealStateAtMul ehTwoBaseWindowedInPlaceReducedFoldAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep (ehTwoBaseAtMulInitState foldIdealStateAtMul_ehInput_eq_initState)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW concatWidths mixedScheduleV
  prefixW_succ prefixW_mono prefixW_concat_high)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.SQIRPort (uc_eval_control_register_circuit_kron_vec map_qubits)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
-- Statement-transcription opens (mirror EHGrayCapstone so the twin capstone type is written verbatim).
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul cosetBandSwapVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW_widthsOf widthsOf numWindows widthsOf_pos_le)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (goodPairControls)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess (adapterDim_eqVMul)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone
  (ehTwoBaseAtMulInitGateWithScratch uc_eval_ehTwoBaseAtMulInitGateWithScratch liftPermLowFix)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone
  (ehMul_from_zero_prepScratch_success_concrete EHMulConcreteSideConditions)
open Matrix

noncomputable section

/-- **★ CORE state-equality: the Bennett twin oracle acts IDENTICALLY to the faithful oracle on the
    from-|0…0⟩ core state `ehTwoBaseAtMulInitState`.**  Transports the ideal-state acts-equality
    (`..._BennettRev_acts_eq_on_foldIdealState`) to the init state via
    `foldIdealStateAtMul_ehInput_eq_initState`.  Mirrors `oracle_Gray_acts_eq_on_ehTwoBaseAtMulInitState`. -/
theorem oracle_BennettRev_acts_eq_on_ehTwoBaseAtMulInitState
    (wEmax wMmax bits N cm : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv ℓ m : Nat)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmaxPos : 0 < wMmax)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hℓ : 0 < ℓ) (hA : prefixW wX nX = ℓ + m) (hB : prefixW wY nY = ℓ) :
    uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
      * ehTwoBaseAtMulInitState wEmax wMmax bits N cm wY wX nX nY
    = uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
      * ehTwoBaseAtMulInitState wEmax wMmax bits N cm wY wX nX nY := by
  have hkfit : ∀ k, k < nY + nX →
      prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ prefixW wY nY + prefixW wX nX := by
    intro k hk
    rw [← prefixW_succ (concatWidths wY wX nY) k]
    calc prefixW (concatWidths wY wX nY) (k + 1)
        ≤ prefixW (concatWidths wY wX nY) (nY + nX) := prefixW_mono (concatWidths wY wX nY) (by omega)
      _ = prefixW wY nY + prefixW wX nX := prefixW_concat_high wY wX nY nX
  rw [← foldIdealStateAtMul_ehInput_eq_initState wEmax wMmax bits wY wX nX nY N cm ℓ m g y_inv hℓ hA hB]
  exact ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_acts_eq_on_foldIdealState wEmax wMmax bits N
    (prefixW wY nY + prefixW wX nX) cm wY wX nX nY g ginv y_inv y_inv_inv
    (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (cFlatV wY nY (ehInput ℓ m)) 0 hwEM hb1 hwMmaxPos hwk hkfit

/-- **★ The oracle-STAGE action is identical for the Bennett twin and faithful oracle** on any state that
    factors as the clean `kron(ehTwoBaseAtMulInitState, basis0(scratch))` (the from-|0…0⟩ init state, kept
    abstract via `hψ`).  Both oracles factor onto the core via `uc_eval_control_register_circuit_kron_vec`
    (scratch passes through); on the core they agree by the core state-equality.  Mirrors
    `oracleAction_Gray_eq`. -/
theorem oracleAction_BennettRev_eq
    (wEmax wMmax cm rest N cm' : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv ℓ m : Nat)
    (ψ : Matrix (Fin (2 ^ (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX)
        + 2 * (cm + rest)))) (Fin 1) ℂ)
    (hψ : ψ = kron_vec (ehTwoBaseAtMulInitState wEmax wMmax (cm + rest) N cm' wY wX nX nY)
        (basis0 (2 * (cm + rest))))
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmaxPos : 0 < wMmax)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hℓ : 0 < ℓ) (hA : prefixW wX nX = ℓ + m) (hB : prefixW wY nY = ℓ) :
    uc_eval (map_qubits (fun q => q)
          (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
            (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax (cm + rest) N wY wX nX nY
              g ginv y_inv y_inv_inv))
          : BaseUCom (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX)
              + 2 * (cm + rest)))
        * ψ
      = uc_eval (map_qubits (fun q => q)
          (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
            (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) N wY wX nX nY
              g ginv y_inv y_inv_inv))
          : BaseUCom (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX)
              + 2 * (cm + rest)))
        * ψ := by
  have hkfit : ∀ k, k < nY + nX →
      prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ prefixW wY nY + prefixW wX nX := by
    intro k hk
    rw [← prefixW_succ (concatWidths wY wX nY) k]
    calc prefixW (concatWidths wY wX nY) (k + 1)
        ≤ prefixW (concatWidths wY wX nY) (nY + nX) := prefixW_mono (concatWidths wY wX nY) (by omega)
      _ = prefixW wY nY + prefixW wX nX := prefixW_concat_high wY wX nY nX
  have hwtB := wellTyped_toUCom_of_Gate_WellTyped
      (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX)) _
      (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_wellTyped wEmax wMmax (cm + rest) N wY wX nX nY
        g ginv y_inv y_inv_inv (prefixW wY nY + prefixW wX nX)
        (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
        hwEM hb1 hwMmaxPos hwk hkfit (le_refl _))
  have hwtF := wellTyped_toUCom_of_Gate_WellTyped
      (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX)) _
      (ehTwoBaseWindowedInPlaceReducedFoldAtMul_wellTyped wEmax wMmax (cm + rest) N wY wX nX nY
        g ginv y_inv y_inv_inv (prefixW wY nY + prefixW wX nX)
        (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
        hwEM hb1 hwMmaxPos hwk hkfit (le_refl _))
  subst hψ
  rw [uc_eval_control_register_circuit_kron_vec _ hwtB _ _,
      uc_eval_control_register_circuit_kron_vec _ hwtF _ _,
      oracle_BennettRev_acts_eq_on_ehTwoBaseAtMulInitState wEmax wMmax (cm + rest) N cm' wY wX nX nY
        g ginv y_inv y_inv_inv ℓ m hwEM hb1 hwMmaxPos hwk hℓ hA hB]

/-- **★★★ THE BENNETT-TWIN from-|0…0⟩ EH SUCCESS CAPSTONE (reversible).**  Character-for-character the
    faithful `ehMul_from_zero_prepScratch_success_concrete`, with the LITERAL Bennett reversible twin oracle
    `ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev` in the oracle stage — SAME
    `≥ 1/8 − 2·(nY+nX)·√(…)` success bound, SAME assumption bundle.  Proof: `erw [oracleAction_BennettRev_eq]`
    (the twin oracle acts identically on the clean-kron init state) reduces to the faithful capstone.  This is
    the reversible success on the count-optimal Bennett oracle — the `h_rev` for the measured density weld. -/
theorem ehMul_from_zero_prepScratch_success_concrete_BennettRev
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hnw : EHNoWrap S) :
    (1 / 8 : ℝ) - 2 * (↑(numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax))
        * Real.sqrt (4 * (1 * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S
            (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
          FormalRV.SQIRPort.prob_partial_meas
            (FormalRV.SQIRPort.basis_vector
              (2 ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))) x.val)
            (uc_eval (map_qubits (fun q => q)
                  (liftedTwoRegQFT
                    (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
                    (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                    (eBaseDefaultVMul wEmax wMmax (cm + rest)))
                : FormalRV.Framework.BaseUCom
                    (((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                        + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                      + eBaseDefaultVMul wEmax wMmax (cm + rest))
                      + 2 * (cm + rest)))
              * (uc_eval (map_qubits (fun q => q)
                    (flatControlBitReverse
                      (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
                      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                      (eBaseDefaultVMul wEmax wMmax (cm + rest)))
                  : FormalRV.Framework.BaseUCom
                      (((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                          + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                        + eBaseDefaultVMul wEmax wMmax (cm + rest))
                        + 2 * (cm + rest)))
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
                                (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax (cm + rest) S.N
                                  (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                                  (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
                                  S.g ginv S.y_inv y_inv_inv)))
                          * (uc_eval (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
                                (1 + 2 * (wEmax + wMmax) + (cm + rest))
                                (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                                (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
                                (by have := params.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
                                (by
                                  have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
                                  have hmul : S.N ≤ 2 ^ cm * S.N :=
                                    Nat.le_mul_of_pos_left S.N (by omega)
                                  have hb := params.hbudget
                                  have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by
                                    rw [Nat.sub_one_mul]; omega
                                  omega)
                                (by unfold totalTC eBaseDefaultVMul; omega))
                              * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest)
                                    + (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                                      + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                                  + 2 * (cm + rest))))))) := by
  have hwEmax := params.hwEmax
  have hb1 : 1 ≤ cm + rest := by have := params.hcm; omega
  have hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m :=
    prefixW_widthsOf (S.ℓ + S.m) wEmax hwEmax
  have hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ :=
    prefixW_widthsOf S.ℓ wEmax hwEmax
  have hwk : ∀ k, k < numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax →
      concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) k ≤ wEmax := by
    intro k hk
    unfold concatWidths
    by_cases hkn : k < numWindows S.ℓ wEmax
    · rw [if_pos hkn]; exact (widthsOf_pos_le S.ℓ wEmax hwEmax k hkn).2
    · rw [if_neg hkn]
      have hkx : k - numWindows S.ℓ wEmax < numWindows (S.ℓ + S.m) wEmax := by omega
      exact (widthsOf_pos_le (S.ℓ + S.m) wEmax hwEmax (k - numWindows S.ℓ wEmax) hkx).2
  -- the oracle enters only as `uc_eval (map_qubits id (toUCom oracle)) * (init·basis0)`; `erw` rewrites the
  -- Bennett-twin oracle stage into the faithful one (via `oracleAction_BennettRev_eq`), reducing to the
  -- faithful capstone.
  erw [oracleAction_BennettRev_eq wEmax wMmax cm rest S.N cm
        (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
        S.g ginv S.y_inv y_inv_inv S.ℓ S.m
        _
        (uc_eval_ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
          (1 + 2 * (wEmax + wMmax) + (cm + rest))
          (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
          params.hcm (by have := params.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
          (by
            have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
            have hmul : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by omega)
            have hb := params.hbudget
            have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by rw [Nat.sub_one_mul]; omega
            omega)
          (by rw [hA, hB]; have := S.h_ℓ; omega)
          (by unfold eBaseDefaultVMul; omega)
          (by unfold totalTC eBaseDefaultVMul; omega))
        (by have := params.hwMmax; have := params.hwEmax; omega) hb1 params.hwMmax hwk S.h_ℓ hA hB]
  exact ehMul_from_zero_prepScratch_success_concrete S wEmax wMmax cm rest ginv y_inv_inv params hnw

end

/-! ## Kernel-cleanliness gates. -/

#verify_clean oracle_BennettRev_acts_eq_on_ehTwoBaseAtMulInitState
#verify_clean oracleAction_BennettRev_eq
#verify_clean ehMul_from_zero_prepScratch_success_concrete_BennettRev

end FormalRV.Audit.GidneyEkera2021.EHGrayBennettPipelineWeld
