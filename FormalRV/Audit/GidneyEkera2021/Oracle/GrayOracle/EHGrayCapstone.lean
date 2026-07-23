/-
  FormalRV.Audit.GidneyEkera2021.EHGrayCapstone
  ════════════════════════════════════════════════════════════════════════════
  The from-|0…0⟩ Ekerå–Håstad success capstone RE-INSTANTIATED on the Gray-code optimized oracle.

  The faithful capstone `ehMul_from_zero_prepScratch_success_concrete` (EHMulConcreteCapstone.lean:106) runs the
  LITERAL `ehTwoBaseWindowedInPlaceReducedFoldAtMul` oracle; here we carry the SAME `≥ 1/8 − 2·(nY+nX)·√(…)`
  success bound to the `_Gray` oracle (`2·(2^w − 1)` Toffolis/read instead of `2·w·2^w`), by the STATE-EQUALITY
  route: the oracle enters ONLY as `uc_eval (map_qubits id (toUCom oracle)) * (uc_eval init * basis0)`, the init
  factors as a CLEAN `kron(ehTwoBaseAtMulInitState, basis0(scratch))`, and the oracle acts on the core alone
  (`uc_eval_control_register_circuit_kron_vec`, scratch passes through).  On the core, the Gray oracle acts
  IDENTICALLY to the faithful one — this is exactly (b)-final `…_Gray_acts_eq_on_foldIdealState` transported to
  `ehTwoBaseAtMulInitState` via `foldIdealStateAtMul_ehInput_eq_initState`.

  ⚠️ SAME vs CHEAPER: the from-|0…0⟩ success bound and the assumption bundle are the SAME as the faithful
  capstone; only the T-count is cheaper (the `_Gray` oracle, `2·(2^w − 1)` per read, witness 241 472 T vs the
  faithful 1 248 128 T — see EHGrayOracle.(d)).  This is the genuine end-to-end resource win.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayOracle.EHGrayOracle
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulConcreteCapstone
namespace FormalRV.Audit.GidneyEkera2021.EHGrayCapstone

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Audit.GidneyEkera2021.EHGrayOracle
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (foldIdealStateAtMul ehTwoBaseWindowedInPlaceReducedFoldAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep (ehTwoBaseAtMulInitState foldIdealStateAtMul_ehInput_eq_initState)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (expTopIdxVMul expTopIdxVMul_eq)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW concatWidths mixedScheduleV
  prefixW_succ prefixW_mono prefixW_concat_high)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.SQIRPort (uc_eval_control_register_circuit_kron_vec map_qubits)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone
  (ehTwoBaseAtMulInitGateWithScratch uc_eval_ehTwoBaseAtMulInitGateWithScratch liftPermLowFix)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone
  (ehMul_from_zero_prepScratch_success_concrete EHMulConcreteSideConditions)
-- Statement-transcription opens (mirror EHMulConcreteCapstone so the conclusion type is written verbatim).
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

/-- **★ CORE state-equality: the Gray oracle acts IDENTICALLY to the faithful oracle on the from-|0…0⟩ core
    state `ehTwoBaseAtMulInitState`.**  This is (b)-final `…_Gray_acts_eq_on_foldIdealState` transported to the
    init state: `ehTwoBaseAtMulInitState = foldIdealStateAtMul … 0` (via `foldIdealStateAtMul_ehInput_eq_initState`,
    at the EH exponent input `ehInput ℓ m`), then (b)-final. -/
theorem oracle_Gray_acts_eq_on_ehTwoBaseAtMulInitState
    (wEmax wMmax bits N cm : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv ℓ m : Nat)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmaxPos : 0 < wMmax)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hℓ : 0 < ℓ) (hA : prefixW wX nX = ℓ + m) (hB : prefixW wY nY = ℓ) :
    uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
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
  exact ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_acts_eq_on_foldIdealState wEmax wMmax bits N
    (prefixW wY nY + prefixW wX nX) cm wY wX nX nY g ginv y_inv y_inv_inv
    (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (cFlatV wY nY (ehInput ℓ m)) 0 hwEM hb1 hwMmaxPos hwk hkfit

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayCapstone.oracle_Gray_acts_eq_on_ehTwoBaseAtMulInitState

/-- **★ The oracle-STAGE action is identical for the Gray and faithful oracle** on any state that factors as the
    clean `kron(ehTwoBaseAtMulInitState, basis0(scratch))` (the from-|0…0⟩ init state, kept abstract via `hψ` so
    the init gate need not be transcribed).  Both oracles factor onto the core via
    `uc_eval_control_register_circuit_kron_vec` (scratch passes through); on the core they agree by the CORE
    state-equality `oracle_Gray_acts_eq_on_ehTwoBaseAtMulInitState`. -/
theorem oracleAction_Gray_eq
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
            (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray wEmax wMmax (cm + rest) N wY wX nX nY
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
  have hwtG := wellTyped_toUCom_of_Gate_WellTyped
      (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX)) _
      (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray_wellTyped wEmax wMmax (cm + rest) N wY wX nX nY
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
  rw [uc_eval_control_register_circuit_kron_vec _ hwtG _ _,
      uc_eval_control_register_circuit_kron_vec _ hwtF _ _,
      oracle_Gray_acts_eq_on_ehTwoBaseAtMulInitState wEmax wMmax (cm + rest) N cm' wY wX nX nY
        g ginv y_inv y_inv_inv ℓ m hwEM hb1 hwMmaxPos hwk hℓ hA hB]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayCapstone.oracleAction_Gray_eq

/-- **★★★ THE GRAY-CODE from-|0…0⟩ EH SUCCESS CAPSTONE.**  Character-for-character the faithful
    `ehMul_from_zero_prepScratch_success_concrete` (EHMulConcreteCapstone.lean:106), with the LITERAL
    `ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray` oracle in place of the faithful one — SAME
    `≥ 1/8 − 2·(nY+nX)·√(4·(2·mulNumWin/2^cm))` success bound, SAME assumption bundle
    (`EHMulConcreteSideConditions` + `EHNoWrap`).  Proof: rewrite the oracle stage via `oracleAction_Gray_eq`
    (the Gray oracle acts identically on the clean-kron init state — (b)-final transported to
    `ehTwoBaseAtMulInitState`), then `exact` the faithful capstone.  The end-to-end success now holds at the
    cheaper `2·(2^w − 1)`-Toffoli-per-read count (witness 241 472 T vs the faithful 1 248 128 T; see
    EHGrayOracle.(d)). -/
theorem ehMul_from_zero_prepScratch_success_concrete_Gray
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
                                (ehTwoBaseWindowedInPlaceReducedFoldAtMul_Gray wEmax wMmax (cm + rest) S.N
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
  -- The oracle enters only as `uc_eval (map_qubits id (toUCom oracle)) * (init·basis0)`; `erw` rewrites the
  -- Gray oracle stage into the faithful one (via `oracleAction_Gray_eq`; `erw` tolerates the `expTopIdxVMul`
  -- vs `eBaseDefaultVMul + Le` dim-form mismatch), reducing the goal to the faithful capstone.
  erw [oracleAction_Gray_eq wEmax wMmax cm rest S.N cm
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

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayCapstone.ehMul_from_zero_prepScratch_success_concrete_Gray

end FormalRV.Audit.GidneyEkera2021.EHGrayCapstone
