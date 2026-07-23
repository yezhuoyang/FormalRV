/-
  FormalRV.Audit.GidneyEkera2021.EHResourceRealMarginal — STEP 2 of the same-object separating assembly.

  The from-|0…0⟩ REAL circuit's per-control marginal EQUALS the wireLayoutInput CORE marginal (over
  `ehTwoBaseAtMulInitState`), for EVERY control `x` — extracted (general in `x`) from the from-zero capstone's
  per-control factoring+strip block: the lifted pipeline (oracle ; bit-reversal ; QFT via `map_qubits id`;
  `permState` via `liftPermLowFix`; `colReindex` via `colReindex_kron_left`) factors past the `2·(cm+rest)` prep
  scratch, and `prob_partial_meas_kron_basis0` strips the clean scratch — so measuring the control register of the
  literal from-|0…0⟩ circuit `uc_eval (ehTwoBaseAtMulInitGateWithScratch …) · basis0 fullDim` equals measuring the
  core pipeline over `ehTwoBaseAtMulInitState`.

  `foldIdealStateAtMul_ehInput_eq_initState` then identifies `ehTwoBaseAtMulInitState` with the RESOURCE fold's
  ideal input `foldIdealStateAtMul (… cFlatV wY nY (ehInput) … 0)`, so the from-zero marginal equals the good-pair
  marginal of (A)'s `φ_core-real`.  This puts `ehTwoBaseWindowedInPlaceReducedFoldAtMul` from |0…0⟩ literally into
  the marginal object that STEP 3 feeds into `resource_multiSeparating_success_ge_of_weighted`.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulFromZeroCapstone
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHResourceRealMarginal

open FormalRV.Framework (uc_eval kron_vec f_to_vec uc_eval_seq_mul)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul cosetBandSwapVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.SQIRPort (map_qubits uc_eval_control_register_circuit_kron_vec)
open FormalRV.BQAlgo (wellTyped_toUCom_of_Gate_WellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep
  (ehTwoBaseAtMulInitState foldIdealStateAtMul_ehInput_eq_initState)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW prefixW_widthsOf widthsOf numWindows prefixW_mono prefixW_concat_high prefixW_succ
   concatWidths mixedScheduleV mixedInvScheduleV widthsOf_pos_le)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (ehWindowInPlaceReducedFoldAtMul_wellTyped)
open FormalRV.Framework (UCom)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse flatControlBitReverse_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist (liftedTwoRegQFT_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess (adapterDim_eqVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (ehTwoBaseWindowedInPlaceReducedFoldAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone
  (ehTwoBaseAtMulInitGateWithScratch uc_eval_ehTwoBaseAtMulInitGateWithScratch
   permState_cosetBandSwap_kron_basis0 colReindex_kron_left liftPermLowFix)
open FormalRV.Audit.GidneyEkera2021.EHMulScratchPrep (prob_partial_meas_kron_basis0)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)

/-- **★★★ STEP 2 (extraction) — the from-|0…0⟩ REAL circuit control marginal = the wireLayoutInput CORE
    marginal**, for EVERY control `x`.  The literal from-|0…0⟩ initialization circuit
    `uc_eval (ehTwoBaseAtMulInitGateWithScratch …) · basis0 fullDim` with the whole pipeline lifted over the
    `2·(cm+rest)` prep scratch, measured on the control register, equals the core pipeline over
    `ehTwoBaseAtMulInitState`.  General in `x` (the factoring never uses `x ∈ goodPairControls`). -/
theorem fromZero_marginal_eq_wireLayout_core
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY ginv y_inv_inv : Nat)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hcm : 0 < cm) (hN : 0 < S.N) (h1N : 1 < S.N)
    (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hstc : totalTC (cm + rest) restDim
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (x : Fin (2 ^ (prefixW wX nX + prefixW wY nY))) :
    FormalRV.SQIRPort.prob_partial_meas
        (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax (cm + rest)))
          * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                (eBaseDefaultVMul wEmax wMmax (cm + rest)))
              * colReindex (adapterDim_eqVMul wEmax wMmax (cm + rest) wY wX nX nY).symm
                  (permState (cosetBandSwapVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
                    (uc_eval (FormalRV.BQAlgo.Gate.toUCom
                        (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
                        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N wY wX nX nY S.g ginv
                          S.y_inv y_inv_inv))
                      * ehTwoBaseAtMulInitState wEmax wMmax (cm + rest) S.N cm wY wX nX nY))))
      = FormalRV.SQIRPort.prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
          (uc_eval (map_qubits (fun q => q)
                (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY)
                  (eBaseDefaultVMul wEmax wMmax (cm + rest)))
              : FormalRV.Framework.BaseUCom
                  (((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest))
                    + 2 * (cm + rest)))
            * (uc_eval (map_qubits (fun q => q)
                  (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                    (eBaseDefaultVMul wEmax wMmax (cm + rest)))
                : FormalRV.Framework.BaseUCom
                    (((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest))
                      + 2 * (cm + rest)))
                * colReindex
                    (congrArg (· + 2 * (cm + rest))
                      (adapterDim_eqVMul wEmax wMmax (cm + rest) wY wX nX nY).symm)
                    (permState
                      (liftPermLowFix
                        (cosetBandSwapVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
                        (2 * (cm + rest)))
                      (uc_eval (map_qubits (fun q => q)
                            (FormalRV.BQAlgo.Gate.toUCom
                              (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
                              (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N
                                wY wX nX nY S.g ginv S.y_inv y_inv_inv)))
                        * (uc_eval (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N restDim
                              wY wX nX nY hb1 hN h1N hbudget2 hstc)
                            * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest)
                                  + (prefixW wY nY + prefixW wX nX)) + 2 * (cm + rest))))))) := by
  have hA : prefixW wX nX = S.ℓ + S.m := by
    rw [hwX, hnXeq]; exact prefixW_widthsOf (S.ℓ + S.m) wEmax hwEmax
  have hB : prefixW wY nY = S.ℓ := by rw [hwY, hnYeq]; exact prefixW_widthsOf S.ℓ wEmax hwEmax
  have hLX : 0 < prefixW wX nX := by rw [hA]; have := S.h_ℓ; omega
  have hLY : 0 < prefixW wY nY := by rw [hB]; exact S.h_ℓ
  have hLe : 0 < prefixW wY nY + prefixW wX nX := by omega
  have hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax := by
    intro k hk
    unfold concatWidths
    by_cases hkn : k < nY
    · rw [if_pos hkn, hwY]
      exact (widthsOf_pos_le S.ℓ wEmax hwEmax k (hnYeq ▸ hkn)).2
    · rw [if_neg hkn, hwX]
      have hkx : k - nY < numWindows (S.ℓ + S.m) wEmax := by rw [← hnXeq]; omega
      exact (widthsOf_pos_le (S.ℓ + S.m) wEmax hwEmax (k - nY) hkx).2
  have hOracleWT : UCom.WellTyped
      (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
      (FormalRV.BQAlgo.Gate.toUCom
        (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N wY wX nX nY S.g ginv
          S.y_inv y_inv_inv)) :=
    wellTyped_toUCom_of_Gate_WellTyped _ _
      (ehWindowInPlaceReducedFoldAtMul_wellTyped wEmax wMmax (cm + rest) S.N
        (prefixW wY nY + prefixW wX nX) (nY + nX)
        (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX)) (concatWidths wY wX nY)
        (mixedScheduleV S.g S.y_inv (concatWidths wY wX nY) nY)
        (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY) hwEM hb1 hwMmax hwC
        (fun k hk => by
          rw [← prefixW_succ (concatWidths wY wX nY) k]
          calc prefixW (concatWidths wY wX nY) (k + 1)
              ≤ prefixW (concatWidths wY wX nY) (nY + nX) :=
                prefixW_mono (concatWidths wY wX nY) (by omega)
            _ = prefixW wY nY + prefixW wX nX := prefixW_concat_high wY wX nY nX)
        (le_of_eq rfl))
  have hBitRevWT : UCom.WellTyped
      ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest))
      (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax (cm + rest))) :=
    flatControlBitReverse_wellTyped (prefixW wX nX) (prefixW wY nY)
      (eBaseDefaultVMul wEmax wMmax (cm + rest)) (by omega)
  have hQFTWT : UCom.WellTyped
      ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest))
      (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax (cm + rest))) :=
    liftedTwoRegQFT_wellTyped (prefixW wX nX) (prefixW wY nY)
      (eBaseDefaultVMul wEmax wMmax (cm + rest)) hLX hLY
  have hcr : expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX)
      = (prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest) :=
    (adapterDim_eqVMul wEmax wMmax (cm + rest) wY wX nX nY).symm
  have hcrS : expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX) + 2 * (cm + rest)
      = ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest)) + 2 * (cm + rest) := by
    rw [hcr]
  -- rewrite the from-|0…0⟩ init input to `ehState ⊗ scratch` (Deliverable B), then factor + strip.
  rw [uc_eval_ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N restDim wY wX nX nY
        hcm hb1 hN h1N hbudget2 hLe hdim hstc]
  erw [uc_eval_control_register_circuit_kron_vec
        (FormalRV.BQAlgo.Gate.toUCom
          (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
          (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N wY wX nX nY S.g ginv
            S.y_inv y_inv_inv))
        hOracleWT (ehTwoBaseAtMulInitState wEmax wMmax (cm + rest) S.N cm wY wX nX nY)
        (basis0 (2 * (cm + rest)))]
  rw [permState_cosetBandSwap_kron_basis0 wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX)
        (2 * (cm + rest))]
  rw [colReindex_kron_left hcr hcrS]
  rw [uc_eval_control_register_circuit_kron_vec
        (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax (cm + rest)))
        hBitRevWT
        (colReindex hcr
          (permState (cosetBandSwapVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
            (uc_eval (FormalRV.BQAlgo.Gate.toUCom
                (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
                (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N wY wX nX nY S.g ginv
                  S.y_inv y_inv_inv))
              * ehTwoBaseAtMulInitState wEmax wMmax (cm + rest) S.N cm wY wX nX nY)))
        (basis0 (2 * (cm + rest)))]
  rw [uc_eval_control_register_circuit_kron_vec
        (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax (cm + rest)))
        hQFTWT
        (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
              (eBaseDefaultVMul wEmax wMmax (cm + rest)))
          * colReindex hcr
              (permState (cosetBandSwapVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
                (uc_eval (FormalRV.BQAlgo.Gate.toUCom
                    (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
                    (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N wY wX nX nY S.g
                      ginv S.y_inv y_inv_inv))
                  * ehTwoBaseAtMulInitState wEmax wMmax (cm + rest) S.N cm wY wX nX nY)))
        (basis0 (2 * (cm + rest)))]
  exact (prob_partial_meas_kron_basis0 (prefixW wX nX + prefixW wY nY)
    ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest)) (2 * (cm + rest))
    x.val (Nat.le_add_right _ _) x.isLt _).symm

#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealMarginal.fromZero_marginal_eq_wireLayout_core

end FormalRV.Audit.GidneyEkera2021.EHResourceRealMarginal
