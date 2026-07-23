/-
  FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySuccess
  ═══════════════════════════════════════════════════════════════════════════════
  THE COUNT-OPTIMAL measured-UNARY EH measured-density SUCCESS theorem.

  R4.4 (`EHMeasuredUnaryPipeline`) proved `measuredUnaryPipeline_channel` :
      `c_eval (measuredUnaryPipeline S …) (pureDensity (basis0 fullDim))
         = pureDensity (colReindex (…).symm (phiTwin S …))`
  — the SAME `phiTwin` (imported from `EHGrayBennettMeasuredDensity`) that the ALREADY-CLOSED Bennett
  success capstone `ehMul_from_zero_measured_density_success_BennettRev` consumes.

  This file transports that success onto the count-optimal measured-UNARY pipeline: a BYTE-MIRROR of
  the Bennett success capstone with

      `measuredBennettPipeline          → measuredUnaryPipeline`  (R4.4 D3)
      `measuredBennettPipeline_channel  → measuredUnaryPipeline_channel`  (R4.4 D5)

  and EVERYTHING ELSE (`phiTwin`, `phiTwin_success`, `prob_partial_meas_colReindex`,
  `good_outcome_density_transport`, `fullDim_eq_Bdim`) IDENTICAL and reused verbatim.  Because
  `measuredUnaryPipeline_channel` has the SAME RHS (the same `phiTwin`), `good_outcome_density_transport`
  fires identically and `phiTwin_success` (unchanged, rests on `EHNoWrap`) closes the residual.

  The LHS success bound is IDENTICAL to the Bennett capstone (`≥ 1/8 − 2·(nY+nX)·√(…)`), and the
  theorem rests on `EHNoWrap` + the `params` side-conditions ONLY (no A2, no new axiom).

  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnaryPipeline
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettMeasuredDensity
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySuccess

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Framework (uc_eval kron_vec)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (expTopIdxVMul eBaseDefaultVMul cosetBandSwapVMul)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.EHBennettOracleWeld (good_outcome_density_transport)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (goodPairControls)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Shor.MeasuredQPE (pureDensity partialMeasDensity)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity
  (phiTwin phiTwin_success prob_partial_meas_colReindex fullDim_eq_Bdim wSched gSched cSched)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline
  (measuredUnaryPipeline measuredUnaryPipeline_channel)

noncomputable section

/-! ### §1. THE HEADLINE — the measured-UNARY measured-density EH success theorem. -/

-- **★★★ THE FINAL COUNT-OPTIMAL MEASURED-UNARY MEASURED-DENSITY EH SUCCESS THEOREM.**  A BYTE-MIRROR of
-- `ehMul_from_zero_measured_density_success_BennettRev`, with the oracle stage swapped from the
-- Gray/Bennett pipeline (`measuredBennettPipeline`) to the COUNT-OPTIMAL measured-UNARY pipeline
-- (`measuredUnaryPipeline`, R4.4 D3).  The LHS success bound `≥ 1/8 − 2·(nY+nX)·√(…)` is IDENTICAL,
-- and the RHS is the SAME good-outcome Born mass over the EH `goodPairControls` — but on the literal
-- `c_eval (measuredUnaryPipeline S …) (pureDensity (basis0 fullDim))`.  Assembled EXACTLY as the
-- Bennett capstone: `good_outcome_density_transport` (transport across the pure channel), the channel
-- equality `measuredUnaryPipeline_channel` (R4.4 D5 — SAME RHS `phiTwin`), the reversible twin capstone
-- bound `phiTwin_success` (unchanged, rests on `EHNoWrap`), and `prob_partial_meas_colReindex` (the
-- control marginal is invariant under the dimension regrouping).  Rests on `EHNoWrap` + `params` only.
set_option maxHeartbeats 1000000 in
theorem ehMul_from_zero_measured_density_success_MeasuredUnary
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hnw : EHNoWrap S) :
    (1 / 8 : ℝ) - 2 * (↑(numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax))
        * Real.sqrt (4 * (1 * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S
            (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
          FormalRV.Shor.MeasuredQPE.partialMeasDensity
            (2 ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
              + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))) x.val
            (FormalRV.Framework.BaseCom.c_eval
              (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
              (FormalRV.Shor.MeasuredQPE.pureDensity
                (basis0 (expTopIdxVMul wEmax wMmax (cm + rest)
                  (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                    + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
                  + 2 * (cm + rest))))) := by
  have hwEmax := params.hwEmax
  have hk : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
        + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
      ≤ expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        + 2 * (cm + rest) := by unfold expTopIdxVMul; omega
  refine good_outcome_density_transport hk _
    (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
    (FormalRV.Shor.MeasuredQPE.pureDensity
      (basis0 (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        + 2 * (cm + rest))))
    (colReindex (fullDim_eq_Bdim wEmax wMmax (cm + rest)
        (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))).symm
      (phiTwin S wEmax wMmax cm rest ginv y_inv_inv params)) _
    (measuredUnaryPipeline_channel S wEmax wMmax cm rest ginv y_inv_inv params) ?_
  -- the reversible Born mass on `colReindex … phiTwin` = that on `phiTwin` (marginal invariant), ≥ bound.
  rw [Finset.sum_congr rfl (fun x _ =>
    prob_partial_meas_colReindex
      (fullDim_eq_Bdim wEmax wMmax (cm + rest)
        (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))).symm
      (phiTwin S wEmax wMmax cm rest ginv y_inv_inv params) x.val)]
  exact phiTwin_success S wEmax wMmax cm rest ginv y_inv_inv params hnw

end -- noncomputable section

/-! ### §2. Kernel-cleanliness certificate. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySuccess.ehMul_from_zero_measured_density_success_MeasuredUnary

end FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySuccess
