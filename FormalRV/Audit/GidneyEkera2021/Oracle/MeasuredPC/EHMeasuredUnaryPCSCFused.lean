/-
  FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSCFused
  ════════════════════════════════════════════════════════════════════════════
  THE FUSED PC + SEMI-CLASSICAL CIRCUIT.

  Gap-B residual so far: `P_meas_PC_SC := P_meas_SC` was DEFINITIONALLY the FLAT-oracle
  semi-classical marginal, linked to the PC √-oracle by PROVEN marginal equalities — but NOT
  ONE syntactic circuit carrying both the paper √-unlookup MEASURED oracle AND the paper
  semi-classical (measure-and-feed-forward) QFT `scTwoRegIQFT`.

  This file collapses that residual into a SINGLE LITERAL fused `BaseCom`
  `measuredUnaryPipelineSplitPCSC`:

      init ; PC-√-unlookup-MEASURED-oracle ; embedU U_post_preQFT ; scTwoRegIQFT

  whose ORACLE stage is the SAME `ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC`
  as `pipelinePCOracle`, and whose QFT stage is the paper semi-classical `scTwoRegIQFT`.
  We then prove the UNIFIED factoring + √-count theorem on THAT single object.

  ── THE FUSION (why it's sound, all pieces REUSED) ────────────────────────────
  `U_post = swap ; (dimcast) (bitReverse ; QFT)` puts the coherent `liftedTwoRegQFT` as the LAST
  unitary factor.  We DROP that last factor:

      U_post_preQFT := swap ; (dimcast) bitReverse

  so `init ; PC-oracle ; embedU U_post_preQFT` produces `pureDensity (colReindex … phiPreQFT)` — the
  PRE-QFT vector (this reuses the EXACT PC channel reduction
  `measuredUnarySplitPC_pipeline_channel_reduction`, with `U_post := U_post_preQFT`, `φ_twin :=
  colReindex(…).symm phiPreQFT`, and a `h_post_preQFT` obtained by dropping the QFT from the PC
  channel's own `h_post`).  Appending the LITERAL paper semi-classical `scTwoRegIQFT` (transported by
  a dim-cast to the pipeline dim) and taking the control Born marginal is EXACTLY `P_meas_SC`
  (= `P_meas_PC_SC` = `P_meas_PC`), by the PROVEN literal-object SC Born marginal
  `scTwoRegIQFT_partialMeasDensity_eq` — NO fiat, NO re-derivation.

  NUMERICALLY VALIDATED (.recycle_design/validate_fused_pc_sc.py, ALL PASS): the Griffiths–Niu
  deferral is EXACT and fusing a measured disjoint oracle with the QFT preserves the control marginal.

  RESTS ON `EHNoWrap` (sole analytic gap) + the SAME mechanical/regime/RSA/count side-conditions —
  the fusion adds NOTHING analytically.  NO `sorry`/`native_decide`/new axiom.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.MeasuredPC.EHMeasuredUnaryPCSemiClassical
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSCFused

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Framework (uc_eval kron_vec BaseUCom uc_eval_seq uc_eval_seq_mul)
open FormalRV.SQIRPort (map_qubits)
open FormalRV.Shor.MeasuredQPE (pureDensity partialMeasDensity)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex colReindex_eq_cast)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW concatWidths widthsOf numWindows prefixW_widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
  (eBaseDefaultVMul expTopIdxVMul cosetBandSwapVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess (adapterDim_eqVMul)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples ehMultiRecover)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Resource (comRVecComponentwiseUpper)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity
  (U_post fullDim_eq_Bdim phiTwin swapGateVMul uc_eval_U_post_action wSched gSched cSched)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone
  (ehTwoBaseAtMulInitGateWithScratch liftPermLowFix)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT (scTwoRegIQFT)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical
  (regA regB phiPreQFT phiTwin_factor P_meas_SC P_meas_SC_eq_P_meas
   scTwoRegIQFT_partialMeasDensity_eq)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC
  (P_meas_PC P_meas_PC_eq_P_meas pipelinePCOracle perLookupPCFixupToffoli
   measuredUnaryPipelineSplitPC measuredUnarySplitPC_pipeline_channel_reduction
   ge2021_measuredUnaryPC_factors_at_paper_count
   ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSemiClassical
  (P_meas_PC_SC P_meas_PC_SC_eq_P_meas_PC ge2021_measuredUnaryPCSC_factors_at_paper_count)
open Matrix

noncomputable section

/-! ### §0 — density dim-cast helper. -/

/-- **The density-`▸`-transport of a `BaseCom`, under `partialMeasDensity`.**  For a dimension
    equality `h : A = B`, running the `▸`-transported circuit `h ▸ c : BaseCom B` on `pureDensity v`
    and taking a partial-measurement Born probability equals: running `c : BaseCom A` on
    `pureDensity` of the reindexed vector `colReindex h.symm v`.  `subst h`-then-`rfl` (colReindex is
    the identity at `rfl`). -/
theorem partialMeasDensity_c_eval_dimcast {A B : Nat} (m x : Nat) (h : A = B) (c : FormalRV.Framework.BaseCom A)
    (v : Matrix (Fin (2 ^ B)) (Fin 1) ℂ) :
    partialMeasDensity m x (FormalRV.Framework.BaseCom.c_eval (h ▸ c) (pureDensity v))
      = partialMeasDensity m x
          (FormalRV.Framework.BaseCom.c_eval c (pureDensity (colReindex h.symm v))) := by
  subst h; rfl

/-- **`colReindex` composition.**  Two consecutive `colReindex`es along `h1 : A = B`, `h2 : B = C`
    compose to a single `colReindex` along `h1.trans h2`.  `subst`-then-`rfl`. -/
theorem colReindex_trans {A B C : Nat} (h1 : A = B) (h2 : B = C)
    (v : Matrix (Fin (2 ^ A)) (Fin 1) ℂ) :
    colReindex h2 (colReindex h1 v) = colReindex (h1.trans h2) v := by
  subst h1; subst h2; rfl

/-! ### §1 — D1: `U_post_preQFT` and the QFT-drop factorization. -/

/-- **D1 — `U_post_preQFT`.**  `U_post` with the FINAL `liftedTwoRegQFT` factor DROPPED:
    `swap ; (dimension-cast-transported) bitReverse`.  Byte-mirror of `U_post`
    (`EHGrayBennettMeasuredDensity.U_post`) minus the trailing QFT. -/
def U_post_preQFT (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ) (nX nY scratch : Nat) :
    BaseUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) + scratch) :=
  UCom.seq
    (map_qubits (fun q => q)
      (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
        (swapGateVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))))
    ((fullDim_eq_Bdim wEmax wMmax bits wY wX nX nY scratch).symm ▸
      (map_qubits (fun q => q)
        (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
        : BaseUCom (((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax bits) + scratch)))

/-- **D1 (action).**  The `U_post_preQFT` action, decomposed: swap, then the `colReindex`
    dimension regrouping to `Bdim`, then bit-reverse (at `Bdim`), then `colReindex` back to
    `fullDim`.  Mirror of `uc_eval_U_post_action` minus the QFT.  Direct `uc_eval_seq_mul` +
    `uc_eval_dimcast_mul` unfold. -/
theorem uc_eval_U_post_preQFT_action (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ) (nX nY scratch : Nat)
    (X : Matrix
      (Fin (2 ^ (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) + scratch))) (Fin 1) ℂ) :
    uc_eval (U_post_preQFT wEmax wMmax bits wY wX nX nY scratch) * X
      = colReindex (fullDim_eq_Bdim wEmax wMmax bits wY wX nX nY scratch).symm
          (uc_eval (map_qubits (fun q => q)
                (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
                : BaseUCom (((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax bits) + scratch))
            * colReindex (fullDim_eq_Bdim wEmax wMmax bits wY wX nX nY scratch)
                (uc_eval (map_qubits (fun q => q)
                    (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                      (swapGateVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX)))) * X)) := by
  unfold U_post_preQFT
  rw [uc_eval_seq_mul,
      FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared.uc_eval_dimcast_mul
        (fullDim_eq_Bdim wEmax wMmax bits wY wX nX nY scratch).symm]
  rfl

/-! ### §2 — D1b: the PRE-QFT h_post (`uc_eval U_post_preQFT · twinOut = colReindex phiPreQFT`).

    Mirror of `measuredUnaryPipelineSplitPC_channel`'s internal `h_post`, dropping the FINAL QFT.
    The swap → oracle-image → colReindex → bitReverse chain is REUSED verbatim; the ONLY change is
    that the FINAL factor of `phiPreQFT` is `uc_eval bitReverse` (not `uc_eval (seq bitReverse QFT)`). -/

open FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity
  (permState_liftPermLowFix_cosetBandSwap_eq_uc_eval_lifted)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel
  (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettValueWeld
  (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettDensityPipeline (uc_eval_map_qubits_id_toUCom_eq)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.SQIRPort (uc_eval_control_register_circuit_kron_vec)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (foldIdealStateAtMul)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)

/-- **★ D1b — THE PRE-QFT h_post.**  Acting with `U_post_preQFT` on the twin-oracle image of the
    fold state equals `colReindex (fullDim_eq_Bdim).symm` of the SEMI-CLASSICAL template's PRE-QFT
    vector `phiPreQFT`.  Byte-mirror of the PC pipeline channel's `h_post`, dropping the trailing
    coherent QFT (so the outer factor is `uc_eval bitReverse`, not `uc_eval (seq bitReverse QFT)`). -/
theorem h_post_preQFT (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hb1 : 1 ≤ cm + rest)
    (hwk : ∀ k, k < numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax →
        concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) k ≤ wEmax)
    (hkfit : ∀ k, k < numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax →
        prefixW (concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)) k
          + concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) k
          ≤ prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
    (h_init :
      uc_eval (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
            (1 + 2 * (wEmax + wMmax) + (cm + rest))
            (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
            (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
            (by have := params.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
            (by
              have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
              have hmul : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by have := params.hcm; omega)
              have hb := params.hbudget
              have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by rw [Nat.sub_one_mul]; omega
              omega)
            (by unfold totalTC eBaseDefaultVMul; omega))
        * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest)
              + (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
            + 2 * (cm + rest))
      = kron_vec (foldIdealStateAtMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            S.N cm (wSched S wEmax) (gSched S wEmax) (cSched S wEmax) 0)
          (basis0 (2 * (cm + rest)))) :
    uc_eval (U_post_preQFT wEmax wMmax (cm + rest) (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest)))
      * (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            + 2 * (cm + rest))
            (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax (cm + rest) S.N
              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv))
          * kron_vec (foldIdealStateAtMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)) S.N cm
              (wSched S wEmax) (gSched S wEmax) (cSched S wEmax) 0)
              (basis0 (2 * (cm + rest))))
      = colReindex (fullDim_eq_Bdim wEmax wMmax (cm + rest)
            (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
            (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))).symm
          (phiPreQFT S wEmax wMmax cm rest ginv y_inv_inv params) := by
  set oracleBR := ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax (cm + rest) S.N
      (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv with horacleBR
  set fold := foldIdealStateAtMul wEmax wMmax (cm + rest)
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)) S.N cm
      (wSched S wEmax) (gSched S wEmax) (cSched S wEmax) 0 with hfold
  have hwtBR : UCom.WellTyped (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
      (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) oracleBR) :=
    FormalRV.BQAlgo.wellTyped_toUCom_of_Gate_WellTyped _ _
      (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_wellTyped
        wEmax wMmax (cm + rest) S.N
        (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        (expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
        (by have := params.hwMmax; have := params.hwEmax; omega) hb1 params.hwMmax
        (fun k hk => hwk k hk) (fun k hk => hkfit k hk) (le_refl _))
  set A := uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) oracleBR) * fold with hAdef
  -- (1) the oracle image kron-factors through the scratch: `uc_eval(map_qubits id oracleBR) · kron(fold,·) = kron(A,·)`.
  have hOracleKron :
      uc_eval (map_qubits (fun q => q)
            (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) oracleBR)
          : BaseUCom (expTopIdxVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
              + 2 * (cm + rest)))
          * (kron_vec fold (basis0 (2 * (cm + rest))))
        = kron_vec A (basis0 (2 * (cm + rest))) := by
    rw [hAdef, uc_eval_control_register_circuit_kron_vec _ hwtBR fold (basis0 (2 * (cm + rest)))]
  -- (2) the swap gate = permState liftPermLowFix cosetBandSwap.
  have hSwap :
      uc_eval (map_qubits (fun q => q)
            (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
              (swapGateVMul wEmax wMmax (cm + rest)
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                  + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))))
          * (kron_vec A (basis0 (2 * (cm + rest))))
        = permState
            (liftPermLowFix
              (cosetBandSwapVMul wEmax wMmax (cm + rest)
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                  + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) (2 * (cm + rest)))
            (kron_vec A (basis0 (2 * (cm + rest)))) :=
    (permState_liftPermLowFix_cosetBandSwap_eq_uc_eval_lifted
      wEmax wMmax (cm + rest)
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
      (2 * (cm + rest)) A (basis0 (2 * (cm + rest)))).symm
  -- (3) the full-dim oracle (no map_qubits wrapper) on the kron.
  have hOracleFull :
      uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            + 2 * (cm + rest)) oracleBR)
          * kron_vec fold (basis0 (2 * (cm + rest)))
        = kron_vec A (basis0 (2 * (cm + rest))) := by
    rw [← uc_eval_map_qubits_id_toUCom_eq
          (expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
          (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            + 2 * (cm + rest)) oracleBR]
    exact hOracleKron
  -- (4) phiPreQFT, re-expressed WITHOUT the QFT (bitReverse is the LAST factor).
  have hphiPre : phiPreQFT S wEmax wMmax cm rest ginv y_inv_inv params
      = uc_eval (map_qubits (fun q => q)
            (flatControlBitReverse
              (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
              (eBaseDefaultVMul wEmax wMmax (cm + rest)))
          : BaseUCom (((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
              + eBaseDefaultVMul wEmax wMmax (cm + rest)) + 2 * (cm + rest)))
          * colReindex (fullDim_eq_Bdim wEmax wMmax (cm + rest)
              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest)))
            (permState
              (liftPermLowFix
                (cosetBandSwapVMul wEmax wMmax (cm + rest)
                  (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                    + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) (2 * (cm + rest)))
              (uc_eval (map_qubits (fun q => q)
                    (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
                      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) oracleBR))
                * kron_vec fold (basis0 (2 * (cm + rest))))) := by
    rw [horacleBR, hfold]
    unfold phiPreQFT
    rw [h_init]
    rfl
  -- assemble.
  -- the inner equality (swap on the oracle-image = permState on the oracle-image), from hSwap ∘ hOracleKron.
  have hcore : uc_eval (map_qubits (fun q => q)
          (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
            (swapGateVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))))
        * kron_vec A (basis0 (2 * (cm + rest)))
      = permState
          (liftPermLowFix
            (cosetBandSwapVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) (2 * (cm + rest)))
          (uc_eval (map_qubits (fun q => q)
                (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
                  (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                    + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) oracleBR))
            * kron_vec fold (basis0 (2 * (cm + rest)))) :=
    hSwap.trans (congrArg _ hOracleKron.symm)
  rw [uc_eval_U_post_preQFT_action, hOracleFull, hphiPre]
  -- both sides = colReindex(…).symm (bitReverse · colReindex(…)(inner)); close by congrArg through the inner eq.
  exact congrArg _ (congrArg _ (congrArg _ hcore))

/-! ### §3 — D2: THE FUSED PC + SEMI-CLASSICAL CIRCUIT.

    ONE literal `BaseCom` = `init ; PC-√-unlookup-MEASURED-oracle ; embedU U_post_preQFT ; scTwoRegIQFT`.
    The ORACLE stage is the SAME `ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC` as
    `pipelinePCOracle`; the QFT stage is the paper semi-classical `scTwoRegIQFT`, transported by a
    dim-cast to the pipeline dim `Dpipe = expTopIdxVMul … + 2·(cm+rest)`. -/

/-- The dim-cast between the SC QFT's native dim `(regA+regB)+(eBase+2scr)` and the pipeline dim
    `Dpipe`.  `fullDim_eq_Bdim` (adapterDim) ∘ `hassoc` (associativity). -/
theorem qftCast (S : EHWeldSetting) (wEmax wMmax cm rest : Nat) :
    (regA S wEmax + regB S wEmax)
        + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
      = expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
          + 2 * (cm + rest) := by
  unfold regA regB expTopIdxVMul eBaseDefaultVMul
  omega

/-- **★★★ D2 — THE FUSED PC + SEMI-CLASSICAL CIRCUIT.**  ONE literal `BaseCom`:

      init ; PC-√-unlookup-MEASURED-oracle ; embedU U_post_preQFT ; scTwoRegIQFT

    The oracle stage (2nd) is `ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC` — BYTE-identical
    to `pipelinePCOracle`; the QFT stage (4th) is the paper semi-classical `scTwoRegIQFT` (measure-and-
    feed-forward), transported to `Dpipe` by `qftCast`.  The init + oracle stages are BYTE-identical to
    `measuredUnaryPipelineSplitPC`; only `embedU U_post` is REPLACED by `embedU U_post_preQFT ; scTwoRegIQFT`. -/
def measuredUnaryPipelineSplitPCSC (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    FormalRV.Framework.BaseCom
      (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        + 2 * (cm + rest)) :=
  Com.useq
    (Com.useq (Com.useq
      (Com.embedU (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
          (1 + 2 * (wEmax + wMmax) + (cm + rest))
          (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
          (by have := params.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
          (by
            have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
            have hmul : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by have := params.hcm; omega)
            have hb := params.hbudget
            have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by rw [Nat.sub_one_mul]; omega
            omega)
          (by unfold totalTC eBaseDefaultVMul; omega)))
      -- ── the PC √-unlookup MEASURED oracle (SAME as `pipelinePCOracle`) ──
      (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC
        (expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)) + 2 * (cm + rest))
        wEmax wMmax (cm + rest) S.N (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv))
      -- ── the pre-QFT unitary glue (swap ; bitReverse), NO QFT ──
      (Com.embedU (U_post_preQFT wEmax wMmax (cm + rest)
        (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest)))))
    -- ── the PAPER SEMI-CLASSICAL (measure-and-feed-forward) QFT `scTwoRegIQFT`, cast to Dpipe ──
    (qftCast S wEmax wMmax cm rest ▸
      scTwoRegIQFT (regA S wEmax) (regB S wEmax)
        (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)))

/-! ### §4 — D3: THE FUSED CHANNEL MARGINAL = `P_meas_PC_SC` (= `P_meas_PC`).

    For each good control `x`, the LITERAL fused circuit's control Born marginal at the canonical joint
    control `pairIdx x` EQUALS the SEMI-CLASSICAL PC marginal `P_meas_PC_SC x`.  Chain:
      c_eval fused = c_eval (QFT-stage) ∘ c_eval (init ; oracle ; embedU U_post_preQFT)  [c_eval_useq]
        (inner) = pureDensity (colReindex(fullDim_eq_Bdim).symm phiPreQFT)  [PC reduction + h_post_preQFT]
      QFT-stage = qftCast ▸ scTwoRegIQFT  ⇒  marginal = partialMeasDensity(scTwoRegIQFT)(colReindex hassoc phiPreQFT)
        [partialMeasDensity_c_eval_dimcast + colReindex_trans]
      = P_meas_SC x = P_meas_PC_SC x.  REUSES the oracle push + SC marginal, NO re-derivation. -/

open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep (foldIdealStateAtMul_ehInput_eq_initState)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone (uc_eval_ehTwoBaseAtMulInitGateWithScratch)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW_succ prefixW_mono prefixW_concat_high widthsOf_pos_le)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone (pairIdx)
open FormalRV.Framework.BaseCom (c_eval_useq)

noncomputable section

/-- **★★★ D3 — THE FUSED CHANNEL MARGINAL.**  For each good control `x`, the LITERAL fused circuit
    `measuredUnaryPipelineSplitPCSC` (paper √-unlookup oracle + paper semi-classical `scTwoRegIQFT`)'s own
    control Born marginal at `pairIdx x` EQUALS the SEMI-CLASSICAL PC marginal `P_meas_PC_SC x`
    (= `P_meas_PC x`).  Rests on `EHNoWrap`-free mechanical side-conditions + `2^wEmax ≤ cm+rest`. -/
theorem fused_channel_marginal_eq_P_meas_PC_SC
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax) (hw1 : 2 ^ wEmax ≤ cm + rest)
    (hassoc : ((regA S wEmax + regB S wEmax) + eBaseDefaultVMul wEmax wMmax (cm + rest))
        + 2 * (cm + rest)
      = (regA S wEmax + regB S wEmax)
        + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)))
    (hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m)
    (hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ)
    (x : Fin (2 ^ (S.ℓ + S.m))) (hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d) :
    partialMeasDensity (2 ^ (regA S wEmax + regB S wEmax))
        (pairIdx S (widthsOf (S.ℓ + S.m) wEmax) (widthsOf S.ℓ wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hA hB (x : ℕ) hx).val
        (FormalRV.Framework.BaseCom.c_eval
          (measuredUnaryPipelineSplitPCSC S wEmax wMmax cm rest ginv y_inv_inv params)
          (pureDensity (basis0 (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            + 2 * (cm + rest)))))
      = P_meas_PC_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB x := by
  have hb1 : 1 ≤ cm + rest := by have := params.hcm; omega
  -- window-fit side-conditions (same as the PC channel).
  have hwk : ∀ k, k < numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax →
      concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) k ≤ wEmax := by
    intro k hk
    unfold concatWidths
    by_cases hkn : k < numWindows S.ℓ wEmax
    · rw [if_pos hkn]; exact (widthsOf_pos_le S.ℓ wEmax hwEmax k hkn).2
    · rw [if_neg hkn]
      exact (widthsOf_pos_le (S.ℓ + S.m) wEmax hwEmax (k - numWindows S.ℓ wEmax) (by omega)).2
  have hkfit : ∀ k, k < numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax →
      prefixW (concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)) k
        + concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) k
        ≤ prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) := by
    intro k hk
    rw [← prefixW_succ]
    calc prefixW (concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)) (k + 1)
        ≤ prefixW (concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax))
            (numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax) :=
          prefixW_mono _ (by omega)
      _ = prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) :=
          prefixW_concat_high (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
            (numWindows S.ℓ wEmax) (numWindows (S.ℓ + S.m) wEmax)
  -- h_init: the init gate carries |0…0⟩ to `kron(fold, basis0)` (verbatim from the PC channel).
  have h_init :
      uc_eval (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
            (1 + 2 * (wEmax + wMmax) + (cm + rest))
            (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
            (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
            (by have := params.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
            (by
              have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
              have hmul : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by have := params.hcm; omega)
              have hb := params.hbudget
              have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by rw [Nat.sub_one_mul]; omega
              omega)
            (by unfold totalTC eBaseDefaultVMul; omega))
        * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest)
              + (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
            + 2 * (cm + rest))
      = kron_vec (foldIdealStateAtMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            S.N cm (wSched S wEmax) (gSched S wEmax) (cSched S wEmax) 0)
          (basis0 (2 * (cm + rest))) := by
    rw [foldIdealStateAtMul_ehInput_eq_initState
          wEmax wMmax (cm + rest)
          (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.N cm S.ℓ S.m S.g S.y_inv
          S.h_ℓ hA hB]
    exact uc_eval_ehTwoBaseAtMulInitGateWithScratch
      wEmax wMmax cm rest S.N (1 + 2 * (wEmax + wMmax) + (cm + rest))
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
      (by unfold totalTC eBaseDefaultVMul; omega)
  -- (A) the inner (init ; oracle ; embedU U_post_preQFT) channel = pureDensity (colReindex … phiPreQFT).
  have hInner :
      FormalRV.Framework.BaseCom.c_eval
          (Com.useq (Com.useq
            (Com.embedU (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
                (1 + 2 * (wEmax + wMmax) + (cm + rest))
                (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
                (by have := params.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
                (by
                  have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
                  have hmul : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by have := params.hcm; omega)
                  have hb := params.hbudget
                  have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by rw [Nat.sub_one_mul]; omega
                  omega)
                (by unfold totalTC eBaseDefaultVMul; omega)))
            (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC
              (expTopIdxVMul wEmax wMmax (cm + rest)
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                  + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)) + 2 * (cm + rest))
              wEmax wMmax (cm + rest) S.N (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv))
            (Com.embedU (U_post_preQFT wEmax wMmax (cm + rest)
              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest)))))
          (pureDensity (basis0 (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            + 2 * (cm + rest))))
        = pureDensity (colReindex (fullDim_eq_Bdim wEmax wMmax (cm + rest)
              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))).symm
            (phiPreQFT S wEmax wMmax cm rest ginv y_inv_inv params)) := by
    exact measuredUnarySplitPC_pipeline_channel_reduction wEmax wMmax (cm + rest)
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
      S.N cm (2 * (cm + rest)) (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv
      (wSched S wEmax) (gSched S wEmax) (cSched S wEmax) _ _ _
      (by have := params.hwMmax; have := params.hwEmax; omega) hb1 params.hwMmax hw1
      (by
        have hspan : FormalRV.BQAlgo.cuccaroAdder.span (cm + rest) = 2 * (cm + rest) + 1 := rfl
        unfold expTopIdxVMul; omega)
      hwk hkfit h_init
      (h_post_preQFT S wEmax wMmax cm rest ginv y_inv_inv params hb1 hwk hkfit h_init)
  -- assemble: peel the outer QFT useq, apply the density dim-cast + colReindex composition.
  show partialMeasDensity _ _
      (FormalRV.Framework.BaseCom.c_eval (measuredUnaryPipelineSplitPCSC S wEmax wMmax cm rest ginv y_inv_inv params) _) = _
  unfold measuredUnaryPipelineSplitPCSC
  nth_rewrite 1 [c_eval_useq]
  erw [hInner]
  rw [partialMeasDensity_c_eval_dimcast _ _ (qftCast S wEmax wMmax cm rest),
      colReindex_trans]
  -- now `= P_meas_SC x` (= P_meas_PC_SC x); unfold P_meas_PC_SC/P_meas_SC at good x.
  -- the composed cast equals `hassoc` (proof-irrelevant); the two scTwoRegIQFT marginals coincide.
  unfold P_meas_PC_SC P_meas_SC
  rw [dif_pos hx]

/-! ### §5 — D4: THE UNIFIED FACTORING + √-COUNT THEOREM ON THE FUSED OBJECT. -/

open FormalRV.Shor.EkeraHastad.EHExpectedShots (expectedShotsFull)

/-- **D4 (P) — the FUSED object's OWN good-control Born marginal.**  For each register outcome `x`,
    the LITERAL fused circuit `measuredUnaryPipelineSplitPCSC`'s partial-measurement Born probability at
    the canonical joint control `pairIdx x` (good `x`), `0` off good outcomes.  This is the fused object's
    OWN statistic — no reference to `P_meas_SC`/`P_meas_PC` in the definition. -/
noncomputable def P_fused (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m)
    (hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ)
    (x : Fin (2 ^ (S.ℓ + S.m))) : ℝ :=
  if hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d then
    partialMeasDensity (2 ^ (regA S wEmax + regB S wEmax))
      (pairIdx S (widthsOf (S.ℓ + S.m) wEmax) (widthsOf S.ℓ wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hA hB (x : ℕ) hx).val
      (FormalRV.Framework.BaseCom.c_eval
        (measuredUnaryPipelineSplitPCSC S wEmax wMmax cm rest ginv y_inv_inv params)
        (pureDensity (basis0 (expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
          + 2 * (cm + rest)))))
  else 0

/-- **D4 (weld) — `P_fused = P_meas_PC_SC`.**  The fused object's OWN good-control marginal equals the
    SEMI-CLASSICAL PC marginal, per control.  Directly from D3 `fused_channel_marginal_eq_P_meas_PC_SC`. -/
theorem P_fused_eq_P_meas_PC_SC
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hwEmax : 0 < wEmax) (hw1 : 2 ^ wEmax ≤ cm + rest)
    (hassoc : ((regA S wEmax + regB S wEmax) + eBaseDefaultVMul wEmax wMmax (cm + rest))
        + 2 * (cm + rest)
      = (regA S wEmax + regB S wEmax)
        + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)))
    (hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m)
    (hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ) :
    P_fused S wEmax wMmax cm rest ginv y_inv_inv params hA hB
      = P_meas_PC_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hA hB := by
  funext x
  unfold P_fused
  by_cases hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d
  · rw [dif_pos hx]
    exact fused_channel_marginal_eq_P_meas_PC_SC S wEmax wMmax cm rest ginv y_inv_inv params
      hwEmax hw1 hassoc hA hB x hx
  · rw [dif_neg hx]
    unfold P_meas_PC_SC P_meas_SC; rw [dif_neg hx]

/-- **★★★ D4 — THE UNIFIED FACTORING + √-COUNT THEOREM ON THE SINGLE FUSED OBJECT.**

    ONE literal `BaseCom` `measuredUnaryPipelineSplitPCSC` carrying BOTH the paper √-unlookup MEASURED
    oracle AND the paper semi-classical (measure-and-feed-forward `scTwoRegIQFT`) QFT:

    (i)  the FULL Gidney–Ekerå factoring end-to-end with `P := P_fused` = the FUSED object's OWN
         good-control Born marginal (separating-mass ≥ `(1/2)(1/8)^s − s·dev`, positive mass, expected-shots
         law, exact multi-run recovery `ehMultiRecover = d`, RSA factor split); AND

    (ii) the LITERAL oracle sub-term `pipelinePCOracle` (byte-identical to the fused circuit's 2nd stage)
         costs the canonical `comRVecComponentwiseUpper .t = 7·√-Toffoli` (the paper √-fixup count).

    Proven by rewriting `P_fused → P_meas_PC_SC` (D4 weld, via D3), then invoking
    `ge2021_measuredUnaryPCSC_factors_at_paper_count`.  RESTS ON `EHNoWrap` + the SAME
    mechanical/regime/RSA/count side-conditions — the fusion adds NOTHING analytically. -/
theorem ge2021_measuredUnaryPCSC_fused_factors_at_paper_count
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
    (hw1 : 2 ^ wEmax ≤ cm + rest)
    (hcm : (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
          < (((1 / 2 : ℝ) * (1 / 8) ^ s) / ((s : ℝ) * (4 * (nY + nX)))) ^ 2)
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1))
    (hAw : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m)
    (hBw : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ)
    (hassoc : ((regA S wEmax + regB S wEmax) + eBaseDefaultVMul wEmax wMmax (cm + rest))
        + 2 * (cm + rest)
      = (regA S wEmax + regB S wEmax)
        + (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))) :
    let P := P_fused S wEmax wMmax cm rest ginv y_inv_inv params hAw hBw
    let dev := 4 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm))))
    -- (i) the FULL Gidney–Ekerå success end-to-end (EHNoWrap + mechanical only), on the FUSED object's OWN P:
    (((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (expectedShotsFull s (1 - P_deviant) (99 / 100)
          = ((s : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)))
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1))
    -- (ii) AND the LITERAL fused oracle sub-term costs the canonical √-count (UNCHANGED):
    ∧ ((comRVecComponentwiseUpper (pipelinePCOracle S wEmax wMmax cm rest ginv y_inv_inv)).t
          = 7 * ((nY + nX) * 2 * mulNumWin (cm + rest) wMmax
              * ((2 ^ (wEmax + wMmax) - 1) + 2 * (cm + rest) + perLookupPCFixupToffoli wEmax wMmax))
        ∧ (comRVecComponentwiseUpper (pipelinePCOracle S wEmax wMmax cm rest ginv y_inv_inv)).t / 7
          = (nY + nX) * 2 * mulNumWin (cm + rest) wMmax
              * ((2 ^ (wEmax + wMmax) - 1) + 2 * (cm + rest) + perLookupPCFixupToffoli wEmax wMmax)) := by
  intro P dev
  -- the SC-PC unified theorem (with `P_meas_PC_SC`).
  have hSC := ge2021_measuredUnaryPCSC_factors_at_paper_count S wEmax wMmax cm rest restDim
    wY wX nX nY w numWin ginv y_inv_inv s P_deviant params hwEmax hwMmax hwEM hb1 hnw0 hnX hgg hyi
    hwC hbudget hle hfit0 hfitAll hfitT hwX hwY hnXeq hnYeq hcmpos hN hbudget2 hdim hstc hA hB ht hw
    hbits hN2 hmass hnw hs hregime hw1 hcm a b' hab hd hNfac hAw hBw hassoc
  -- weld `P = P_fused = P_meas_PC_SC` (D4 weld, via D3).
  have hPeq : P = P_meas_PC_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hassoc hAw hBw :=
    P_fused_eq_P_meas_PC_SC S wEmax wMmax cm rest ginv y_inv_inv params hwEmax hw1 hassoc hAw hBw
  -- conjunct (ii) rides the PC ORACLE (verbatim); conjunct (i): rewrite `P → P_meas_PC_SC`.
  show _ ∧ _
  exact ⟨hPeq ▸ hSC.1, hSC.2⟩

end -- noncomputable section §0–§4

/-! ### §5b — kernel-cleanliness gates. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSCFused.partialMeasDensity_c_eval_dimcast
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSCFused.colReindex_trans
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSCFused.uc_eval_U_post_preQFT_action
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSCFused.h_post_preQFT
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSCFused.qftCast
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSCFused.fused_channel_marginal_eq_P_meas_PC_SC
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSCFused.P_fused_eq_P_meas_PC_SC
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSCFused.ge2021_measuredUnaryPCSC_fused_factors_at_paper_count

end -- noncomputable section §0–§3

end FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSCFused
