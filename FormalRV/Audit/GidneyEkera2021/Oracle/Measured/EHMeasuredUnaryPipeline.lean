/-
  FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline
  ═══════════════════════════════════════════════════════════════════════════════
  The COUNT-OPTIMAL measured-UNARY pipeline channel = the SAME `pureDensity (colReindex phiTwin)`
  as the Bennett measured pipeline.

  R4.3 (`EHMeasuredUnaryOracleChannel`) proved that the measured-unary TWO-BASE EH ORACLE density
  channel D13 (`ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary_channel`) is conjugation by the
  SAME reversible twin (`ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev`) as the Bennett oracle
  channel L7 — but threading `WorkspaceCleanW` (`WorkspaceClean` PLUS a clean Cuccaro word register)
  instead of the weaker `WorkspaceClean`.

  This file builds the count-optimal measured-unary PIPELINE (init ; measured-UNARY oracle D12 ; U_post)
  and proves its channel = the SAME `pureDensity (colReindex (…).symm (phiTwin …))` as
  `measuredBennettPipeline_channel`, by MIRRORING the Bennett pipeline theorems with the oracle stage
  swapped to D13.  Because D13's twin = L7's twin, `h_init` and `h_post` are IDENTICAL — copied verbatim.

  THE ONE genuine new piece: D13 needs `WorkspaceCleanW` (word-clean too), so the init basis must be
  proven WORD-clean (`ehInitBasis_workspaceCleanW`).  The init is the from-|0…0⟩ prep — the Cuccaro
  addend/word register `addendIdx (1+2(wEmax+wMmax)) j` is |0⟩ in the flat init basis (the accumulator
  write lands on the disjoint odd `augendIdx` positions, and the underlying `expMulInputOfVMul` leaves
  the even addend wires `false`), so it is word-clean — an easy addition to `ehInitBasis_workspaceClean`.

  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnaryOracleChannel
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettMeasuredDensity
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Framework (uc_eval kron_vec)
open FormalRV.Framework.BaseCom
open Matrix

open FormalRV.Audit.GidneyEkera2021.EHGrayOracle (WorkspaceClean)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel
  (WorkspaceCleanW ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary
   ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary_channel)
open FormalRV.Audit.GidneyEkera2021.EHMulFootprint (expMulInputAccOfVMul expMulInputOfVMul_low)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (expTopIdxVMul eBaseDefaultVMul cosetBandSwapVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (foldIdealStateAtMul)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettDensityPipeline
  (extendZero ehExtBasis ehInitBasis ehInitIndex ehInitAmp ehInitBasis_workspaceClean
   kron_foldIdealStateAtMul_basis0_flat uc_eval_map_qubits_id_toUCom_eq)
open FormalRV.Shor.WindowedCircuit (writeReg_frame)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW concatWidths)

noncomputable section

/-! ## §0. D1 — the flat init basis is `WorkspaceCleanW` (word-clean added).

The core init basis funbool per branch is
`expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e`, scratch-extended by `extendZero`.
Its `WorkspaceClean` half is `ehInitBasis_workspaceClean`.  The WORD half is new: the Cuccaro word /
addend register `addendIdx (1+2(wEmax+wMmax)) j = (1+2w)+2j+2` (EVEN offset from the base) is disjoint
from the accumulator write target `augendIdx = (1+2w)+2k+1` (ODD offset), so the `writeReg` FRAMES it;
the underlying `expMulInputOfVMul` leaves that low addend wire `false`.  And the word wire lives BELOW
`core = expTopIdxVMul …`, so `extendZero` reads through to that `false`. -/

/-- The word / Cuccaro-addend register is `false` in the core init basis funbool
    `expMulInputAccOfVMul …` (accumulator write lands on the disjoint augend positions). -/
theorem expMulInputAccOfVMul_word_false (wEmax wMmax bits Le acc₀ y e j : Nat) (hj : j < bits) :
    expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le acc₀ y e
        (FormalRV.Shor.WindowedCircuit.addendIdx (1 + 2 * (wEmax + wMmax)) j) = false := by
  -- the accumulator write targets the ODD augend positions `(1+2w)+2k+1`; the word wire is EVEN `(1+2w)+2j+2`
  have haug : ∀ k, cuccaroAdder.augendIdx (1 + 2 * (wEmax + wMmax)) k
      = 1 + 2 * (wEmax + wMmax) + 2 * k + 1 := fun _ => rfl
  unfold expMulInputAccOfVMul
  rw [writeReg_frame _ _ _ _ _ (fun k _ => by
        rw [haug k]; unfold FormalRV.Shor.WindowedCircuit.addendIdx; omega)]
  -- the underlying `expMulInputOfVMul` leaves the low addend wire `false`
  refine expMulInputOfVMul_low cuccaroAdder wEmax wMmax bits Le y e _ ?_ ?_
  · unfold FormalRV.Shor.WindowedCircuit.addendIdx ulookup_ctrl_idx; omega
  · rw [show cuccaroAdder.span bits = 2 * bits + 1 from rfl]
    unfold FormalRV.Shor.WindowedCircuit.addendIdx; omega

/-- **★ D1 — the flat init basis is `WorkspaceCleanW`.**  The `WorkspaceClean` half is
    `ehInitBasis_workspaceClean`; the WORD half comes from `expMulInputAccOfVMul_word_false` read
    through `extendZero` (the word wire lives below `core = expTopIdxVMul …`).  `q_start = 1 + 2(wEmax
    + wMmax)`, matching D13's `WorkspaceCleanW` layout. -/
theorem ehInitBasis_workspaceCleanW (wEmax wMmax bits Le scratch : Nat)
    (i : Σ _ : ℕ, Fin (2 ^ bits) × Fin (2 ^ bits)) :
    WorkspaceCleanW wEmax wMmax bits (1 + 2 * (wEmax + wMmax))
      (ehInitBasis wEmax wMmax bits Le scratch i) := by
  refine ⟨ehInitBasis_workspaceClean wEmax wMmax bits Le scratch i, fun j hj => ?_⟩
  -- unfold the flat init basis down to the scratch-extended core basis
  show extendZero (expTopIdxVMul wEmax wMmax bits Le)
      (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le (i.2.1 : Nat) (i.2.2 : Nat) i.1)
      (FormalRV.Shor.WindowedCircuit.addendIdx (1 + 2 * (wEmax + wMmax)) j) = false
  -- the word wire lives BELOW `core`, so `extendZero` reads through to the core value
  unfold extendZero
  rw [if_pos (by unfold expTopIdxVMul FormalRV.Shor.WindowedCircuit.addendIdx; omega)]
  exact expMulInputAccOfVMul_word_false wEmax wMmax bits Le _ _ _ j hj

/-! ## §1. D2 — fire D13 on the flat init density (the measured-UNARY oracle-stage push).

Mirror of `measuredOracle_stage_push`, with the measured-UNARY oracle D12 on the LHS.  Fires D13 (in
place of L7) at `dim := fullDim` on the flat `WorkspaceCleanW` superposition (D1 + the sub-piece (i)
flattening `kron_foldIdealStateAtMul_basis0_flat`) + `conj_outer_product` repackaging.  The RHS is
IDENTICAL to `measuredOracle_stage_push`'s (the SAME twin `…BennettRev`). -/

/-- **★ D2 — the measured-UNARY oracle-stage density push.**  The measured-unary two-base oracle's
    channel on `pureDensity (kron(foldIdealStateAtMul…0, basis0))` at `fullDim` equals `pureDensity` of
    the reversible twin oracle (`…BennettRev`) acting on the same vector — coherences intact.  Combines
    D13 (fired at `dim := fullDim` on the flat `WorkspaceCleanW` superposition, D1) with the
    outer-product repackaging `conj_outer_product`.  SAME RHS as `measuredOracle_stage_push`. -/
theorem measuredUnaryOracle_stage_push
    (wEmax wMmax bits Le N cm scratch : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le
        ≤ expTopIdxVMul wEmax wMmax bits Le + scratch)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hkfit : ∀ k, k < nY + nX →
        prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ Le) :
    c_eval
        (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary
          (expTopIdxVMul wEmax wMmax bits Le + scratch) wEmax wMmax bits N wY wX nX nY
          g ginv y_inv y_inv_inv)
        (FormalRV.Shor.MeasuredQPE.pureDensity
          (kron_vec (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0) (basis0 scratch)))
      = FormalRV.Shor.MeasuredQPE.pureDensity
          (FormalRV.Framework.uc_eval
              (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le + scratch)
                (FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel.ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev
                  wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
            * kron_vec (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0)
                (basis0 scratch)) := by
  rw [kron_foldIdealStateAtMul_basis0_flat wEmax wMmax bits Le N cm scratch w gSchedule c]
  unfold FormalRV.Shor.MeasuredQPE.pureDensity
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary_channel
        wEmax wMmax bits Le N wY wX nX nY g ginv y_inv y_inv_inv
        (ehInitIndex (bits := bits) Le N cm w gSchedule)
        (ehInitAmp bits cm c) (ehInitBasis wEmax wMmax bits Le scratch)
        hwEM hb1 hwMmax hdim hwk hkfit
        (fun i _ => ehInitBasis_workspaceCleanW wEmax wMmax bits Le scratch i),
      FormalRV.Shor.MeasuredANDUncompute.conj_outer_product]

/-! ## §2. D3 — the measured-unary pipeline (byte-mirror of `measuredBennettPipeline`). -/

open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW_widthsOf widthsOf numWindows)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone
  (liftPermLowFix ehTwoBaseAtMulInitGateWithScratch uc_eval_ehTwoBaseAtMulInitGateWithScratch)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel
  (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity
  (U_post fullDim_eq_Bdim phiTwin wSched gSched cSched)

/-- **★ D3 — the measured-UNARY EH pipeline circuit `C`** : `init ; measured two-base UNARY oracle ; U_post`.
    A BYTE-mirror of `measuredBennettPipeline` with the oracle stage swapped from
    `ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett` to
    `ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary` (D12).  Same init gate, same `U_post`,
    same `fullDim`. -/
def measuredUnaryPipeline (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    FormalRV.Framework.BaseCom
      (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        + 2 * (cm + rest)) :=
  Com.useq (Com.useq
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
    (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary
      (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)) + 2 * (cm + rest))
      wEmax wMmax (cm + rest) S.N (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv))
    (Com.embedU (U_post wEmax wMmax (cm + rest) (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))))

/-! ## §3. D4 — the measured-unary pipeline channel reduction (verbatim copy of
    `measured_pipeline_channel_reduction`, oracle → D12, internal push → D2). -/

/-- **★ D4 — the measured-UNARY pipeline channel reduction.**  A VERBATIM copy of
    `measured_pipeline_channel_reduction`, with the oracle in the `Com.useq` swapped to D12
    (`ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary`) and the internal `measuredOracle_stage_push`
    call swapped to D2 (`measuredUnaryOracle_stage_push`).  Same `h_init` / `h_post` hypotheses
    (`h_post` references the SAME twin `…BennettRev`, unchanged). -/
theorem measuredUnary_pipeline_channel_reduction
    (wEmax wMmax bits Le N cm scratch : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (initGate U_post :
      FormalRV.Framework.BaseUCom (expTopIdxVMul wEmax wMmax bits Le + scratch))
    (φ_twin : Matrix (Fin (2 ^ (expTopIdxVMul wEmax wMmax bits Le + scratch))) (Fin 1) ℂ)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le
        ≤ expTopIdxVMul wEmax wMmax bits Le + scratch)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hkfit : ∀ k, k < nY + nX →
        prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ Le)
    (h_init : FormalRV.Framework.uc_eval initGate
          * basis0 (expTopIdxVMul wEmax wMmax bits Le + scratch)
        = kron_vec (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0) (basis0 scratch))
    (h_post : FormalRV.Framework.uc_eval U_post
          * (FormalRV.Framework.uc_eval
              (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le + scratch)
                (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev
                  wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
            * kron_vec (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0) (basis0 scratch))
        = φ_twin) :
    c_eval
        (Com.useq (Com.useq
          (Com.embedU initGate)
          (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary
            (expTopIdxVMul wEmax wMmax bits Le + scratch) wEmax wMmax bits N wY wX nX nY
            g ginv y_inv y_inv_inv))
          (Com.embedU U_post))
        (FormalRV.Shor.MeasuredQPE.pureDensity
          (basis0 (expTopIdxVMul wEmax wMmax bits Le + scratch)))
      = FormalRV.Shor.MeasuredQPE.pureDensity φ_twin := by
  rw [c_eval_useq, c_eval_useq,
      FormalRV.Shor.MeasuredQPEOutputDecomp.c_eval_embedU_pureDensity]
  unfold SQIRPort.uc_eval
  rw [h_init,
      measuredUnaryOracle_stage_push wEmax wMmax bits Le N cm scratch wY wX nX nY g ginv y_inv y_inv_inv
        w gSchedule c hwEM hb1 hwMmax hdim hwk hkfit,
      FormalRV.Shor.MeasuredQPEOutputDecomp.c_eval_embedU_pureDensity]
  unfold SQIRPort.uc_eval
  rw [h_post]

/-! ## §4. D5 — THE HEADLINE: the measured-unary pipeline channel = `pureDensity (colReindex phiTwin)`. -/

open FormalRV.BQAlgo (wellTyped_toUCom_of_Gate_WellTyped)
open FormalRV.SQIRPort (uc_eval_control_register_circuit_kron_vec map_qubits)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep
  (ehTwoBaseAtMulInitState foldIdealStateAtMul_ehInput_eq_initState)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW_succ prefixW_mono prefixW_concat_high widthsOf_pos_le)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettValueWeld
  (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_wellTyped)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess (adapterDim_eqVMul)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity
  (swapGateVMul permState_liftPermLowFix_cosetBandSwap_eq_uc_eval_lifted uc_eval_U_post_action)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)

-- **★ D5 — THE HEADLINE: the measured-UNARY pipeline channel.**  A VERBATIM copy of
-- `measuredBennettPipeline_channel`, swapping only `measured_pipeline_channel_reduction → D4`
-- (`measuredUnary_pipeline_channel_reduction`) and `measuredBennettPipeline → measuredUnaryPipeline`.
-- The `h_init` / `h_post` terms are IDENTICAL (same twin `…BennettRev`, same init gate, same `U_post`),
-- so the conclusion is the SAME `pureDensity (colReindex (…).symm (phiTwin …))` — the SAME `phiTwin`
-- as `measuredBennettPipeline_channel`, so the success capstone transports next round.
set_option maxHeartbeats 4000000 in
/-- **★ SHARED `h_init` / `h_post` for the measured pipeline channel.**  This is the heavy
    (4M-heartbeat) init-image + twin-reconstruction common to BOTH the flat measured-unary
    pipeline channel (`measuredUnaryPipeline_channel`, D5) AND the paper-consistent split-PC
    variant (`measuredUnaryPipelineSplitPC_channel`, D5′).  The two used to reconstruct this
    block VERBATIM; extracting it here means it elaborates ONCE.  The two channel theorems are
    thin wrappers: they obtain `⟨h_init, h_post⟩` and feed it to their respective reduction
    lemma (D4 / D4′), which are the only place the pipelines differ. -/
theorem pipelineTwinData
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    (FormalRV.Framework.uc_eval
          (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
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
          (basis0 (2 * (cm + rest))))
    ∧
    (uc_eval (U_post wEmax wMmax (cm + rest) (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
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
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
              S.N cm (wSched S wEmax) (gSched S wEmax) (cSched S wEmax) 0)
            (basis0 (2 * (cm + rest))))
      = colReindex (fullDim_eq_Bdim wEmax wMmax (cm + rest)
            (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
            (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))).symm
          (phiTwin S wEmax wMmax cm rest ginv y_inv_inv params)) := by
  have hwEmax := params.hwEmax
  have hb1 : 1 ≤ cm + rest := by have := params.hcm; omega
  have hA : prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) = S.ℓ + S.m :=
    prefixW_widthsOf (S.ℓ + S.m) wEmax hwEmax
  have hB : prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) = S.ℓ :=
    prefixW_widthsOf S.ℓ wEmax hwEmax
  -- The init gate realizes `kron(foldIdealStateAtMul…0, basis0 scratch)`.
  have h_init :
      FormalRV.Framework.uc_eval
          (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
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
    rw [foldIdealStateAtMul_ehInput_eq_initState wEmax wMmax (cm + rest)
          (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.N cm S.ℓ S.m S.g S.y_inv
          S.h_ℓ hA hB]
    exact uc_eval_ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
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
      (by unfold totalTC eBaseDefaultVMul; omega)
  -- abbreviations for the fold state and oracle.
  set fold := foldIdealStateAtMul wEmax wMmax (cm + rest)
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)) S.N cm
      (wSched S wEmax) (gSched S wEmax) (cSched S wEmax) 0 with hfold
  set oracleBR := ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax (cm + rest) S.N
      (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv with horacleBR
  -- the oracle lifts identically at full dim and at core dim (map_qubits id).
  have hwtBR : UCom.WellTyped (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
      (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) oracleBR) := by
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
              (numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax) := prefixW_mono _ (by omega)
        _ = prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) :=
            prefixW_concat_high (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows S.ℓ wEmax) (numWindows (S.ℓ + S.m) wEmax)
    exact wellTyped_toUCom_of_Gate_WellTyped _ _
      (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_wellTyped wEmax wMmax (cm + rest) S.N
        (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        (expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
        (by have := params.hwMmax; have := params.hwEmax; omega) hb1 params.hwMmax hwk hkfit (le_refl _))
  -- the core post-oracle vector `A = uc_eval (toUCom coreDim oracleBR) * fold`.
  set A := uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) oracleBR) * fold with hAdef
  -- the oracle stage on the clean-kron input factors onto the core (map_qubits id lift).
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
  -- the swap-network gate on the kron'd oracle output IS the lifted `permState (liftPermLowFix …)`.
  have hSwap :
      uc_eval (map_qubits (fun q => q)
            (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
              (swapGateVMul wEmax wMmax (cm + rest)
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                  + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))))
          * (kron_vec A (basis0 (2 * (cm + rest))))
        = permState (liftPermLowFix (cosetBandSwapVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) (2 * (cm + rest)))
            (kron_vec A (basis0 (2 * (cm + rest)))) :=
    (permState_liftPermLowFix_cosetBandSwap_eq_uc_eval_lifted wEmax wMmax (cm + rest)
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
      (2 * (cm + rest)) A (basis0 (2 * (cm + rest)))).symm
  -- rewrite `phiTwin`'s inner post-oracle vector to `permState (liftPermLowFix …) (kron A basis0)`.
  have hphi : phiTwin S wEmax wMmax cm rest ginv y_inv_inv params
      = uc_eval (UCom.seq
            (map_qubits (fun q => q)
              (flatControlBitReverse
                (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                (eBaseDefaultVMul wEmax wMmax (cm + rest))))
            (map_qubits (fun q => q)
              (liftedTwoRegQFT
                (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                (eBaseDefaultVMul wEmax wMmax (cm + rest)))))
          * colReindex (fullDim_eq_Bdim wEmax wMmax (cm + rest)
              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest)))
            (permState (liftPermLowFix (cosetBandSwapVMul wEmax wMmax (cm + rest)
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                  + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) (2 * (cm + rest)))
              (uc_eval (map_qubits (fun q => q)
                    (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
                      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) oracleBR))
                * kron_vec fold (basis0 (2 * (cm + rest))))) := by
    unfold phiTwin
    rw [← horacleBR, h_init, uc_eval_seq]
    exact (Matrix.mul_assoc _ _ _).symm
  -- the oracle stage at FULL dim = the map_qubits-lifted core oracle stage (used by the reduction).
  have hOracleFull :
      uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            + 2 * (cm + rest)) oracleBR)
          * kron_vec fold (basis0 (2 * (cm + rest)))
        = kron_vec A (basis0 (2 * (cm + rest))) := by
    rw [← uc_eval_map_qubits_id_toUCom_eq (expTopIdxVMul wEmax wMmax (cm + rest)
          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
          (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            + 2 * (cm + rest)) oracleBR]
    exact hOracleKron
  -- `h_post` : `uc_eval U_post · (oracle_full · kron(fold,basis0)) = colReindex hfb.symm phiTwin`.
  have h_post :
      uc_eval (U_post wEmax wMmax (cm + rest) (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest)))
        * (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
              + 2 * (cm + rest)) oracleBR)
            * kron_vec fold (basis0 (2 * (cm + rest))))
      = colReindex (fullDim_eq_Bdim wEmax wMmax (cm + rest)
            (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
            (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))).symm
          (phiTwin S wEmax wMmax cm rest ginv y_inv_inv params) := by
    have hInner :
        uc_eval (map_qubits (fun q => q)
              (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                  + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                (swapGateVMul wEmax wMmax (cm + rest)
                  (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                    + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))))
            * (kron_vec A (basis0 (2 * (cm + rest))))
          = permState (liftPermLowFix (cosetBandSwapVMul wEmax wMmax (cm + rest)
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                  + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) (2 * (cm + rest)))
              (uc_eval (map_qubits (fun q => q)
                    (Gate.toUCom (expTopIdxVMul wEmax wMmax (cm + rest)
                      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                        + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))) oracleBR))
                * kron_vec fold (basis0 (2 * (cm + rest)))) :=
      hSwap.trans (congrArg _ hOracleKron.symm)
    rw [hOracleFull, uc_eval_U_post_action, hphi]
    exact congrArg _ (congrArg _ (congrArg _ hInner))
  exact ⟨h_init, h_post⟩

/-- The two `∀ k` schedule-fit hypotheses shared by the pipeline reductions. -/
theorem pipelineHwk (S : EHWeldSetting) (wEmax : Nat) (hwEmax : 0 < wEmax) :
    ∀ k, k < numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax →
      concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) k ≤ wEmax := by
  intro k hk
  unfold concatWidths
  by_cases hkn : k < numWindows S.ℓ wEmax
  · rw [if_pos hkn]; exact (widthsOf_pos_le S.ℓ wEmax hwEmax k hkn).2
  · rw [if_neg hkn]
    exact (widthsOf_pos_le (S.ℓ + S.m) wEmax hwEmax (k - numWindows S.ℓ wEmax) (by omega)).2

/-- The prefix-fit hypothesis shared by the pipeline reductions. -/
theorem pipelineHkfit (S : EHWeldSetting) (wEmax : Nat) :
    ∀ k, k < numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax →
      prefixW (concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)) k
        + concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) k
        ≤ prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) := by
  intro k hk
  rw [← prefixW_succ]
  calc prefixW (concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)) (k + 1)
      ≤ prefixW (concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax))
          (numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax) := prefixW_mono _ (by omega)
    _ = prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) :=
        prefixW_concat_high (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows S.ℓ wEmax) (numWindows (S.ℓ + S.m) wEmax)

/-- **★ D5 — THE MEASURED-UNARY PIPELINE CHANNEL** (thin wrapper: the shared `pipelineTwinData`
    fed to the measured-unary reduction D4).  The 4M-heartbeat reconstruction now lives once in
    `pipelineTwinData`, so this proof is cheap. -/
theorem measuredUnaryPipeline_channel
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    FormalRV.Framework.BaseCom.c_eval (measuredUnaryPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
        (FormalRV.Shor.MeasuredQPE.pureDensity
          (basis0 (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            + 2 * (cm + rest))))
      = FormalRV.Shor.MeasuredQPE.pureDensity
          (colReindex (fullDim_eq_Bdim wEmax wMmax (cm + rest)
              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))).symm
            (phiTwin S wEmax wMmax cm rest ginv y_inv_inv params)) := by
  have hwEmax := params.hwEmax
  have hb1 : 1 ≤ cm + rest := by have := params.hcm; omega
  obtain ⟨h_init, h_post⟩ := pipelineTwinData S wEmax wMmax cm rest ginv y_inv_inv params
  unfold measuredUnaryPipeline
  exact measuredUnary_pipeline_channel_reduction wEmax wMmax (cm + rest)
    (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
      + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
    S.N cm (2 * (cm + rest)) (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
    (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv
    (wSched S wEmax) (gSched S wEmax) (cSched S wEmax) _ _ _
    (by have := params.hwMmax; have := params.hwEmax; omega) hb1 params.hwMmax
    (by
      have hspan : cuccaroAdder.span (cm + rest) = 2 * (cm + rest) + 1 := rfl
      unfold expTopIdxVMul; omega)
    (pipelineHwk S wEmax hwEmax) (pipelineHkfit S wEmax) h_init h_post

end -- noncomputable section

/-! ## §5. Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline.ehInitBasis_workspaceCleanW
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline.measuredUnaryOracle_stage_push
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline.measuredUnary_pipeline_channel_reduction
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline.measuredUnaryPipeline_channel

end FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPipeline
