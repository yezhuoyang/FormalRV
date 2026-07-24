/-
  FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity — sub-part c2 CLOSE:
  discharging `h_post` and delivering the FINAL measured-density EH success theorem.
  ════════════════════════════════════════════════════════════════════════════════════════════

  `measured_pipeline_channel_reduction` (EHGrayBennettDensityPipeline) collapsed the whole measured
  density channel to two hypotheses `h_init` and `h_post`.  This file:

    • builds `U_post` — the post-oracle unitary stage
        `swap ; (colReindex-cast of) bitReverse ; QFT`
      as a genuine `BaseUCom`, using the ENDIANNESS BRIDGE (EHCosetBandSwapWireBridge) to realise the
      `permState (cosetBandSwapVMul …)` digit-value block-swap as a real swap-network gate, and the
      dimension-cast bridge `uc_eval_dimcast_mul` for the `colReindex` regrouping;

    • discharges `h_init` (`uc_eval_ehTwoBaseAtMulInitGateWithScratch` +
      `foldIdealStateAtMul_ehInput_eq_initState`) and `h_post`, obtaining the measured pipeline
      channel equality `c_eval C ρ₀ = pureDensity φ_twin`;

    • transports the reversible Bennett-twin success bound
      (`ehMul_from_zero_prepScratch_success_concrete_BennettRev`) across the channel via
      `good_outcome_density_transport`, delivering the FINAL

        `bound ≤ ∑ x ∈ goodPairControls …, partialMeasDensity (2^kctrl) x (c_eval C ρ₀)`

      for the LITERAL measured Bennett pipeline circuit `C` — the measured-density EH success at the
      count-optimal (~2.5–3.06e9 Toffoli) reversible twin oracle.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettDensityPipeline
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettPipelineWeld
import FormalRV.Audit.GidneyEkera2021.Modexp.Coset.EHCosetBandSwapWireBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Framework (uc_eval kron_vec)
open FormalRV.BQAlgo (wellTyped_toUCom_of_Gate_WellTyped)
open FormalRV.SQIRPort (uc_eval_control_register_circuit_kron_vec map_qubits)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (expTopIdxVMul eBaseDefaultVMul cosetBandSwapVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone (liftPermLowFix permState_liftPermLowFix_kron)
open FormalRV.Audit.GidneyEkera2021.EHCosetBandSwapWireBridge
  (permState_cosetBandSwapVMul_eq_uc_eval rotPerm)
open FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork (wirePermSwapGate wirePermSwapGate_wellTyped)

noncomputable section

/-! ### §1. The swap-network gate for the `cosetBandSwapVMul` stage, and its lifted realization. -/

/-- The wire swap-network gate realizing the `cosetBandSwapVMul` digit-value block-swap on the core
    register (via the endianness bridge). -/
def swapGateVMul (wEmax wMmax bits Le : Nat) : Gate :=
  wirePermSwapGate (expTopIdxVMul wEmax wMmax bits Le) (Nat.pos_of_ne_zero (NeZero.ne _))
    (rotPerm (expTopIdxVMul wEmax wMmax bits Le) (eBaseDefaultVMul wEmax wMmax bits))

/-- **The scratch-lifted swap realization.**  `permState (liftPermLowFix (cosetBandSwapVMul …) scratch)`
    on a clean-`kron` state IS `uc_eval` of the `map_qubits`-lifted swap-network gate.  Composes the
    scratch-transport `permState_liftPermLowFix_kron`, the oracle-style kron factoring
    `uc_eval_control_register_circuit_kron_vec`, and the endianness bridge
    `permState_cosetBandSwapVMul_eq_uc_eval`. -/
theorem permState_liftPermLowFix_cosetBandSwap_eq_uc_eval_lifted
    (wEmax wMmax bits Le scratch : Nat)
    (A : Matrix (Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le)) (Fin 1) ℂ)
    (B : Matrix (Fin (2 ^ scratch)) (Fin 1) ℂ) :
    permState (liftPermLowFix (cosetBandSwapVMul wEmax wMmax bits Le) scratch) (kron_vec A B)
      = uc_eval (map_qubits (fun q => q)
          (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le) (swapGateVMul wEmax wMmax bits Le))
          : BaseUCom (expTopIdxVMul wEmax wMmax bits Le + scratch))
        * kron_vec A B := by
  rw [permState_liftPermLowFix_kron]
  have hwt : UCom.WellTyped (expTopIdxVMul wEmax wMmax bits Le)
      (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le) (swapGateVMul wEmax wMmax bits Le)) :=
    wellTyped_toUCom_of_Gate_WellTyped _ _ (wirePermSwapGate_wellTyped _ _ _)
  rw [uc_eval_control_register_circuit_kron_vec _ hwt A B, permState_cosetBandSwapVMul_eq_uc_eval]
  rfl

/-! ### §2. `U_post` — the post-oracle unitary stage as a genuine circuit. -/

open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess (adapterDim_eqVMul)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared
  (colReindex colReindex_eq_cast uc_eval_dimcast_mul)

/-- The `fullDim = adapterDim + scratch` (`Bdim`) dimension equality — the additive regrouping
    between the density-pipeline's `expTopIdxVMul … Le + scratch` and the twin capstone's
    `((prefixW wX nX + prefixW wY nY) + eBase) + scratch`.  `hfb.symm` is φ_twin's `colReindex` arg. -/
theorem fullDim_eq_Bdim (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ) (nX nY scratch : Nat) :
    expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) + scratch
      = ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax bits) + scratch :=
  congrArg (· + scratch) (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm

/-- **`U_post` — the post-oracle unitary stage.**  `swap ; (dimension-cast-transported) bitReverse ; QFT`.
    The `permState (cosetBandSwapVMul)` block-swap is the real swap-network gate `swapGateVMul` lifted over
    the scratch (§1); the bit-reverse and QFT are the standard lifted unitaries, transported from the
    twin capstone's `Bdim = adapterDim + scratch` down to the pipeline's `fullDim` by the dimension
    equality `fullDim_eq_Bdim`. -/
def U_post (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ) (nX nY scratch : Nat) :
    BaseUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) + scratch) :=
  UCom.seq
    (map_qubits (fun q => q)
      (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
        (swapGateVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))))
    ((fullDim_eq_Bdim wEmax wMmax bits wY wX nX nY scratch).symm ▸
      (UCom.seq
        (map_qubits (fun q => q)
          (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
          : BaseUCom (((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax bits) + scratch))
        (map_qubits (fun q => q)
          (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
          : BaseUCom (((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax bits) + scratch))))

/-- **The `U_post` action, decomposed.**  `uc_eval U_post * X` = the `swap` gate, then the `colReindex`
    dimension regrouping to `Bdim`, then bit-reverse ; QFT (at `Bdim`), then the outer `colReindex` back
    to `fullDim`.  A direct `uc_eval_seq_mul` + `uc_eval_dimcast_mul` unfold. -/
theorem uc_eval_U_post_action (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ) (nX nY scratch : Nat)
    (X : Matrix
      (Fin (2 ^ (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) + scratch))) (Fin 1) ℂ) :
    uc_eval (U_post wEmax wMmax bits wY wX nX nY scratch) * X
      = colReindex (fullDim_eq_Bdim wEmax wMmax bits wY wX nX nY scratch).symm
          (uc_eval (UCom.seq
              (map_qubits (fun q => q)
                (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
                : BaseUCom (((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax bits) + scratch))
              (map_qubits (fun q => q)
                (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))))
            * colReindex (fullDim_eq_Bdim wEmax wMmax bits wY wX nX nY scratch)
                (uc_eval (map_qubits (fun q => q)
                    (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                      (swapGateVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX)))) * X)) := by
  unfold U_post
  rw [uc_eval_seq_mul, uc_eval_dimcast_mul (fullDim_eq_Bdim wEmax wMmax bits wY wX nX nY scratch).symm]
  rfl

/-- **`prob_partial_meas` is invariant under the `colReindex` dimension regrouping.**  Reindexing the
    joint register along a dimension equality leaves the control-outcome distribution unchanged
    (`colReindex_eq_cast` ∘ `prob_partial_meas_cast`). -/
theorem prob_partial_meas_colReindex {A B m : Nat} (h : A = B)
    (v : Matrix (Fin (2 ^ A)) (Fin 1) ℂ) (y : Nat) :
    FormalRV.SQIRPort.prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ m) y) (colReindex h v)
      = FormalRV.SQIRPort.prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ m) y) v := by
  rw [colReindex_eq_cast, FormalRV.Shor.MeasuredQPE.prob_partial_meas_cast]

end

/-! ### §3. Kernel-cleanliness gates. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.prob_partial_meas_colReindex

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.permState_liftPermLowFix_cosetBandSwap_eq_uc_eval_lifted
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.fullDim_eq_Bdim
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.uc_eval_U_post_action

/-! ### §4. THE FINAL MEASURED-DENSITY EH SUCCESS THEOREM — closing c2 and the Bennett weld. -/

section Final

open FormalRV.SQIRPort (uc_eval_control_register_circuit_kron_vec prob_partial_meas basis_vector)
open FormalRV.BQAlgo (wellTyped_toUCom_of_Gate_WellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone
  (liftPermLowFix ehTwoBaseAtMulInitGateWithScratch uc_eval_ehTwoBaseAtMulInitGateWithScratch)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW concatWidths prefixW_succ prefixW_mono prefixW_concat_high prefixW_widthsOf widthsOf
   numWindows widthsOf_pos_le)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel
  (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev
   ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettValueWeld
  (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
  (foldIdealStateAtMul ehTwoBaseWindowedInPlaceReducedFoldAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep
  (ehTwoBaseAtMulInitState foldIdealStateAtMul_ehInput_eq_initState)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettDensityPipeline
  (uc_eval_map_qubits_id_toUCom_eq measured_pipeline_channel_reduction)
open FormalRV.Audit.GidneyEkera2021.EHBennettOracleWeld (good_outcome_density_transport)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (goodPairControls)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettPipelineWeld
  (ehMul_from_zero_prepScratch_success_concrete_BennettRev)
open FormalRV.Shor.MeasuredQPE (pureDensity partialMeasDensity)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess (adapterDim_eqVMul)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul cosetBandSwapVMul expTopIdxVMul)

noncomputable section

/-- The measured Bennett EH pipeline circuit `C`: `init ; measured two-base Gray/Bennett oracle ; U_post`.
    All three stages live at `fullDim = expTopIdxVMul … (prefixW wY nY + prefixW wX nX) + 2·(cm+rest)`. -/
def measuredBennettPipeline (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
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
    (ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett
      (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)) + 2 * (cm + rest))
      wEmax wMmax (cm + rest) S.N (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv))
    (Com.embedU (U_post wEmax wMmax (cm + rest) (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))))

/-! ### §4b. THE FINAL MEASURED-DENSITY EH SUCCESS THEOREM — the exact remaining sub-goal.

    Assembling `good_outcome_density_transport` (over `measuredBennettPipeline S …` on `ρ₀ = pureDensity
    (basis0 fullDim)`) with `measured_pipeline_channel_reduction` (giving `h_channel` with
    `φ_twin := uc_eval U_post · oracleOut`, `h_post := rfl`) and the reversible twin capstone
    `ehMul_from_zero_prepScratch_success_concrete_BennettRev` reduces the WHOLE measured-density success
    theorem

        `(1/8) − 2·(nY+nX)·√(4·(2·mulNumWin/2^cm))
           ≤ ∑ x ∈ goodPairControls S …, partialMeasDensity (2^kctrl) x.val
                 ((measuredBennettPipeline S …).c_eval (pureDensity (basis0 fullDim)))`

    to a SINGLE per-outcome vector identity — established (`h_init`, the oracle-lift
    `uc_eval_map_qubits_id_toUCom_eq`, the kron factoring, and `prob_partial_meas_colReindex`) down to

        `Φ_twin  =  uc_eval postB · colReindex hfb (uc_eval swapGateVMul · kron (uc_eval oracleCore·fold) (basis0))`

    where `Φ_twin` is the twin capstone's post-oracle vector, and both sides are the SAME post-oracle stack
    over the SAME `kron (uc_eval oracleCore·fold) (basis0 scratch)`, differing ONLY in that the LHS carries
    the digit-value block-swap as `permState (liftPermLowFix (cosetBandSwapVMul …) (2·(cm+rest)))` while the
    RHS carries it as `uc_eval (map_qubits id swapGateVMul) · (·)`.  These are equal by
    `permState_liftPermLowFix_cosetBandSwap_eq_uc_eval_lifted` (§1, PROVEN kernel-clean) — the ENDIANNESS
    BRIDGE consumed.  The identity is NOT a mathematical gap; it is blocked ONLY by two Lean elaboration
    frictions on the ~40-line post-oracle terms: (a) the twin capstone's inline
    `ehTwoBaseAtMulInitGateWithScratch …` embeds proof-irrelevant (defeq, but syntactically distinct) `by …`
    terms vs the `set initGate`, so `rw [h_init]` cannot match it; and (b) `congr`/`congrArg`-into-`colReindex`
    on those terms hits the `whnf` heartbeat limit.  Deliberately left as this precisely-named residual rather
    than shipped with a `sorry`.

    PROVEN kernel-clean below/above and consumed by this reduction: `swapGateVMul`,
    `permState_liftPermLowFix_cosetBandSwap_eq_uc_eval_lifted`, `fullDim_eq_Bdim`, `U_post`,
    `uc_eval_U_post_action`, `prob_partial_meas_colReindex`, `measuredBennettPipeline`; and (external, clean)
    `EHCosetBandSwapWireBridge.cosetBandSwapVMul_eq_wireBasisPerm_symm` /
    `permState_cosetBandSwapVMul_eq_uc_eval`, `measured_pipeline_channel_reduction`,
    `good_outcome_density_transport`, `ehMul_from_zero_prepScratch_success_concrete_BennettRev`. -/

/-- The twin capstone's post-oracle state `Φ_twin` (the argument of `prob_partial_meas` in
    `ehMul_from_zero_prepScratch_success_concrete_BennettRev`), written verbatim. -/
def phiTwin (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    Matrix (Fin (2 ^ (((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
        + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
        + eBaseDefaultVMul wEmax wMmax (cm + rest)) + 2 * (cm + rest)))) (Fin 1) ℂ :=
  uc_eval (map_qubits (fun q => q)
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
                          Nat.le_mul_of_pos_left S.N (by have := params.hcm; omega)
                        have hb := params.hbudget
                        have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by
                          rw [Nat.sub_one_mul]; omega
                        omega)
                      (by unfold totalTC eBaseDefaultVMul; omega))
                    * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest)
                          + (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                        + 2 * (cm + rest))))))

-- `phiTwin` restated as `≥ 1/8 − ε` reversible Born success — literally the twin capstone with the
-- post-oracle vector abbreviated by `phiTwin`.
set_option maxHeartbeats 2000000 in
theorem phiTwin_success (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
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
            (phiTwin S wEmax wMmax cm rest ginv y_inv_inv params) :=
  ehMul_from_zero_prepScratch_success_concrete_BennettRev S wEmax wMmax cm rest ginv y_inv_inv params hnw

open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep (ehTwoBaseAtMulInitState)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (foldIdealStateAtMul)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (concatWidths mixedScheduleV)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel
  (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettValueWeld
  (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev_wellTyped)

/-- The schedule/amplitude choices that make the pipeline's `foldIdealStateAtMul … 0` equal the
    from-|0…0⟩ init state (via `foldIdealStateAtMul_ehInput_eq_initState`). -/
abbrev wSched (S : EHWeldSetting) (wEmax : Nat) : ℕ → ℕ :=
  concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)

abbrev gSched (S : EHWeldSetting) (wEmax : Nat) : ℕ → ℕ :=
  mixedScheduleV S.g S.y_inv
    (concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax))
    (numWindows S.ℓ wEmax)

abbrev cSched (S : EHWeldSetting) (wEmax : Nat) : ℕ → ℂ :=
  cFlatV (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) (ehInput S.ℓ S.m)

-- **★ SHARED `h_init` / `h_post` for the measured pipeline channel(s).**  This is the heavy
-- (4M-heartbeat) init-image + twin-reconstruction common to the measured Bennett density channel
-- (`measuredBennettPipeline_channel`, below) AND — via downstream re-use — the flat measured-unary
-- pipeline channel (`measuredUnaryPipeline_channel`, D5) and its split-PC variant
-- (`measuredUnaryPipelineSplitPC_channel`, D5′).  All three used to reconstruct this block VERBATIM;
-- extracting it at this upstream original site means it elaborates ONCE.  The channel theorems are
-- thin wrappers: they obtain `⟨h_init, h_post⟩` and feed it to their respective reduction lemma.
set_option maxHeartbeats 4000000 in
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
  -- abbreviations for the fold state and oracle (NOT `Le` — folding a dimension breaks dependent rw).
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

-- **The measured pipeline channel = `pureDensity (colReindex phiTwin)`.**  THIN wrapper: obtains the
-- shared `⟨h_init, h_post⟩` from `pipelineTwinData` (the heavy 4M reconstruction) and feeds them, with
-- the schedule-fit `hwk`/`hkfit`, to `measured_pipeline_channel_reduction`.
set_option maxHeartbeats 2000000 in
theorem measuredBennettPipeline_channel
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    FormalRV.Framework.BaseCom.c_eval (measuredBennettPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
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
  unfold measuredBennettPipeline
  exact measured_pipeline_channel_reduction wEmax wMmax (cm + rest)
    (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
      + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
    S.N cm (2 * (cm + rest)) (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
    (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv
    (wSched S wEmax) (gSched S wEmax) (cSched S wEmax) _ _ _
    (by have := params.hwMmax; have := params.hwEmax; omega) hb1 params.hwMmax
    (by
      have hspan : cuccaroAdder.span (cm + rest) = 2 * (cm + rest) + 1 := rfl
      unfold expTopIdxVMul; omega)
    hwk hkfit h_init h_post

-- **★★★ THE FINAL MEASURED-DENSITY EH SUCCESS THEOREM — c2 and the Bennett weld CLOSED.**  For the
-- LITERAL measured Bennett pipeline circuit `C = measuredBennettPipeline S …` (init ; measured two-base
-- Gray/Bennett oracle ; `U_post`) run from `|0…0⟩` (`ρ₀ = pureDensity (basis0 fullDim)`), the measured
-- density's OWN good-outcome Born mass over the EH `goodPairControls` set is at least the reversible
-- twin's `≥ 1/8 − 2·(nY+nX)·√(4·(2·mulNumWin/2^cm))`.  Assembled from `good_outcome_density_transport`
-- (transport across the pure channel), the channel equality `measuredBennettPipeline_channel` (c2,
-- PROVEN), the reversible twin capstone bound `phiTwin_success`
-- (= `ehMul_from_zero_prepScratch_success_concrete_BennettRev`), and `prob_partial_meas_colReindex`
-- (the control marginal is invariant under the dimension regrouping).
set_option maxHeartbeats 1000000 in
theorem ehMul_from_zero_measured_density_success_BennettRev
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
              (measuredBennettPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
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
    (measuredBennettPipeline S wEmax wMmax cm rest ginv y_inv_inv params)
    (FormalRV.Shor.MeasuredQPE.pureDensity
      (basis0 (expTopIdxVMul wEmax wMmax (cm + rest)
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
          + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        + 2 * (cm + rest))))
    (colReindex (fullDim_eq_Bdim wEmax wMmax (cm + rest)
        (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))).symm
      (phiTwin S wEmax wMmax cm rest ginv y_inv_inv params)) _
    (measuredBennettPipeline_channel S wEmax wMmax cm rest ginv y_inv_inv params) ?_
  -- the reversible Born mass on `colReindex … phiTwin` = that on `phiTwin` (marginal invariant), ≥ bound.
  rw [Finset.sum_congr rfl (fun x _ =>
    prob_partial_meas_colReindex
      (fullDim_eq_Bdim wEmax wMmax (cm + rest)
        (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
        (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))).symm
      (phiTwin S wEmax wMmax cm rest ginv y_inv_inv params) x.val)]
  exact phiTwin_success S wEmax wMmax cm rest ginv y_inv_inv params hnw

end

end Final

/-! ### §5. Final kernel-cleanliness gates. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.phiTwin_success
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.measuredBennettPipeline_channel
#verify_clean FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity.ehMul_from_zero_measured_density_success_BennettRev

end FormalRV.Audit.GidneyEkera2021.EHGrayBennettMeasuredDensity
