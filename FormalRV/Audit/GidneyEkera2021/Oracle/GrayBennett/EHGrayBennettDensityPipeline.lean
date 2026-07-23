/-
  FormalRV.Audit.GidneyEkera2021.EHGrayBennettDensityPipeline — sub-part c2, WIP scratch.
  Building the four sub-pieces toward the measured-density pipeline weld.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettPipelineWeld
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EHBennettOracleWeld
import FormalRV.Shor.MeasuredQPEOutputDecomp
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulTwoCosetPlacement
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHGrayBennettDensityPipeline

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.Gate
open FormalRV.SQIRPort
open FormalRV.BQAlgo
open FormalRV.Audit.GidneyEkera2021.EHGrayOracle (WorkspaceClean expMulInputAccOfVMul_workspaceClean)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement (basis0_eq_ftv)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
  (expTopIdxVMul eBaseDefaultVMul cosetBandStateTwoAtMul cosetBandStateTwoExpSuperRAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFootprint (expMulInputAccOfVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (foldIdealStateAtMul)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (mulResidueV)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep (kron_finset_sum_left)
open FormalRV.Framework (kron_vec_smul_left)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW concatWidths)
open Matrix

noncomputable section

/-! ## Sub-piece (ii): gate-lifting identity —
    `uc_eval (map_qubits id (Gate.toUCom coreDim G) : BaseUCom fullDim) = uc_eval (Gate.toUCom fullDim G)`
    when all of `G`'s wires are `< coreDim ≤ fullDim`. -/

theorem map_qubits_id_toUCom_eq (coreDim fullDim : Nat) (G : Gate) :
    (map_qubits (fun q => q) (Gate.toUCom coreDim G) : FormalRV.Framework.BaseUCom fullDim)
      = Gate.toUCom fullDim G := by
  induction G with
  | I => rfl
  | X q => rfl
  | CX c t => rfl
  | CCX a b c => rfl
  | seq g₁ g₂ ih₁ ih₂ =>
    show FormalRV.Framework.UCom.seq (map_qubits (fun q => q) (Gate.toUCom coreDim g₁))
          (map_qubits (fun q => q) (Gate.toUCom coreDim g₂))
        = FormalRV.Framework.UCom.seq (Gate.toUCom fullDim g₁) (Gate.toUCom fullDim g₂)
    rw [ih₁, ih₂]

theorem uc_eval_map_qubits_id_toUCom_eq (coreDim fullDim : Nat) (G : Gate) :
    FormalRV.Framework.uc_eval
        (map_qubits (fun q => q) (Gate.toUCom coreDim G) : FormalRV.Framework.BaseUCom fullDim)
      = FormalRV.Framework.uc_eval (Gate.toUCom fullDim G) := by
  rw [map_qubits_id_toUCom_eq]

/-! ## Sub-piece (i) generic building block: fuse `kron(f_to_vec core f, basis0 scratch)` into one
    `f_to_vec (core+scratch)` of the extended funbool, and preserve `WorkspaceClean`. -/

/-- The scratch-extended funbool: `f` on the core wires `[0,core)`, `false` on the scratch. -/
def extendZero (core : Nat) (f : Nat → Bool) : Nat → Bool :=
  fun j => if j < core then f j else false

/-- The scratch-extended funbool restricted to the scratch is `false`. -/
private theorem extendZero_high (core scratch : Nat) (f : Nat → Bool) :
    (fun j => (extendZero core f) (core + j)) = (fun _ => false : Nat → Bool) := by
  funext j
  unfold extendZero
  rw [if_neg (by omega)]

/-- **The kron/`f_to_vec` fusion.**  `kron(f_to_vec core f, basis0 scratch)` is the single
    `f_to_vec (core+scratch)` of the scratch-extended funbool. -/
theorem kron_ftv_basis0_eq_extendZero (core scratch : Nat) (f : Nat → Bool) :
    kron_vec (f_to_vec core f) (basis0 scratch)
      = f_to_vec (core + scratch) (extendZero core f) := by
  rw [f_to_vec_kron_split core scratch (extendZero core f), basis0_eq_ftv scratch]
  congr 1
  · refine FormalRV.SQIRPort.f_to_vec_congr _ _ _ (fun i hi => ?_)
    unfold extendZero
    rw [if_pos hi]
  · rw [extendZero_high core scratch f]

/-- **`WorkspaceClean` is preserved by scratch-extension.**  The ctrl (`0`) and AND-ladder
    (`ulookup_and_idx i = 2i+2 ≤ 2(wEmax+wMmax) < core`) all live on the core wires, so
    extending with `false` above `core` leaves them untouched — provided the core dimension is at
    least `1 + 2(wEmax+wMmax)`. -/
theorem workspaceClean_extendZero (wEmax wMmax core : Nat)
    (hcore : 1 + 2 * (wEmax + wMmax) ≤ core) (f : Nat → Bool)
    (hwc : WorkspaceClean wEmax wMmax f) :
    WorkspaceClean wEmax wMmax (extendZero core f) := by
  refine ⟨?_, fun i hi => ?_⟩
  · unfold extendZero
    rw [if_pos (by unfold ulookup_ctrl_idx; omega)]
    exact hwc.1
  · unfold extendZero
    rw [if_pos (by unfold ulookup_and_idx; omega)]
    exact hwc.2 i hi

/-! ## Sub-piece (i): the CORE init state, kron'd with the clean scratch, as a `WorkspaceClean`
    fullDim superposition.

    `foldIdealStateAtMul … 0` unfolds (`cosetBandStateTwoExpSuperRAtMul → cosetBandStateTwoAtMul`) into
    a triple sum `∑_e ∑_va ∑_vy coef • f_to_vec coreDim (expMulInputAccOfVMul …)`; each basis is
    `WorkspaceClean` (`expMulInputAccOfVMul_workspaceClean`).  Distributing `kron … (basis0 scratch)`
    over the sums and fusing each term with `kron_ftv_basis0_eq_extendZero` turns the whole thing into a
    triple sum of `f_to_vec (coreDim+scratch)` of scratch-extended (still `WorkspaceClean`) funbools. -/

/-- The scratch-extended EH input basis funbool. -/
def ehExtBasis (wEmax wMmax bits Le scratch va vy e : Nat) : Nat → Bool :=
  extendZero (expTopIdxVMul wEmax wMmax bits Le)
    (expMulInputAccOfVMul cuccaroAdder wEmax wMmax bits Le va vy e)

/-- Every scratch-extended EH input basis funbool is `WorkspaceClean` (core is `≥ 1+2(wEmax+wMmax)`). -/
theorem ehExtBasis_workspaceClean (wEmax wMmax bits Le scratch va vy e : Nat) :
    WorkspaceClean wEmax wMmax (ehExtBasis wEmax wMmax bits Le scratch va vy e) := by
  unfold ehExtBasis
  refine workspaceClean_extendZero wEmax wMmax _ ?_ _
    (expMulInputAccOfVMul_workspaceClean wEmax wMmax bits Le va vy e)
  unfold expTopIdxVMul
  omega

/-- **★ Sub-piece (i) — CORE `cosetBandStateTwoAtMul` kron scratch = a `WorkspaceClean` double sum.** -/
theorem kron_cosetBandStateTwoAtMul_basis0
    (wEmax wMmax bits Le N cm rAcc rY e scratch : Nat) :
    kron_vec (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e) (basis0 scratch)
      = ∑ va ∈ cosetWindow (2 ^ bits) N cm rAcc, ∑ vy ∈ cosetWindow (2 ^ bits) N cm rY,
          (((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ)
            • f_to_vec (expTopIdxVMul wEmax wMmax bits Le + scratch)
                (ehExtBasis wEmax wMmax bits Le scratch (va : Nat) (vy : Nat) e)) := by
  unfold cosetBandStateTwoAtMul
  rw [kron_finset_sum_left]
  refine Finset.sum_congr rfl (fun va _ => ?_)
  rw [kron_finset_sum_left]
  refine Finset.sum_congr rfl (fun vy _ => ?_)
  rw [kron_vec_smul_left, kron_vec_smul_left, kron_ftv_basis0_eq_extendZero]
  rfl

/-- **★ Sub-piece (i) — the CORE `foldIdealStateAtMul … 0` kron the clean scratch = a `WorkspaceClean`
    TRIPLE sum at fullDim.**  `foldIdealStateAtMul` unfolds to
    `∑_e c_e • cosetBandStateTwoAtMul … (R e) e`; distributing the kron with `basis0 scratch` over the
    `e`-sum and applying `kron_cosetBandStateTwoAtMul_basis0` per term. -/
theorem kron_foldIdealStateAtMul_basis0
    (wEmax wMmax bits Le N cm scratch : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ) :
    kron_vec (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0) (basis0 scratch)
      = ∑ e ∈ Finset.range (2 ^ Le),
          c e • ∑ va ∈ cosetWindow (2 ^ bits) N cm 0,
                  ∑ vy ∈ cosetWindow (2 ^ bits) N cm (mulResidueV w gSchedule N e 0),
            (((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ)
              • f_to_vec (expTopIdxVMul wEmax wMmax bits Le + scratch)
                  (ehExtBasis wEmax wMmax bits Le scratch (va : Nat) (vy : Nat) e)) := by
  unfold foldIdealStateAtMul cosetBandStateTwoExpSuperRAtMul
  rw [kron_finset_sum_left]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [kron_vec_smul_left, kron_cosetBandStateTwoAtMul_basis0]

/-! ## Sub-piece (i) — flatten the triple sum into a SINGLE `∑ i ∈ s` so L7 can fire.

    L7 (`ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett_channel`) is stated for a single
    `∑ i ∈ s, α i • f_to_vec dim (e i)` with `∀ i ∈ s, WorkspaceClean (e i)`.  The init state is a
    dependent triple sum over `e`, `va`, `vy` (the inner `vy`-window depends on `e` via `mulResidueV`),
    so we flatten it with a dependent `Finset.sigma`. -/

/-- The flattened index set for the init superposition: `Σ e ∈ range(2^Le), cosetWindow(0) ×ˢ
    cosetWindow(mulResidueV … e)`. -/
def ehInitIndex (bits Le N cm : Nat) (w gSchedule : ℕ → ℕ) :
    Finset (Σ _ : ℕ, Fin (2 ^ bits) × Fin (2 ^ bits)) :=
  (Finset.range (2 ^ Le)).sigma (fun e =>
    (cosetWindow (2 ^ bits) N cm 0) ×ˢ (cosetWindow (2 ^ bits) N cm (mulResidueV w gSchedule N e 0)))

/-- The flattened amplitude. -/
noncomputable def ehInitAmp (bits cm : Nat) (c : ℕ → ℂ) :
    (Σ _ : ℕ, Fin (2 ^ bits) × Fin (2 ^ bits)) → ℂ :=
  fun i => c i.1 * (((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) * ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ))

/-- The flattened basis funbool. -/
def ehInitBasis (wEmax wMmax bits Le scratch : Nat) :
    (Σ _ : ℕ, Fin (2 ^ bits) × Fin (2 ^ bits)) → Nat → Bool :=
  fun i => ehExtBasis wEmax wMmax bits Le scratch (i.2.1 : Nat) (i.2.2 : Nat) i.1

/-- **★ Sub-piece (i) — the CORE init state kron scratch, as a SINGLE `∑ i ∈ s` `WorkspaceClean`
    superposition.**  The flat single sum equals the triple sum of `kron_foldIdealStateAtMul_basis0`
    via `Finset.sum_sigma` + `Finset.sum_product`, ready to feed L7 directly. -/
theorem kron_foldIdealStateAtMul_basis0_flat
    (wEmax wMmax bits Le N cm scratch : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ) :
    kron_vec (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0) (basis0 scratch)
      = ∑ i ∈ ehInitIndex (bits := bits) Le N cm w gSchedule,
          (ehInitAmp bits cm c i)
            • f_to_vec (expTopIdxVMul wEmax wMmax bits Le + scratch)
                (ehInitBasis wEmax wMmax bits Le scratch i) := by
  rw [kron_foldIdealStateAtMul_basis0]
  unfold ehInitIndex ehInitAmp ehInitBasis
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.smul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl (fun va _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun vy _ => ?_)
  rw [smul_smul, smul_smul, mul_assoc]

/-- Every flattened basis funbool is `WorkspaceClean`. -/
theorem ehInitBasis_workspaceClean (wEmax wMmax bits Le scratch : Nat)
    (i : Σ _ : ℕ, Fin (2 ^ bits) × Fin (2 ^ bits)) :
    WorkspaceClean wEmax wMmax (ehInitBasis wEmax wMmax bits Le scratch i) :=
  ehExtBasis_workspaceClean wEmax wMmax bits Le scratch _ _ _

/-! ## Sub-piece (iv), part 1: fire L7 on the flat init density — the ORACLE-STAGE density push.

    The measured two-base oracle's channel on `pureDensity (kron(foldIdealStateAtMul…0, basis0))` at
    `fullDim` equals `pureDensity` of the reversible twin oracle (`…BennettRev` at `fullDim`) acting on
    the same vector — coherences intact.  Combines L7
    (`ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett_channel`) fired at `dim := fullDim` on the
    flat `WorkspaceClean` superposition (sub-piece (i) + `ehInitBasis_workspaceClean`) with the
    outer-product repackaging `conj_outer_product`.  `fullDim = expTopIdxVMul … + scratch`. -/
theorem measuredOracle_stage_push
    (wEmax wMmax bits Le N cm scratch : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits + Le
        ≤ expTopIdxVMul wEmax wMmax bits Le + scratch)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hkfit : ∀ k, k < nY + nX →
        prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ Le) :
    c_eval
        (EHGrayBennettOracleChannel.ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett
          (expTopIdxVMul wEmax wMmax bits Le + scratch) wEmax wMmax bits N wY wX nX nY
          g ginv y_inv y_inv_inv)
        (FormalRV.Shor.MeasuredQPE.pureDensity
          (kron_vec (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0) (basis0 scratch)))
      = FormalRV.Shor.MeasuredQPE.pureDensity
          (FormalRV.Framework.uc_eval
              (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le + scratch)
                (EHGrayBennettOracleChannel.ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev
                  wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
            * kron_vec (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0)
                (basis0 scratch)) := by
  rw [kron_foldIdealStateAtMul_basis0_flat wEmax wMmax bits Le N cm scratch w gSchedule c]
  unfold FormalRV.Shor.MeasuredQPE.pureDensity
  rw [EHGrayBennettOracleChannel.ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett_channel
        wEmax wMmax bits Le N wY wX nX nY g ginv y_inv y_inv_inv
        (ehInitIndex (bits := bits) Le N cm w gSchedule)
        (ehInitAmp bits cm c) (ehInitBasis wEmax wMmax bits Le scratch)
        hwEM hb1 hwMmax hdim hwk hkfit
        (fun i _ => ehInitBasis_workspaceClean wEmax wMmax bits Le scratch i),
      FormalRV.Shor.MeasuredANDUncompute.conj_outer_product]

/-! ## Sub-piece (iv): the full measured-pipeline density weld, reduced to the two remaining obligations.

    Assemble the measured circuit
      `C = embedU initGate ; measuredOracle ; embedU U_post`
    where `U_post` is the post-oracle unitary stage (perm ; colReindex ; bit-reverse ; QFT).  Its channel
    on `ρ₀ = pureDensity (basis0 fullDim)` is:
      • stage 1 (`embedU initGate`) → `pureDensity (uc_eval initGate · basis0)` — and if the init gate
        realizes `kron(foldIdealStateAtMul…0, basis0 scratch)` (hypothesis `h_init`, discharged by
        `uc_eval_ehTwoBaseAtMulInitGateWithScratch` + `foldIdealStateAtMul_ehInput_eq_initState` at the
        call site), this is the flat `WorkspaceClean` superposition;
      • stage 2 (measured oracle) → fire `measuredOracle_stage_push` (L7) → `pureDensity (oracleRev · …)`;
      • stage 3 (`embedU U_post`) → `pureDensity (uc_eval U_post · oracleRev · …)`.
    The result equals `pureDensity φ_twin` iff `uc_eval U_post · (oracleRev · kron(init,basis0))` equals
    φ_twin's post-oracle operator applied to the same vector (hypothesis `h_post`).  This lemma discharges
    the two `embedU` pushes and the L7 oracle push UNCONDITIONALLY, reducing the whole `h_channel` to
    `h_init` (init realization) and `h_post` (the post-oracle operator = a circuit `U_post`) — the latter
    being exactly the perm/colReindex-as-circuit obligation (sub-piece (iii), the open blocker), the
    bit-reverse and QFT parts of which are already `uc_eval` unitaries. -/
theorem measured_pipeline_channel_reduction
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
                (EHGrayBennettOracleChannel.ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev
                  wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
            * kron_vec (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0) (basis0 scratch))
        = φ_twin) :
    c_eval
        (Com.useq (Com.useq
          (Com.embedU initGate)
          (EHGrayBennettOracleChannel.ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett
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
      measuredOracle_stage_push wEmax wMmax bits Le N cm scratch wY wX nX nY g ginv y_inv y_inv_inv
        w gSchedule c hwEM hb1 hwMmax hdim hwk hkfit,
      FormalRV.Shor.MeasuredQPEOutputDecomp.c_eval_embedU_pureDensity]
  unfold SQIRPort.uc_eval
  rw [h_post]

end

/-! ## Kernel-cleanliness gates. -/

#verify_clean map_qubits_id_toUCom_eq
#verify_clean uc_eval_map_qubits_id_toUCom_eq
#verify_clean kron_ftv_basis0_eq_extendZero
#verify_clean workspaceClean_extendZero
#verify_clean ehExtBasis_workspaceClean
#verify_clean kron_cosetBandStateTwoAtMul_basis0
#verify_clean kron_foldIdealStateAtMul_basis0
#verify_clean kron_foldIdealStateAtMul_basis0_flat
#verify_clean ehInitBasis_workspaceClean
#verify_clean measuredOracle_stage_push
#verify_clean measured_pipeline_channel_reduction

end FormalRV.Audit.GidneyEkera2021.EHGrayBennettDensityPipeline
