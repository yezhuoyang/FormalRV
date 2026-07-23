/-
  FormalRV.Audit.GidneyEkera2021.EHMulSuccess — the HBITS-FREE coherent-QFT ≥1/8−error success capstone for the
  two-base folded oracle built on the NEW gate `ehWindowInPlaceReducedAtMul`.

  This is the AtMul (hbits-free) analogue of Rounds 69 + 70 (EHTwoBaseFoldAdapterAt / EHTwoBaseFoldEncAt /
  EHTwoBaseFoldNormAt / EHTwoBaseFoldAdapterWeldAt / EHTwoBaseFoldSuccessAt), rebuilt on the Round-68 AtMul
  two-base pmDist bound `ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le` (from `EHMulFoldTwoBase`) and the
  AtMul band machinery in `EHMulTwoCoset`.  NO `numWin * wM = bits` assumption ANYWHERE; the error term uses
  `mulNumWin bits wMmax`.

  Landed (all `#verify_clean`, axioms ⊆ {propext, Classical.choice, Quot.sound}):
   • [C/Round 69] `adapterDim_eqVMul`, `ehTwoBaseWindowedInPlaceReducedFoldAtMul_post_qft_pmDist_le`,
     `adapter_post_qft_pmDist_leAtMul` — pmDist transport through `permState (cosetBandSwapVMul)` +
     `colReindex` + `flatControlBitReverse` + coherent `liftedTwoRegQFT`.
   • [D/Round 70 A–E] `cosetBandStateTwoAtMul_inner_delta`, `encAtMul` + `encAtMul_orth_finN`,
     `twoBaseFoldIdealTargetStateAtMul_eq_encKron`, `cosetBandStateTwoAtMul_orth`,
     `pmNorm_foldIdealStateAtMul_le`, `swap_reindex_encKronAtMul`, `adapter_ideal_encoded_weldAtMul`,
     `adapter_ideal_qft_marginal_group_fibreAtMul`, `adapter_post_qft_measured_good_transfer_normalizedAtMul`,
     `adapter_post_qft_group_fibre_good_transferAtMul`.
   • [E/Round 70 F] `adapter_post_qft_physical_good_prob_ge_eighth_minus_error_exactWidthAtMul`,
     `adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul` — physical good prob of the
     LITERAL hbits-free folded oracle + real bit-reversal adapter + coherent QFT
     `≥ 1/8 − 2·(nY+nX)·√(4·(1·(2·mulNumWin bits wMmax/2^cm)))` under `EHNoWrap`.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.  Coherent ideal QFT scope only
  (NOT the paper's semi-classical/recycled QFT); resource counting remains out of scope.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulFoldTwoBase
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldAdapter
import FormalRV.Audit.GidneyEkera2021.Modexp.CosetEncoded.EHCosetEncodedMarginal
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFoldNorm
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldSuccessAt
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulSuccess

open FormalRV.BQAlgo
open FormalRV.Framework
open FormalRV.Framework (uc_eval uc_eval_unitary_of_wellTyped kron_vec kron_vec_apply kron_vec_high
  kron_vec_low bitReverseVal basis_vector kron_vec_combine kron_vec_high_combine kron_vec_low_combine
  normSq_sum_apply_orth)
open FormalRV.SQIRPort (prob_partial_meas kron_vec_inner_split)
open FormalRV.Shor.Approx (pmDist pmNorm pmDist_matrix_unitary_invariant)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState cosetState)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow)
open FormalRV.Shor.GidneyInPlace.CosetStateOrthonormal (cosetState_inner)
open FormalRV.Shor.CosetBornWeight (bornWeightOn)
open FormalRV.QFT.TwoRegisterQFT
  (liftedTwoRegQFT twoRegLabelEncodedOracleState fiberCtrl
   prob_partial_meas_twoRegLabelEncodedQFTMeasState)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (expBasis digitSwapFun)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm (expBasis_orth expBasis_apply)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist
  (liftedTwoRegQFT_wellTyped pmDist_colReindex_invariant pmDist_permState_invariant
   pmNorm_matrix_unitary_invariant pmNorm_colReindex_invariant pmNorm_permState_invariant
   good_set_diff_le_two_pmDist)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter
  (flatControlBitReverse flatControlBitReverse_wellTyped flatControlBitReverse_kron_term)
open FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal
  (ehCosetLabel ehCoset_finN_fibreSum_eq_group_fibreSum)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW concatWidths mixedScheduleV mixedInvScheduleV widthsOf numWindows prefixW_widthsOf
   widthsOf_pos_le prefixW_succ prefixW_mono prefixW_concat_high mulResidueV)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulWidths mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace (ehWindowInPlaceReducedAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV cFlatV_normSq_sum mulResidueV_lt)

open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes kPair)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
  (EHWeldSetting EHNoWrap groupFibreSum groupGoodMeasProb)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess
  (goodPairControls ehInput_normSq_sum_eq_one eh_group_fibre_good_sum_ge_eighth_of_noWrap)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccessAt (adapter_goodPair_group_fibre_sum_eqAt)

/-! ### C (Round 69) — the register-order dimension bridge + post-QFT pmDist transport. -/

/-- **★ The register-order dimension bridge (AtMul, control HIGH).**  `liftedTwoRegQFT LX LY dataDim` lives at
    `(LX+LY)+eBaseDefaultVMul`; the Round-68 AtMul states live at `expTopIdxVMul … (LY+LX)`. -/
theorem adapterDim_eqVMul (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ) (nX nY : Nat) :
    (prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax bits
      = expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) := by
  unfold expTopIdxVMul eBaseDefaultVMul
  omega

/-- **★★★ Round 69 (QFT) — the Round-68 AtMul pmDist bound SURVIVES `permState (cosetBandSwapVMul)`,
    `colReindex (adapterDim_eqVMul)` and the coherent two-register QFT.** -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_post_qft_pmDist_le
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY) :
    pmDist
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
          * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
              (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                    (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
                  * foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
                      (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
                      (cFlatV wY nY c) 0)))
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
          * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
              (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                (twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c)))
      ≤ (↑(nY + nX)) * Real.sqrt (4 * ((∑ x ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ y ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c x y))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))) := by
  have hUq : (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultVMul wEmax wMmax bits))).conjTranspose
      * uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (liftedTwoRegQFT_wellTyped (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits) hLX hLY)
  rw [pmDist_matrix_unitary_invariant _ hUq, pmDist_colReindex_invariant, pmDist_permState_invariant]
  exact ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le wEmax wMmax bits N wY wX nX nY g ginv
    y_inv y_inv_inv cm c hwMmax hwEM hb1 hN hnw hN1 hnX hgg hyi hwC hbudget hle

/-- **★★★ Round 69 (adapter) — the deviation SURVIVES the front bit-reversal adapter too.** -/
theorem adapter_post_qft_pmDist_leAtMul
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY) :
    pmDist
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
          * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
              * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
                  (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                    (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv
                          y_inv y_inv_inv))
                      * foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
                          (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
                          (cFlatV wY nY c) 0))))
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
          * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
              * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
                  (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                    (twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c))))
      ≤ (↑(nY + nX)) * Real.sqrt (4 * ((∑ x ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ y ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c x y))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))) := by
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
  rw [pmDist_matrix_unitary_invariant _ hUq, pmDist_matrix_unitary_invariant _ hUa,
      ← pmDist_matrix_unitary_invariant
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))) hUq]
  exact ehTwoBaseWindowedInPlaceReducedFoldAtMul_post_qft_pmDist_le wEmax wMmax bits N wY wX nX nY g ginv
    y_inv y_inv_inv cm c hwMmax hwEM hb1 hN hnw hN1 hnX hgg hyi hwC hbudget hle hLX hLY

/-! ### D (Round 70 A/B) — the data-band encoding `encAtMul` + orthonormality + ideal target factorization. -/

/-- **★ The SESQUILINEAR paired-index factor** (AtMul; NO `hbits`). -/
theorem cosetBandStateTwoAtMul_inner_embed2_factor (wEmax wMmax bits Le N cm rAcc rY rY' e : Nat)
    (za zy : Fin (2 ^ bits)) :
    starRingEnd ℂ (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY' e
          (bandEmbed2AtMul wEmax wMmax bits Le e (za, zy)) 0)
        * cosetBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e
          (bandEmbed2AtMul wEmax wMmax bits Le e (za, zy)) 0
      = (starRingEnd ℂ (cosetState (2 ^ bits) N cm rAcc za 0) * cosetState (2 ^ bits) N cm rAcc za 0)
        * (starRingEnd ℂ (cosetState (2 ^ bits) N cm rY' zy 0) * cosetState (2 ^ bits) N cm rY zy 0) := by
  rw [cosetBandStateTwoAtMul_apply_embed2 wEmax wMmax bits Le N cm rAcc rY' e za zy,
      cosetBandStateTwoAtMul_apply_embed2 wEmax wMmax bits Le N cm rAcc rY e za zy]
  simp only [cosetState]
  have hu : starRingEnd ℂ ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) = ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  by_cases hza : za ∈ cosetWindow (2 ^ bits) N cm rAcc
  · by_cases hzy' : zy ∈ cosetWindow (2 ^ bits) N cm rY' <;>
      by_cases hzy : zy ∈ cosetWindow (2 ^ bits) N cm rY <;>
      simp only [hza, hzy', hzy, and_true, and_false, if_true, if_false, true_and, false_and,
        map_mul, hu, map_zero, mul_zero, zero_mul] <;> ring
  · simp only [hza, false_and, and_false, if_false, map_zero, zero_mul, mul_zero, if_neg hza]

/-- **★★ The two-coset ℓ² inner product FACTORS** into (accumulator coset inner) × (Y coset inner) (AtMul). -/
theorem cosetBandStateTwoAtMul_inner (wEmax wMmax bits Le N cm rAcc rY rY' e : Nat) :
    (∑ i : Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le),
        starRingEnd ℂ (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY' e i 0)
          * cosetBandStateTwoAtMul wEmax wMmax bits Le N cm rAcc rY e i 0)
      = (∑ za : Fin (2 ^ bits),
            starRingEnd ℂ (cosetState (2 ^ bits) N cm rAcc za 0) * cosetState (2 ^ bits) N cm rAcc za 0)
        * (∑ zy : Fin (2 ^ bits),
            starRingEnd ℂ (cosetState (2 ^ bits) N cm rY' zy 0) * cosetState (2 ^ bits) N cm rY zy 0) := by
  rw [← Finset.sum_subset (Finset.subset_univ
        ((Finset.univ ×ˢ Finset.univ).image (bandEmbed2AtMul wEmax wMmax bits Le e)))
      (fun i _ hni => by
        rw [cosetBandStateTwoAtMul_apply_offEmbed2 wEmax wMmax bits Le N cm rAcc rY e i
              (fun va vy hib => hni (by
                rw [hib]
                exact Finset.mem_image_of_mem _
                  (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩))), mul_zero])]
  rw [Finset.sum_image
        (fun p _ p' _ h => bandEmbed2AtMul_injective wEmax wMmax bits Le e h),
      Finset.sum_congr rfl (fun p _ =>
        cosetBandStateTwoAtMul_inner_embed2_factor wEmax wMmax bits Le N cm rAcc rY rY' e p.1 p.2),
      Finset.sum_mul_sum]
  exact Finset.sum_product' (s := Finset.univ) (t := Finset.univ)
    (f := fun za zy =>
      (starRingEnd ℂ (cosetState (2 ^ bits) N cm rAcc za 0) * cosetState (2 ^ bits) N cm rAcc za 0)
        * (starRingEnd ℂ (cosetState (2 ^ bits) N cm rY' zy 0) * cosetState (2 ^ bits) N cm rY zy 0))

/-- **★★ The two-coset inner product is the Kronecker delta on the multiplicand residue** (AtMul; NO `hbits`). -/
theorem cosetBandStateTwoAtMul_inner_delta (wEmax wMmax bits Le N cm rY rY' e : Nat)
    (hN : 0 < N) (hrY : rY < N) (hrY' : rY' < N)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitY : rY + (2 ^ cm - 1) * N < 2 ^ bits) :
    (∑ i : Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le),
        starRingEnd ℂ (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 rY' e i 0)
          * cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 rY e i 0)
      = if rY = rY' then (1 : ℂ) else 0 := by
  rw [cosetBandStateTwoAtMul_inner wEmax wMmax bits Le N cm 0 rY rY' e,
      cosetState_inner (2 ^ bits) N cm 0 0 hN hN hN (by omega),
      cosetState_inner (2 ^ bits) N cm rY rY' hN hrY hrY' hfitY, if_pos rfl, one_mul]

/-- **The DATA-band encoding `encAtMul`** — target dim `eBaseDefaultVMul`. -/
noncomputable def encAtMul (wEmax wMmax bits Le N cm : Nat) (r : Fin N) :
    Matrix (Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits)) (Fin 1) ℂ :=
  dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 r.val 0 (fun v => v)

/-- **★★★ D (A) — the DATA-band encoding is ORTHONORMAL over `Fin N`** (AtMul; NO `hbits`). -/
theorem encAtMul_orth_finN (wEmax wMmax bits Le N cm : Nat)
    (hN : 0 < N)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfitAll : ∀ r : Fin N, r.val + (2 ^ cm - 1) * N < 2 ^ bits)
    (r r' : Fin N) :
    (∑ z : Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits),
        starRingEnd ℂ (encAtMul wEmax wMmax bits Le N cm r' z 0)
          * encAtMul wEmax wMmax bits Le N cm r z 0)
      = if r = r' then (1 : ℂ) else 0 := by
  unfold encAtMul
  have key := kron_vec_inner_split
    (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 r.val 0 (fun v => v))
    (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 r'.val 0 (fun v => v))
    (expBasis Le 0) (expBasis Le 0)
  rw [expBasis_orth Le 0 0 (Nat.two_pow_pos _) (Nat.two_pow_pos _), if_pos rfl, mul_one] at key
  have hbridge : (∑ z : Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits),
        starRingEnd ℂ (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 r'.val 0 (fun v => v) z 0)
          * dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 r.val 0 (fun v => v) z 0)
      = ∑ i : Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le),
          starRingEnd ℂ (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 r'.val 0 i 0)
            * cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 r.val 0 i 0 := by
    simp_rw [cosetBandStateTwoAtMul_eq_kron]
    exact key.symm
  rw [hbridge, cosetBandStateTwoAtMul_inner_delta wEmax wMmax bits Le N cm r.val r'.val 0 hN
      r.isLt r'.isLt hfit0 (hfitAll r)]
  simp only [Fin.val_eq_val]

/-- **★★★ D (B) — the Round-68 AtMul ideal target in DATA⊗EXPONENT kron form with the `encAtMul` factor.** -/
theorem twoBaseFoldIdealTargetStateAtMul_eq_encKron (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ) (hN : 0 < N) :
    twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c
      = ∑ x ∈ Finset.range (2 ^ prefixW wX nX), ∑ y ∈ Finset.range (2 ^ prefixW wY nY),
          c x y • kron_vec
            (encAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
              (ehCosetLabel g y_inv N hN x y))
            (expBasis (prefixW wY nY + prefixW wX nX) (x * 2 ^ prefixW wY nY + y)) := by
  unfold twoBaseFoldIdealTargetStateAtMul
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [cosetBandStateTwoAtMul_eq_kron]
  congr 1
  congr 1
  exact dataBandStateTwoAtMul_e_indep wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm 0
    (ehModexpGroupTarget g y_inv N x y) (x * 2 ^ prefixW wY nY + y) 0 (fun v => v)

/-! ### D (Round 70 Norm) — the exp-superposition normalization. -/

/-- **★★ The two-coset exponent-superposition summands are ORTHONORMAL across the exponent `e`** (AtMul). -/
theorem cosetBandStateTwoAtMul_orth (wEmax wMmax bits Le N cm : Nat) (R : ℕ → ℕ)
    (hN : 0 < N)
    (hfit : ∀ ee, R ee + (2 ^ cm - 1) * N < 2 ^ bits)
    (e e' : Nat) (he : e < 2 ^ Le) (he' : e' < 2 ^ Le) :
    (∑ y : Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le),
        starRingEnd ℂ (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (R e') e' y 0)
          * cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (R e) e y 0)
      = if e = e' then 1 else 0 := by
  by_cases hee : e = e'
  · subst hee
    rw [if_pos rfl]
    have hnorm := cosetBandStateTwoAtMul_normalized wEmax wMmax bits Le N cm 0 (R e) e hN
      (by have := hfit e; omega) (hfit e)
    have hconv : (∑ y : Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le),
          starRingEnd ℂ (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (R e) e y 0)
            * cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (R e) e y 0)
        = ((bornWeightOn (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (R e) e)
              Finset.univ : ℝ) : ℂ) := by
      unfold bornWeightOn
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun y _ => Complex.normSq_eq_conj_mul_self.symm)
    rw [hconv, hnorm, Complex.ofReal_one]
  · rw [if_neg hee, cosetBandStateTwoAtMul_eq_kron, cosetBandStateTwoAtMul_eq_kron]
    have hsplit := kron_vec_inner_split
      (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (R e) e (fun v => v))
      (dataBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (R e') e' (fun v => v))
      (expBasis Le e) (expBasis Le e')
    rw [expBasis_orth Le e e' he he', if_neg hee, mul_zero] at hsplit
    exact hsplit

/-- **★★★ The exp-superposition NORMALIZATION** (AtMul): `pmNorm² = ∑ₑ‖c e‖²`. -/
theorem pmNorm_cosetBandStateTwoExpSuperRAtMul_sq (wEmax wMmax bits Le N cm : Nat)
    (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hN : 0 < N)
    (hfit : ∀ ee, R ee + (2 ^ cm - 1) * N < 2 ^ bits) :
    pmNorm (cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm R c) ^ 2
      = ∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e) := by
  have hpt : ∀ y : Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le),
      (cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm R c) y 0
        = ∑ j : Fin (2 ^ Le),
            c j.val * (cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (R j.val) j.val) y 0 := by
    intro y
    unfold cosetBandStateTwoExpSuperRAtMul
    rw [Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range
        (fun e => (c e • cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (R e) e) y 0)]
    exact Finset.sum_congr rfl (fun j _ => by rw [Matrix.smul_apply, smul_eq_mul])
  unfold pmNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _))]
  simp_rw [hpt]
  rw [normSq_sum_apply_orth
      (fun j : Fin (2 ^ Le) =>
        cosetBandStateTwoAtMul wEmax wMmax bits Le N cm 0 (R j.val) j.val)
      (fun j j' => by
        rw [cosetBandStateTwoAtMul_orth wEmax wMmax bits Le N cm R hN hfit j.val j'.val
              j.isLt j'.isLt]
        simp only [Fin.val_eq_val])
      (fun j => c j.val)]
  exact Fin.sum_univ_eq_sum_range (fun e => Complex.normSq (c e)) _

/-- **★★★ The fold ideal state at ANY pass `t` is `ℓ²`-normalized** (AtMul) whenever the coefficient mass ≤ 1. -/
theorem pmNorm_foldIdealStateAtMul_le (wEmax wMmax bits Le N cm : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (t : Nat) (hN : 0 < N) (hN1 : 1 < N)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hnorm : (∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e)) ≤ 1) :
    pmNorm (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c t) ≤ 1 := by
  have hfit : ∀ ee, mulResidueV w gSchedule N ee t + (2 ^ cm - 1) * N < 2 ^ bits := fun ee => by
    have := mulResidueV_lt w gSchedule N ee t hN1; omega
  have hsq := pmNorm_cosetBandStateTwoExpSuperRAtMul_sq wEmax wMmax bits Le N cm
    (fun e => mulResidueV w gSchedule N e t) c hN hfit
  unfold foldIdealStateAtMul
  have hle1 : pmNorm (cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm
      (fun e => mulResidueV w gSchedule N e t) c) ^ 2 ≤ 1 := by rw [hsq]; exact hnorm
  nlinarith [hle1, sq_nonneg (pmNorm (cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm
      (fun e => mulResidueV w gSchedule N e t) c) - 1)]

/-! ### D (Round 70 Weld) — the swap/reindex + encoded weld + QFT-marginal group fibre + measured transfer. -/

/-- **★★ D (per term) — the swap + register-reorder cast on ONE `kron_vec` term** (AtMul). -/
theorem swap_reindex_kron_termAtMul (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ) (nX nY : Nat)
    (A : Matrix (Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits)) (Fin 1) ℂ) (v : Nat) :
    colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
        (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
          (kron_vec A (expBasis (prefixW wY nY + prefixW wX nX) v)))
      = kron_vec (expBasis (prefixW wX nX + prefixW wY nY) v) A := by
  funext j col
  obtain rfl : col = 0 := Subsingleton.elim col 0
  unfold colReindex
  set i : Fin (2 ^ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX)) :=
    Fin.cast (congrArg (2 ^ ·) (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm).symm j with hidef
  have hival : (i : Nat) = (j : Nat) := rfl
  set d : Nat := (i : Nat) % 2 ^ eBaseDefaultVMul wEmax wMmax bits with hddef
  set x : Nat := (i : Nat) / 2 ^ eBaseDefaultVMul wEmax wMmax bits with hxdef
  have hd : d < 2 ^ eBaseDefaultVMul wEmax wMmax bits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hexp_def : expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX)
      = eBaseDefaultVMul wEmax wMmax bits + (prefixW wY nY + prefixW wX nX) := rfl
  have hx : x < 2 ^ (prefixW wY nY + prefixW wX nX) := by
    rw [hxdef]
    refine Nat.div_lt_of_lt_mul ?_
    calc (i : Nat) < 2 ^ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) := i.isLt
      _ = 2 ^ eBaseDefaultVMul wEmax wMmax bits * 2 ^ (prefixW wY nY + prefixW wX nX) := by
          rw [hexp_def, pow_add]
  have hσ : (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) i : Nat)
      = d * 2 ^ (prefixW wY nY + prefixW wX nX) + x := by
    show digitSwapFun (eBaseDefaultVMul wEmax wMmax bits) (prefixW wY nY + prefixW wX nX) (i : Nat) = _
    rw [digitSwapFun, ← hddef, ← hxdef]
  show permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
        (kron_vec A (expBasis (prefixW wY nY + prefixW wX nX) v)) i 0
      = kron_vec (expBasis (prefixW wX nX + prefixW wY nY) v) A j 0
  show kron_vec A (expBasis (prefixW wY nY + prefixW wX nX) v)
        (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) i) 0 = _
  rw [kron_vec_apply_atVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) A
        (expBasis (prefixW wY nY + prefixW wX nX) v) ⟨d, hd⟩ ⟨x, hx⟩ _ hσ,
      kron_vec_apply, expBasis_apply, expBasis_apply]
  have hhi : (kron_vec_high j : Fin (2 ^ (prefixW wX nX + prefixW wY nY))).val = x := by
    show (j : Nat) / 2 ^ eBaseDefaultVMul wEmax wMmax bits = x
    rw [hxdef, hival]
  have hlo : (kron_vec_low j : Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits)) = ⟨d, hd⟩ := by
    apply Fin.ext
    show (j : Nat) % 2 ^ eBaseDefaultVMul wEmax wMmax bits = d
    rw [hddef, hival]
  have hbr : bitReverseVal (prefixW wY nY + prefixW wX nX) v
      = bitReverseVal (prefixW wX nX + prefixW wY nY) v := by rw [Nat.add_comm]
  rw [hhi, hlo, hbr, mul_comm]

/-- **★★ D (swap + reindex on the full ideal target).** -/
theorem swap_reindex_encKronAtMul (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ) (hN : 0 < N) :
    colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
        (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
          (twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c))
      = ∑ x ∈ Finset.range (2 ^ prefixW wX nX), ∑ y ∈ Finset.range (2 ^ prefixW wY nY),
          c x y • kron_vec (expBasis (prefixW wX nX + prefixW wY nY) (x * 2 ^ prefixW wY nY + y))
                    (encAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
                      (ehCosetLabel g y_inv N hN x y)) := by
  rw [twoBaseFoldIdealTargetStateAtMul_eq_encKron wEmax wMmax bits wY wX nX nY N cm g y_inv c hN]
  funext j z
  obtain rfl : z = 0 := Subsingleton.elim z 0
  simp only [colReindex, permState, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  congr 1
  have hst := congrFun (congrFun (swap_reindex_kron_termAtMul wEmax wMmax bits wY wX nX nY
    (encAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm (ehCosetLabel g y_inv N hN x y))
    (x * 2 ^ prefixW wY nY + y)) j) 0
  simp only [colReindex, permState] at hst
  exact hst

/-- **★★★ D (C) — the IDEAL encoded-state weld** (AtMul). -/
theorem adapter_ideal_encoded_weldAtMul (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ) (hN : 0 < N)
    (hab : 0 < prefixW wX nX + prefixW wY nY) :
    uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
        * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
            (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
              (twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c))
      = twoRegLabelEncodedOracleState (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits)
          (ehCosetLabel g y_inv N hN) c
          (encAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm) := by
  rw [swap_reindex_encKronAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c hN]
  unfold twoRegLabelEncodedOracleState
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [Matrix.mul_smul, flatControlBitReverse_kron_term (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultVMul wEmax wMmax bits) x y hab (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
        (encAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm (ehCosetLabel g y_inv N hN x y))]

/-- **★★★ D (D) — the IDEAL (adapter + two-register QFT) control marginal IS the group-fibre sum** (AtMul). -/
theorem adapter_ideal_qft_marginal_group_fibreAtMul (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ)
    (hN : 0 < N) (ha : 0 < prefixW wX nX) (hb : 0 < prefixW wY nY)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitAll : ∀ r : Fin N, r.val + (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : ∀ r, r < N → r + (2 ^ cm - 1) * N < 2 ^ eBaseDefaultVMul wEmax wMmax bits)
    (j k : ℕ) (hj : j < 2 ^ prefixW wX nX) (hk : k < 2 ^ prefixW wY nY) :
    prob_partial_meas
        (basis_vector (2 ^ (prefixW wX nX + prefixW wY nY))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ prefixW wX nX))
            (⟨k, hk⟩ : Fin (2 ^ prefixW wY nY))).val)
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
          * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                (eBaseDefaultVMul wEmax wMmax bits))
              * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
                  (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                    (twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c))))
      = ∑ I : Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits), Complex.normSq
          (fiberCtrl (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits) c
            (fun x y => ehModexpGroupTarget g y_inv N x y) I
            (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ prefixW wX nX))
              (⟨k, hk⟩ : Fin (2 ^ prefixW wY nY))) 0) := by
  rw [adapter_ideal_encoded_weldAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c hN
        (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)),
      prob_partial_meas_twoRegLabelEncodedQFTMeasState (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultVMul wEmax wMmax bits) ha hb (ehCosetLabel g y_inv N hN) c
        (encAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm)
        (fun i i' => encAtMul_orth_finN wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
          hN hfit0 hfitAll i i') j k hj hk,
      ehCoset_finN_fibreSum_eq_group_fibreSum (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultVMul wEmax wMmax bits) g y_inv N cm c hN hfitT _]

/-- **★★★ D (E, measured) — the NORMALIZED measured good-outcome bound WITH the bit-reversal adapter** (AtMul). -/
theorem adapter_post_qft_measured_good_transfer_normalizedAtMul (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY)
    (hcnorm : (∑ x ∈ Finset.range (2 ^ prefixW wX nX), ∑ y ∈ Finset.range (2 ^ prefixW wY nY),
        Complex.normSq (c x y)) ≤ 1)
    (Good : Finset (Fin (2 ^ (prefixW wX nX + prefixW wY nY)))) :
    (∑ x ∈ Good, prob_partial_meas
        (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
          * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                (eBaseDefaultVMul wEmax wMmax bits))
              * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
                  (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                    (twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c)))))
      - 2 * (↑(nY + nX)) * Real.sqrt (4 * ((∑ x ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ y ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c x y))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ Good, prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
          (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
            * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                  (eBaseDefaultVMul wEmax wMmax bits))
                * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
                    (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                      (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                          (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv
                            y_inv y_inv_inv))
                        * foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
                            (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
                            (cFlatV wY nY c) 0)))) := by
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
  have hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
      Complex.normSq (cFlatV wY nY c e)) ≤ 1 := by
    rw [cFlatV_normSq_sum wY wX nX nY c]; exact hcnorm
  have hnorm_input : pmNorm (foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
      (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) 0) ≤ 1 :=
    pmNorm_foldIdealStateAtMul_le wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
      (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) 0
      hN hN1 hbudget hmass
  have hnorm_ideal : pmNorm (twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c)
      ≤ 1 := by
    rw [← foldIdealStateAtMul_mixedSchedule_eq_twoBaseTarget wEmax wMmax bits wY wX nX nY N cm g y_inv c
          hN hnX]
    exact pmNorm_foldIdealStateAtMul_le wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
      (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) (nY + nX)
      hN hN1 hbudget hmass
  have hni : pmNorm (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultVMul wEmax wMmax bits))
        * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
            * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
                (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                  (twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c)))) ≤ 1 := by
    rw [pmNorm_matrix_unitary_invariant _ hUq, pmNorm_matrix_unitary_invariant _ hUa,
        pmNorm_colReindex_invariant, pmNorm_permState_invariant]
    exact hnorm_ideal
  have hnp : pmNorm (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultVMul wEmax wMmax bits))
        * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
            * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
                (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                  (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                      (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv
                        y_inv y_inv_inv))
                    * foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
                        (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
                        (cFlatV wY nY c) 0)))) ≤ 1 := by
    rw [pmNorm_matrix_unitary_invariant _ hUq, pmNorm_matrix_unitary_invariant _ hUa,
        pmNorm_colReindex_invariant, pmNorm_permState_invariant, pmNorm_matrix_unitary_invariant _ hUgate]
    exact hnorm_input
  have hgood := good_set_diff_le_two_pmDist
    (pow_dvd_pow 2 (Nat.le_add_right (prefixW wX nX + prefixW wY nY)
      (eBaseDefaultVMul wEmax wMmax bits))) _ _ hnp hni Good
  have hpm := adapter_post_qft_pmDist_leAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv cm c
    hwMmax hwEM hb1 hN hnw hN1 hnX hgg hyi hwC hbudget hle hLX hLY
  linarith [hgood, hpm]

/-- **★★★ D (E) — physical good probability ≥ EH group-fibre good probability − Round-69 error** (AtMul). -/
theorem adapter_post_qft_group_fibre_good_transferAtMul (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitAll : ∀ r : Fin N, r.val + (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : ∀ r, r < N → r + (2 ^ cm - 1) * N < 2 ^ eBaseDefaultVMul wEmax wMmax bits)
    (hcnorm : (∑ x ∈ Finset.range (2 ^ prefixW wX nX), ∑ y ∈ Finset.range (2 ^ prefixW wY nY),
        Complex.normSq (c x y)) ≤ 1)
    (Good : Finset (Fin (2 ^ (prefixW wX nX + prefixW wY nY)))) :
    (∑ x ∈ Good, ∑ I : Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits), Complex.normSq
        (fiberCtrl (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits) c
          (fun a b => ehModexpGroupTarget g y_inv N a b) I
          (kron_vec_combine (⟨x.val / 2 ^ prefixW wY nY, by
              refine Nat.div_lt_of_lt_mul ?_
              calc x.val < 2 ^ (prefixW wX nX + prefixW wY nY) := x.isLt
                _ = 2 ^ prefixW wY nY * 2 ^ prefixW wX nX := by rw [pow_add, Nat.mul_comm]⟩
                : Fin (2 ^ prefixW wX nX))
            (⟨x.val % 2 ^ prefixW wY nY, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ prefixW wY nY))) 0))
      - 2 * (↑(nY + nX)) * Real.sqrt (4 * ((∑ x ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ y ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c x y))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ Good, prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
          (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
            * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                  (eBaseDefaultVMul wEmax wMmax bits))
                * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
                    (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                      (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                          (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv
                            y_inv y_inv_inv))
                        * foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
                            (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
                            (cFlatV wY nY c) 0)))) := by
  have hmeas := adapter_post_qft_measured_good_transfer_normalizedAtMul wEmax wMmax bits N wY wX nX nY
    g ginv y_inv y_inv_inv cm c hwMmax hwEM hb1 hN hnw hN1 hnX hgg hyi hwC hbudget hle hLX hLY hcnorm Good
  have hkey : ∀ x ∈ Good,
      prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
          (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
            * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                  (eBaseDefaultVMul wEmax wMmax bits))
                * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
                    (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                      (twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c))))
        = ∑ I : Fin (2 ^ eBaseDefaultVMul wEmax wMmax bits), Complex.normSq
            (fiberCtrl (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits) c
              (fun a b => ehModexpGroupTarget g y_inv N a b) I
              (kron_vec_combine (⟨x.val / 2 ^ prefixW wY nY, by
                  refine Nat.div_lt_of_lt_mul ?_
                  calc x.val < 2 ^ (prefixW wX nX + prefixW wY nY) := x.isLt
                    _ = 2 ^ prefixW wY nY * 2 ^ prefixW wX nX := by rw [pow_add, Nat.mul_comm]⟩
                    : Fin (2 ^ prefixW wX nX))
                (⟨x.val % 2 ^ prefixW wY nY, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ prefixW wY nY))) 0) := by
    intro x _
    have hj : x.val / 2 ^ prefixW wY nY < 2 ^ prefixW wX nX := by
      refine Nat.div_lt_of_lt_mul ?_
      calc x.val < 2 ^ (prefixW wX nX + prefixW wY nY) := x.isLt
        _ = 2 ^ prefixW wY nY * 2 ^ prefixW wX nX := by rw [pow_add, Nat.mul_comm]
    have hk : x.val % 2 ^ prefixW wY nY < 2 ^ prefixW wY nY := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hxeq : x.val
        = (kron_vec_combine (⟨x.val / 2 ^ prefixW wY nY, hj⟩ : Fin (2 ^ prefixW wX nX))
            (⟨x.val % 2 ^ prefixW wY nY, hk⟩ : Fin (2 ^ prefixW wY nY))).val :=
      (Nat.div_add_mod' x.val (2 ^ prefixW wY nY)).symm
    conv_lhs => rw [hxeq]
    exact adapter_ideal_qft_marginal_group_fibreAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c hN
      hLX hLY hfit0 hfitAll hfitT (x.val / 2 ^ prefixW wY nY) (x.val % 2 ^ prefixW wY nY) hj hk
  rw [Finset.sum_congr rfl hkey] at hmeas
  exact hmeas

/-! ### E (Round 70 F) — the physical ≥ 1/8 − error success capstone. -/

/-- **★★★ E (exact-width) — the physical `≥ 1/8 − error` capstone on the LITERAL hbits-free partial-window folded
    oracle** (AtMul, carrying the width equalities `hA`/`hB`/`ht`).  Error uses `mulNumWin bits wMmax`.  NO `hbits`. -/
theorem adapter_post_qft_physical_good_prob_ge_eighth_minus_error_exactWidthAtMul
    (S : EHWeldSetting) (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY cm ginv y_inv_inv : Nat)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hnw : 0 < mulNumWin bits wMmax) (hnX : 0 < nX)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin bits wMmax * S.N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY)
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax bits)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax bits = S.bits) (hnw' : EHNoWrap S) :
    (1 / 8 : ℝ) - 2 * (↑(nY + nX)) * Real.sqrt (4 * (1 * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S (prefixW wX nX) (prefixW wY nY),
          prob_partial_meas
            (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
            (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
              * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                    (eBaseDefaultVMul wEmax wMmax bits))
                  * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
                      (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                        (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                            (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits S.N wY wX nX nY S.g ginv
                              S.y_inv y_inv_inv))
                          * foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) S.N cm
                              (concatWidths wY wX nY) (mixedScheduleV S.g S.y_inv (concatWidths wY wX nY) nY)
                              (cFlatV wY nY (ehInput S.ℓ S.m)) 0)))) := by
  have hN1 : 1 < S.N := S.h_N
  have hN0 : 0 < S.N := by omega
  have hcnorm : (∑ x ∈ Finset.range (2 ^ prefixW wX nX), ∑ y ∈ Finset.range (2 ^ prefixW wY nY),
      Complex.normSq (ehInput S.ℓ S.m x y)) = 1 := by
    rw [hA, hB]; exact ehInput_normSq_sum_eq_one S.ℓ S.m
  have hAt := adapter_post_qft_group_fibre_good_transferAtMul wEmax wMmax bits S.N wY wX nX nY S.g ginv
    S.y_inv y_inv_inv cm (ehInput S.ℓ S.m) hwMmax hwEM hb1 hN0 hnw hN1 hnX hgg hyi hwC hbudget hle
    hLX hLY hfit0 hfitAll hfitT (le_of_eq hcnorm) (goodPairControls S (prefixW wX nX) (prefixW wY nY))
  rw [adapter_goodPair_group_fibre_sum_eqAt S (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultVMul wEmax wMmax bits) hA hB ht, hcnorm] at hAt
  linarith [hAt, eh_group_fibre_good_sum_ge_eighth_of_noWrap S hnw']

/-- **★★★ E — the FULLY PARTIAL-WINDOW hbits-free physical `≥ 1/8 − error` capstone.**  Choosing the exponent
    schedules `wX := widthsOf (ℓ+m) wEmax`, `wY := widthsOf ℓ wEmax` makes the register widths hold EXACTLY
    (`prefixW_widthsOf`) with NO `wEmax ∣ (ℓ+m)` divisibility.  Physical good-outcome probability on the LITERAL
    hbits-free partial-window folded oracle `≥ 1/8 − 2·(nY+nX)·√(4·(2·mulNumWin bits wMmax/2^cm))` under
    `EHNoWrap S`.  NO `numWin * wM = bits`; error uses `mulNumWin`. -/
theorem adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul
    (S : EHWeldSetting) (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY cm ginv y_inv_inv : Nat)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hnw : 0 < mulNumWin bits wMmax)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin bits wMmax * S.N ≤ 2 ^ bits)
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax bits)
    (ht : eBaseDefaultVMul wEmax wMmax bits = S.bits) (hnw' : EHNoWrap S)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax) :
    (1 / 8 : ℝ) - 2 * (↑(nY + nX)) * Real.sqrt (4 * (1 * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S (prefixW wX nX) (prefixW wY nY),
          prob_partial_meas
            (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
            (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
              * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                    (eBaseDefaultVMul wEmax wMmax bits))
                  * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
                      (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                        (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                            (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits S.N wY wX nX nY S.g ginv
                              S.y_inv y_inv_inv))
                          * foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) S.N cm
                              (concatWidths wY wX nY) (mixedScheduleV S.g S.y_inv (concatWidths wY wX nY) nY)
                              (cFlatV wY nY (ehInput S.ℓ S.m)) 0)))) := by
  have hA : prefixW wX nX = S.ℓ + S.m := by
    rw [hwX, hnXeq]; exact prefixW_widthsOf (S.ℓ + S.m) wEmax hwEmax
  have hB : prefixW wY nY = S.ℓ := by rw [hwY, hnYeq]; exact prefixW_widthsOf S.ℓ wEmax hwEmax
  have hLX : 0 < prefixW wX nX := by rw [hA]; have := S.h_ℓ; omega
  have hLY : 0 < prefixW wY nY := by rw [hB]; exact S.h_ℓ
  have hnX : 0 < nX := by
    have hLpos : 0 < S.ℓ + S.m := by have := S.h_ℓ; omega
    rw [hnXeq]
    unfold numWindows
    by_cases h : (S.ℓ + S.m) % wEmax = 0
    · rw [if_pos h, Nat.add_zero]
      exact (Nat.one_le_div_iff hwEmax).mpr (Nat.le_of_dvd hLpos (Nat.dvd_of_mod_eq_zero h))
    · rw [if_neg h]
      exact Nat.add_pos_right _ Nat.one_pos
  have hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax := by
    intro k hk
    unfold concatWidths
    by_cases hkn : k < nY
    · rw [if_pos hkn, hwY]
      exact (widthsOf_pos_le S.ℓ wEmax hwEmax k (hnYeq ▸ hkn)).2
    · rw [if_neg hkn, hwX]
      have hkx : k - nY < numWindows (S.ℓ + S.m) wEmax := by rw [← hnXeq]; omega
      exact (widthsOf_pos_le (S.ℓ + S.m) wEmax hwEmax (k - nY) hkx).2
  have hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) := by
    show prefixW wY nY + prefixW wX nX
      ≤ eBaseDefaultVMul wEmax wMmax bits + (prefixW wY nY + prefixW wX nX)
    exact Nat.le_add_left _ _
  exact adapter_post_qft_physical_good_prob_ge_eighth_minus_error_exactWidthAtMul S wEmax wMmax bits
    wY wX nX nY cm ginv y_inv_inv hwMmax hwEM hb1 hnw hnX hgg hyi hwC hbudget hle hLX hLY hfit0 hfitAll
    hfitT hA hB ht hnw'

/-! ### Verification. -/

-- C (Round 69).
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulSuccess.adapterDim_eqVMul
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulSuccess.ehTwoBaseWindowedInPlaceReducedFoldAtMul_post_qft_pmDist_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulSuccess.adapter_post_qft_pmDist_leAtMul

-- D (Round 70 A/B/Norm/Weld).
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulSuccess.cosetBandStateTwoAtMul_inner_delta
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulSuccess.encAtMul_orth_finN
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulSuccess.twoBaseFoldIdealTargetStateAtMul_eq_encKron
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulSuccess.cosetBandStateTwoAtMul_orth
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulSuccess.pmNorm_foldIdealStateAtMul_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulSuccess.swap_reindex_encKronAtMul
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulSuccess.adapter_ideal_encoded_weldAtMul
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulSuccess.adapter_ideal_qft_marginal_group_fibreAtMul
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulSuccess.adapter_post_qft_measured_good_transfer_normalizedAtMul
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulSuccess.adapter_post_qft_group_fibre_good_transferAtMul

-- E (Round 70 F).
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulSuccess.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_exactWidthAtMul
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulSuccess.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul

end FormalRV.Audit.GidneyEkera2021.EHMulSuccess
