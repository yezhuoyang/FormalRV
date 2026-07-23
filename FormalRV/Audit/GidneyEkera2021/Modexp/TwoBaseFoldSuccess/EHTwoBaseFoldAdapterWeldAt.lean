/-
  FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterWeldAt — Round 70 Deliverables C/D/E: the VARIABLE-WIDTH
  (`At`) analogue of the ideal encoded-state weld + the coherent-QFT control marginal + the physical good-outcome
  transfer.  The direct port of `EHTwoBaseFoldAdapter`'s `swap_reindex_kron_term`/`swap_reindex_encKron`/
  `adapter_ideal_encoded_weld`/`adapter_ideal_qft_marginal_group_fibre`/`adapter_post_qft_group_fibre_good_transfer`
  onto the Round-68/69 partial-window states, welded to the existing EH group-fibre ledger.

  Key structural change vs. fixed width: the At layer indexes exponent windows by the *bit* widths
  `LX = prefixW wX nX`, `LY = prefixW wY nY` directly (NOT `nE1·wE`/`nE2·wE`), so the `twoRegLabelEncodedOracleState`
  sum ranges `2^LX × 2^LY` match `swap_reindex_encKronAt` WITHOUT the `(2^wE)^nE = 2^(nE·wE)` casts; and the swap
  uses the At swap machinery (`digitSwapFun` + `kron_vec_apply_atV`) directly.

  Kernel-clean; no `sorry`/`native_decide`/new axioms.  Resource counting remains forbidden.  Coherent ideal QFT
  scope only.  `numWin * wM = bits` remains the multiplication-window exactness assumption.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldAdapterAt
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFoldEncAt
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFoldNormAt
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterWeldAt

open FormalRV.BQAlgo
open FormalRV.Framework (uc_eval uc_eval_unitary_of_wellTyped kron_vec kron_vec_apply kron_vec_high
  kron_vec_low bitReverseVal basis_vector kron_vec_combine)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.Shor.Approx (pmDist pmNorm)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist
  (good_set_diff_le_two_pmDist liftedTwoRegQFT_wellTyped pmNorm_matrix_unitary_invariant
   pmNorm_colReindex_invariant pmNorm_permState_invariant)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNormAt (pmNorm_foldIdealStateAt_le)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterAt (adapter_post_qft_pmDist_leAt)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (expBasis digitSwapFun)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm (expBasis_apply)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW concatWidths mixedScheduleV mixedInvScheduleV prefixW_succ prefixW_mono prefixW_concat_high)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)
open FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal
  (ehCosetLabel ehCoset_finN_fibreSum_eq_group_fibreSum)
open FormalRV.QFT.TwoRegisterQFT
  (twoRegLabelEncodedOracleState controlBasis liftedTwoRegQFT fiberCtrl fiberCtrlLabel
   prob_partial_meas_twoRegLabelEncodedQFTMeasState)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter
  (flatControlBitReverse flatControlBitReverse_kron_term flatControlBitReverse_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterAt (adapterDim_eqV)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEncAt
  (encAt encAt_orth_finN twoBaseFoldIdealTargetStateAt_eq_encKron)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt
  (twoBaseFoldIdealTargetStateAt ehTwoBaseWindowedInPlaceReducedFoldAt foldIdealStateAt cFlatV
   cFlatV_normSq_sum ehWindowInPlaceReducedFoldAt_wellTyped foldIdealStateAt_mixedSchedule_eq_twoBaseTarget)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt
  (expTopIdxV eBaseDefaultV cosetBandSwapV kron_vec_apply_atV)

/-- **★★ Deliverable C (per term) — the swap + register-reorder cast on ONE `kron_vec` term** (At layer).  The
    `cosetBandSwapV` moves the exponent block from LOW to HIGH; the `colReindex` re-views the flat bit string as
    control-HIGH `(LX+LY)+eBaseDefaultV`.  Pointwise via `digitSwapFun` (the swap of `cosetBandSwapV`) +
    `kron_vec_apply_atV`.  `expBasis` is count-invariant (`LY+LX = LX+LY`), so it survives the reassociation. -/
theorem swap_reindex_kron_termAt (wEmax wM bits numWin : Nat) (wY wX : ℕ → ℕ) (nX nY : Nat)
    (A : Matrix (Fin (2 ^ eBaseDefaultV wEmax wM bits numWin)) (Fin 1) ℂ) (v : Nat) :
    colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
        (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
          (kron_vec A (expBasis (prefixW wY nY + prefixW wX nX) v)))
      = kron_vec (expBasis (prefixW wX nX + prefixW wY nY) v) A := by
  funext j col
  obtain rfl : col = 0 := Subsingleton.elim col 0
  unfold colReindex
  set i : Fin (2 ^ expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX)) :=
    Fin.cast (congrArg (2 ^ ·) (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm).symm j with hidef
  have hival : (i : Nat) = (j : Nat) := rfl
  set d : Nat := (i : Nat) % 2 ^ eBaseDefaultV wEmax wM bits numWin with hddef
  set x : Nat := (i : Nat) / 2 ^ eBaseDefaultV wEmax wM bits numWin with hxdef
  have hd : d < 2 ^ eBaseDefaultV wEmax wM bits numWin := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hexp_def : expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX)
      = eBaseDefaultV wEmax wM bits numWin + (prefixW wY nY + prefixW wX nX) := rfl
  have hx : x < 2 ^ (prefixW wY nY + prefixW wX nX) := by
    rw [hxdef]
    refine Nat.div_lt_of_lt_mul ?_
    calc (i : Nat) < 2 ^ expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) := i.isLt
      _ = 2 ^ eBaseDefaultV wEmax wM bits numWin * 2 ^ (prefixW wY nY + prefixW wX nX) := by
          rw [hexp_def, pow_add]
  -- swap the index: cosetBandSwapV i = d * 2^Le + x
  have hσ : (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) i : Nat)
      = d * 2 ^ (prefixW wY nY + prefixW wX nX) + x := by
    show digitSwapFun (eBaseDefaultV wEmax wM bits numWin) (prefixW wY nY + prefixW wX nX) (i : Nat) = _
    rw [digitSwapFun, ← hddef, ← hxdef]
  show permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
        (kron_vec A (expBasis (prefixW wY nY + prefixW wX nX) v)) i 0
      = kron_vec (expBasis (prefixW wX nX + prefixW wY nY) v) A j 0
  show kron_vec A (expBasis (prefixW wY nY + prefixW wX nX) v)
        (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) i) 0 = _
  rw [kron_vec_apply_atV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) A
        (expBasis (prefixW wY nY + prefixW wX nX) v) ⟨d, hd⟩ ⟨x, hx⟩ _ hσ,
      kron_vec_apply, expBasis_apply, expBasis_apply]
  have hhi : (kron_vec_high j : Fin (2 ^ (prefixW wX nX + prefixW wY nY))).val = x := by
    show (j : Nat) / 2 ^ eBaseDefaultV wEmax wM bits numWin = x
    rw [hxdef, hival]
  have hlo : (kron_vec_low j : Fin (2 ^ eBaseDefaultV wEmax wM bits numWin)) = ⟨d, hd⟩ := by
    apply Fin.ext
    show (j : Nat) % 2 ^ eBaseDefaultV wEmax wM bits numWin = d
    rw [hddef, hival]
  have hbr : bitReverseVal (prefixW wY nY + prefixW wX nX) v
      = bitReverseVal (prefixW wX nX + prefixW wY nY) v := by rw [Nat.add_comm]
  rw [hhi, hlo, hbr, mul_comm]

/-- **★★ Deliverable C (swap + reindex on the full ideal target).**  Pushing `colReindex ∘ permState cosetBandSwapV`
    through the Round-68 ideal target (`twoBaseFoldIdealTargetStateAt_eq_encKron`) and applying the per-term swap
    gives the CONTROL-HIGH form `∑ₓ∑ᵧ c x y • kron_vec (expBasis (LX+LY) branch) (encAt (label))`. -/
theorem swap_reindex_encKronAt (wEmax wM bits numWin : Nat) (wY wX : ℕ → ℕ)
    (nX nY N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ) (hN : 0 < N) :
    colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
        (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
          (twoBaseFoldIdealTargetStateAt wEmax wM bits numWin wY wX nX nY N cm g y_inv c))
      = ∑ x ∈ Finset.range (2 ^ prefixW wX nX), ∑ y ∈ Finset.range (2 ^ prefixW wY nY),
          c x y • kron_vec (expBasis (prefixW wX nX + prefixW wY nY) (x * 2 ^ prefixW wY nY + y))
                    (encAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm
                      (ehCosetLabel g y_inv N hN x y)) := by
  rw [twoBaseFoldIdealTargetStateAt_eq_encKron wEmax wM bits numWin wY wX nX nY N cm g y_inv c hN]
  funext j z
  obtain rfl : z = 0 := Subsingleton.elim z 0
  simp only [colReindex, permState, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  congr 1
  have hst := congrFun (congrFun (swap_reindex_kron_termAt wEmax wM bits numWin wY wX nX nY
    (encAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm (ehCosetLabel g y_inv N hN x y))
    (x * 2 ^ prefixW wY nY + y)) j) 0
  simp only [colReindex, permState] at hst
  exact hst

/-- **★★★ Deliverable C — the IDEAL encoded-state weld** (At layer).  Applying the front bit-reversal adapter to
    the swapped+reindexed Round-68 ideal target yields EXACTLY the finite-label encoded oracle state
    `twoRegLabelEncodedOracleState` with control registers `(LX, LY)`, label `ehCosetLabel`, and the orthonormal
    data encoding `encAt`.  `swap_reindex_encKronAt` (control-high) + `flatControlBitReverse_kron_term`
    (bit-reversal `expBasis → controlBasis`) per term. -/
theorem adapter_ideal_encoded_weldAt (wEmax wM bits numWin : Nat) (wY wX : ℕ → ℕ)
    (nX nY N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ) (hN : 0 < N)
    (hab : 0 < prefixW wX nX + prefixW wY nY) :
    uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
        * colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
            (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
              (twoBaseFoldIdealTargetStateAt wEmax wM bits numWin wY wX nX nY N cm g y_inv c))
      = twoRegLabelEncodedOracleState (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin)
          (ehCosetLabel g y_inv N hN) c
          (encAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm) := by
  rw [swap_reindex_encKronAt wEmax wM bits numWin wY wX nX nY N cm g y_inv c hN]
  unfold twoRegLabelEncodedOracleState
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [Matrix.mul_smul, flatControlBitReverse_kron_term (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultV wEmax wM bits numWin) x y hab (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
        (encAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm (ehCosetLabel g y_inv N hN x y))]

/-- **★★★ Deliverable D — the IDEAL (adapter + two-register QFT) control marginal IS the group-fibre sum** (At
    layer).  Feed the welded encoded state (`adapter_ideal_encoded_weldAt`) into the finite-label ideal-QFT
    control marginal (`prob_partial_meas_twoRegLabelEncodedQFTMeasState`, orthonormality discharged by
    `encAt_orth_finN`), then reindex the `Fin N` label fibres onto the existing full-register group-fibre ledger
    (`ehCoset_finN_fibreSum_eq_group_fibreSum`).  The measured control statistics of the ideal partial-window
    two-coset folded oracle — after the honest bit-reversal adapter and coherent QFT — equal the EH group-fibre
    sum. -/
theorem adapter_ideal_qft_marginal_group_fibreAt (wEmax wM bits numWin : Nat) (wY wX : ℕ → ℕ)
    (nX nY N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ)
    (hbits : numWin * wM = bits) (hN : 0 < N) (ha : 0 < prefixW wX nX) (hb : 0 < prefixW wY nY)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitAll : ∀ r : Fin N, r.val + (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : ∀ r, r < N → r + (2 ^ cm - 1) * N < 2 ^ eBaseDefaultV wEmax wM bits numWin)
    (j k : ℕ) (hj : j < 2 ^ prefixW wX nX) (hk : k < 2 ^ prefixW wY nY) :
    prob_partial_meas
        (basis_vector (2 ^ (prefixW wX nX + prefixW wY nY))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ prefixW wX nX))
            (⟨k, hk⟩ : Fin (2 ^ prefixW wY nY))).val)
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
          * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                (eBaseDefaultV wEmax wM bits numWin))
              * colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
                  (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                    (twoBaseFoldIdealTargetStateAt wEmax wM bits numWin wY wX nX nY N cm g y_inv c))))
      = ∑ I : Fin (2 ^ eBaseDefaultV wEmax wM bits numWin), Complex.normSq
          (fiberCtrl (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin) c
            (fun x y => ehModexpGroupTarget g y_inv N x y) I
            (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ prefixW wX nX))
              (⟨k, hk⟩ : Fin (2 ^ prefixW wY nY))) 0) := by
  rw [adapter_ideal_encoded_weldAt wEmax wM bits numWin wY wX nX nY N cm g y_inv c hN
        (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)),
      prob_partial_meas_twoRegLabelEncodedQFTMeasState (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultV wEmax wM bits numWin) ha hb (ehCosetLabel g y_inv N hN) c
        (encAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm)
        (fun i i' => encAt_orth_finN wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm
          hbits hN hfit0 hfitAll i i') j k hj hk,
      ehCoset_finN_fibreSum_eq_group_fibreSum (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultV wEmax wM bits numWin) g y_inv N cm c hN hfitT _]

/-- **★★★ Deliverable E (measured) — the NORMALIZED measured good-outcome bound WITH the bit-reversal adapter**
    (At layer).  The physical (folded oracle + `flatControlBitReverse` + coherent two-register QFT) measured
    good-outcome probability is `≥` the ideal one minus the Round-69 error, under `∑ₓ∑ᵧ‖c x y‖² ≤ 1`.
    `good_set_diff_le_two_pmDist` + the adapter-inclusive pmDist bound (`adapter_post_qft_pmDist_leAt`) +
    `pmNorm` propagation (all unitary/reindexings). -/
theorem adapter_post_qft_measured_good_transfer_normalizedAt (wEmax wM bits N numWin : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwM : 0 < wM) (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY)
    (hcnorm : (∑ x ∈ Finset.range (2 ^ prefixW wX nX), ∑ y ∈ Finset.range (2 ^ prefixW wY nY),
        Complex.normSq (c x y)) ≤ 1)
    (Good : Finset (Fin (2 ^ (prefixW wX nX + prefixW wY nY)))) :
    (∑ x ∈ Good, prob_partial_meas
        (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
          * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                (eBaseDefaultV wEmax wM bits numWin))
              * colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
                  (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                    (twoBaseFoldIdealTargetStateAt wEmax wM bits numWin wY wX nX nY N cm g y_inv c)))))
      - 2 * (↑(nY + nX)) * Real.sqrt (4 * ((∑ x ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ y ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c x y)) * (2 * (numWin : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ Good, prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
          (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
            * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                  (eBaseDefaultV wEmax wM bits numWin))
                * colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
                    (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                      (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                          (ehTwoBaseWindowedInPlaceReducedFoldAt wEmax wM bits N numWin wY wX nX nY g ginv
                            y_inv y_inv_inv))
                        * foldIdealStateAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm
                            (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
                            (cFlatV wY nY c) 0)))) := by
  have hUq : (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultV wEmax wM bits numWin))).conjTranspose
      * uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (liftedTwoRegQFT_wellTyped (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin) hLX hLY)
  have hUa : (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultV wEmax wM bits numWin))).conjTranspose
      * uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (flatControlBitReverse_wellTyped (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin)
        (Nat.lt_of_lt_of_le hLX (Nat.le_add_right _ _)))
  have hUgate : (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
        (ehTwoBaseWindowedInPlaceReducedFoldAt wEmax wM bits N numWin wY wX nX nY g ginv y_inv
          y_inv_inv))).conjTranspose
      * uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
        (ehTwoBaseWindowedInPlaceReducedFoldAt wEmax wM bits N numWin wY wX nX nY g ginv y_inv y_inv_inv)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (wellTyped_toUCom_of_Gate_WellTyped _ _
        (ehWindowInPlaceReducedFoldAt_wellTyped wEmax wM bits N numWin (prefixW wY nY + prefixW wX nX)
          (nY + nX) (expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX)) (concatWidths wY wX nY)
          (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
          (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY) hwEM hb1 hbits hwC
          (fun k hk => by
            rw [← prefixW_succ (concatWidths wY wX nY) k]
            calc prefixW (concatWidths wY wX nY) (k + 1)
                ≤ prefixW (concatWidths wY wX nY) (nY + nX) := prefixW_mono (concatWidths wY wX nY) (by omega)
              _ = prefixW wY nY + prefixW wX nX := prefixW_concat_high wY wX nY nX)
          (le_of_eq rfl)))
  have hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
      Complex.normSq (cFlatV wY nY c e)) ≤ 1 := by
    rw [cFlatV_normSq_sum wY wX nX nY c]; exact hcnorm
  have hnorm_input : pmNorm (foldIdealStateAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm
      (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) 0) ≤ 1 :=
    pmNorm_foldIdealStateAt_le wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm
      (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) 0
      hbits hN hN1 hbudget hmass
  have hnorm_ideal : pmNorm (twoBaseFoldIdealTargetStateAt wEmax wM bits numWin wY wX nX nY N cm g y_inv c)
      ≤ 1 := by
    rw [← foldIdealStateAt_mixedSchedule_eq_twoBaseTarget wEmax wM bits numWin wY wX nX nY N cm g y_inv c
          hN hnX]
    exact pmNorm_foldIdealStateAt_le wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm
      (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) (nY + nX)
      hbits hN hN1 hbudget hmass
  have hni : pmNorm (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultV wEmax wM bits numWin))
        * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
            * colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
                (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                  (twoBaseFoldIdealTargetStateAt wEmax wM bits numWin wY wX nX nY N cm g y_inv c)))) ≤ 1 := by
    rw [pmNorm_matrix_unitary_invariant _ hUq, pmNorm_matrix_unitary_invariant _ hUa,
        pmNorm_colReindex_invariant, pmNorm_permState_invariant]
    exact hnorm_ideal
  have hnp : pmNorm (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultV wEmax wM bits numWin))
        * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
            * colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
                (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                  (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                      (ehTwoBaseWindowedInPlaceReducedFoldAt wEmax wM bits N numWin wY wX nX nY g ginv
                        y_inv y_inv_inv))
                    * foldIdealStateAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm
                        (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
                        (cFlatV wY nY c) 0)))) ≤ 1 := by
    rw [pmNorm_matrix_unitary_invariant _ hUq, pmNorm_matrix_unitary_invariant _ hUa,
        pmNorm_colReindex_invariant, pmNorm_permState_invariant, pmNorm_matrix_unitary_invariant _ hUgate]
    exact hnorm_input
  have hgood := good_set_diff_le_two_pmDist
    (pow_dvd_pow 2 (Nat.le_add_right (prefixW wX nX + prefixW wY nY)
      (eBaseDefaultV wEmax wM bits numWin))) _ _ hnp hni Good
  have hpm := adapter_post_qft_pmDist_leAt wEmax wM bits N numWin wY wX nX nY g ginv y_inv y_inv_inv cm c
    hwM hwEM hb1 hbits hN hnw hN1 hnX hgg hyi hwC hbudget hle hLX hLY
  linarith [hgood, hpm]

/-- **★★★ Deliverable E — physical good probability ≥ EH group-fibre good probability − Round-69 error** (At
    layer).  Composing the measured good-outcome transfer (`…measured_good_transfer_normalizedAt`) with the ideal
    marginal weld (`adapter_ideal_qft_marginal_group_fibreAt`, Deliverable D) turns the ideal side into the EH
    group-fibre good probability.  On the LITERAL folded gate under `permState`/`colReindex`/`flatControlBitReverse`/
    `liftedTwoRegQFT`.  The coherent-QFT semantic success interface to the `groupFibreSum` ledger. -/
theorem adapter_post_qft_group_fibre_good_transferAt (wEmax wM bits N numWin : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwM : 0 < wM) (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitAll : ∀ r : Fin N, r.val + (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : ∀ r, r < N → r + (2 ^ cm - 1) * N < 2 ^ eBaseDefaultV wEmax wM bits numWin)
    (hcnorm : (∑ x ∈ Finset.range (2 ^ prefixW wX nX), ∑ y ∈ Finset.range (2 ^ prefixW wY nY),
        Complex.normSq (c x y)) ≤ 1)
    (Good : Finset (Fin (2 ^ (prefixW wX nX + prefixW wY nY)))) :
    (∑ x ∈ Good, ∑ I : Fin (2 ^ eBaseDefaultV wEmax wM bits numWin), Complex.normSq
        (fiberCtrl (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin) c
          (fun a b => ehModexpGroupTarget g y_inv N a b) I
          (kron_vec_combine (⟨x.val / 2 ^ prefixW wY nY, by
              refine Nat.div_lt_of_lt_mul ?_
              calc x.val < 2 ^ (prefixW wX nX + prefixW wY nY) := x.isLt
                _ = 2 ^ prefixW wY nY * 2 ^ prefixW wX nX := by rw [pow_add, Nat.mul_comm]⟩
                : Fin (2 ^ prefixW wX nX))
            (⟨x.val % 2 ^ prefixW wY nY, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ prefixW wY nY))) 0))
      - 2 * (↑(nY + nX)) * Real.sqrt (4 * ((∑ x ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ y ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c x y)) * (2 * (numWin : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ Good, prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
          (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
            * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                  (eBaseDefaultV wEmax wM bits numWin))
                * colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
                    (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                      (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                          (ehTwoBaseWindowedInPlaceReducedFoldAt wEmax wM bits N numWin wY wX nX nY g ginv
                            y_inv y_inv_inv))
                        * foldIdealStateAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm
                            (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
                            (cFlatV wY nY c) 0)))) := by
  have hmeas := adapter_post_qft_measured_good_transfer_normalizedAt wEmax wM bits N numWin wY wX nX nY
    g ginv y_inv y_inv_inv cm c hwM hwEM hb1 hbits hN hnw hN1 hnX hgg hyi hwC hbudget hle hLX hLY hcnorm Good
  have hkey : ∀ x ∈ Good,
      prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
          (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
            * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                  (eBaseDefaultV wEmax wM bits numWin))
                * colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
                    (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                      (twoBaseFoldIdealTargetStateAt wEmax wM bits numWin wY wX nX nY N cm g y_inv c))))
        = ∑ I : Fin (2 ^ eBaseDefaultV wEmax wM bits numWin), Complex.normSq
            (fiberCtrl (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin) c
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
    exact adapter_ideal_qft_marginal_group_fibreAt wEmax wM bits numWin wY wX nX nY N cm g y_inv c hbits hN
      hLX hLY hfit0 hfitAll hfitT (x.val / 2 ^ prefixW wY nY) (x.val % 2 ^ prefixW wY nY) hj hk
  rw [Finset.sum_congr rfl hkey] at hmeas
  exact hmeas

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterWeldAt.swap_reindex_kron_termAt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterWeldAt.swap_reindex_encKronAt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterWeldAt.adapter_ideal_encoded_weldAt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterWeldAt.adapter_ideal_qft_marginal_group_fibreAt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterWeldAt.adapter_post_qft_measured_good_transfer_normalizedAt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterWeldAt.adapter_post_qft_group_fibre_good_transferAt

end FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterWeldAt
