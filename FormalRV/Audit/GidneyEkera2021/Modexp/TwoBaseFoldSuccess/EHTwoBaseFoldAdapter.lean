/-
  FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter — Round 45: the REAL control-front bit-reversal adapter
  that welds the ideal two-coset folded state (after cosetBandSwap) to `twoRegLabelEncodedOracleState`, and the
  ideal (adapter + two-register QFT) control marginal to the existing group-fibre ledger.

  The exponent block after `cosetBandSwap` is the LSB-encoded `expBasis ((nE1+nE2)·wE) branch =
  |bitReverseVal (…) branch⟩` — this is NOT the numeric control `controlBasis (nE1·wE)(nE2·wE) x y = |x⟩⊗|y⟩`.
  They differ by a genuine BIT-REVERSAL (NOT a cast / simp).  The honest correction is the SYNTACTIC circuit
  `flatControlBitReverse = map_qubits id (bit_reversal_swaps ((nE1+nE2)·wE))` applied BEFORE the two-register
  QFT (`FormalRV.QFT.BitReverseAdapter.bit_reversal_adapter_kron_left`).

  Deliverable A: `flatControlBitReverse_kron_term` — the per-term adapter action `expBasis (a+b) (x·2^b+y) →
  controlBasis a b x y`.

  Kernel-clean; no `sorry`/`native_decide`/new axioms.  Resource counting remains forbidden.  Still coherent-QFT
  semantic correctness, NOT the paper's resource-scheduled semi-classical/recycled QFT.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFoldEnc
import FormalRV.QFT.BitReverseAdapter

namespace FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter

open FormalRV.Framework (uc_eval kron_vec basis_vector kron_vec_combine kron_vec_of_basis_combine
  kron_vec_apply kron_vec_high kron_vec_low f_to_vec_lsb_testBit_eq_basis_bitReverse bitReverseVal)
open FormalRV.SQIRPort (bit_reversal_swaps bit_reversal_swaps_well_typed map_qubits)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.QFT.BitReverseAdapter (bit_reversal_adapter_kron_left)
open FormalRV.QFT.TwoRegisterQFT (controlBasis liftedTwoRegQFT fiberCtrl fiberCtrlLabel
  prob_partial_meas_twoRegLabelEncodedQFTMeasState)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)
open FormalRV.Shor.WindowedCircuit (expTopIdx eBaseDefault)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced
  (expBasis cosetBandSwap permState_cosetBandSwap_kron_apply)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm (expBasis_apply)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT (postqft_dim_eq)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold
  (twoBaseFoldIdealTargetState ehTwoBaseWindowedInPlaceReducedFold mixedSchedule mixedInvSchedule cFlat
   cFlat_normSq_sum foldIdealState_mixedSchedule_eq_twoBaseTarget)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold
  (foldIdealState ehWindowInPlaceReducedFold ehWindowInPlaceReducedFold_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldNorm (pmNorm_foldIdealState_le)
open FormalRV.BQAlgo (wellTyped_toUCom_of_Gate_WellTyped)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldEnc (enc enc_orth_finN twoBaseFoldIdealTargetState_eq_encKron)
open FormalRV.Audit.GidneyEkera2021.EHCosetEncodedMarginal (ehCosetLabel ehCoset_finN_fibreSum_eq_group_fibreSum)
open FormalRV.Shor.Approx (pmDist pmDist_matrix_unitary_invariant pmNorm)
open FormalRV.Framework (uc_eval_unitary_of_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist
  (ehTwoBaseWindowedInPlaceReducedFold_post_qft_pmDist_le good_set_diff_le_two_pmDist
   liftedTwoRegQFT_wellTyped pmNorm_matrix_unitary_invariant pmNorm_permState_invariant
   pmNorm_colReindex_invariant)

/-- **The control-front bit-reversal adapter.**  `bit_reversal_swaps (a+b)` on the leading `a+b` (flattened
    exponent/control) qubits, identity on the trailing `t` (data) qubits.  A REAL `uc_eval` circuit layer
    inserted before `liftedTwoRegQFT a b t` — NOT a reindex/cast. -/
noncomputable def flatControlBitReverse (a b t : Nat) : FormalRV.Framework.BaseUCom ((a + b) + t) :=
  map_qubits (fun q => q) (bit_reversal_swaps (a + b))

theorem flatControlBitReverse_wellTyped (a b t : Nat) (hab : 0 < a + b) :
    FormalRV.Framework.UCom.WellTyped ((a + b) + t) (flatControlBitReverse a b t) :=
  FormalRV.QFT.TwoRegisterQFT.wellTyped_map_qubits_id_embed (Nat.le_add_right (a + b) t)
    (bit_reversal_swaps (a + b)) (bit_reversal_swaps_well_typed (a + b) hab)

/-- **★★ Deliverable A — the per-term adapter action.**  The front bit-reversal circuit maps the LSB-encoded
    flattened control block `expBasis (a+b) (x·2^b+y) = |bitReverseVal (a+b) (x·2^b+y)⟩` (tensored with the
    data register) to the numeric two-register control `controlBasis a b x y = |x⟩⊗|y⟩`.  A genuine circuit
    action (`bit_reversal_adapter_kron_left`), then the basis-combine split (`kron_vec_of_basis_combine`). -/
theorem flatControlBitReverse_kron_term (a b t x y : Nat) (hab : 0 < a + b) (hx : x < 2 ^ a) (hy : y < 2 ^ b)
    (data : Matrix (Fin (2 ^ t)) (Fin 1) ℂ) :
    uc_eval (flatControlBitReverse a b t) * kron_vec (expBasis (a + b) (x * 2 ^ b + y)) data
      = kron_vec (controlBasis a b x y) data := by
  have hv : x * 2 ^ b + y < 2 ^ (a + b) := by
    rw [pow_add]
    calc x * 2 ^ b + y < x * 2 ^ b + 2 ^ b := by omega
      _ = (x + 1) * 2 ^ b := by ring
      _ ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_right _ hx
  have hexp : expBasis (a + b) (x * 2 ^ b + y)
      = basis_vector (2 ^ (a + b)) (bitReverseVal (a + b) (x * 2 ^ b + y)) := by
    unfold expBasis
    rw [f_to_vec_lsb_testBit_eq_basis_bitReverse]
  rw [hexp, flatControlBitReverse, bit_reversal_adapter_kron_left (a + b) t (x * 2 ^ b + y) hab hv data]
  congr 1
  unfold controlBasis
  exact (kron_vec_of_basis_combine a b ⟨x, hx⟩ ⟨y, hy⟩).symm

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.flatControlBitReverse_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.flatControlBitReverse_kron_term

/-- The register-order dimension bridge `(nE1·wE + nE2·wE) + eBaseDefault = expTopIdx` (control HIGH). -/
theorem adapterDim_eq (wE wM bits numWin nE1 nE2 : Nat) :
    (nE1 * wE + nE2 * wE) + eBaseDefault wE wM bits numWin
      = expTopIdx wE wM bits numWin (nE1 + nE2) :=
  postqft_dim_eq wE wM bits numWin (nE1 + nE2) (nE1 * wE) (nE2 * wE) (by rw [← Nat.add_mul])

/-- **★★ Deliverable B (per term) — the swap + register-reorder cast on ONE kron term.**  The cosetBandSwap
    moves the exponent block from LOW (in `kron_vec A (expBasis … v)`, data `A` HIGH) to HIGH; the `colReindex`
    re-views the flat bit string as `(nE1·wE + nE2·wE) + eBaseDefault` (control HIGH, data LOW).  Pointwise via
    `permState_cosetBandSwap_kron_apply` + the `kron_vec` div/mod bit split.  `expBasis` is count-invariant
    (`(nE1+nE2)·wE = nE1·wE + nE2·wE`), so it survives the reassociation. -/
theorem swap_reindex_kron_term (wE wM bits numWin nE1 nE2 : Nat)
    (A : Matrix (Fin (2 ^ eBaseDefault wE wM bits numWin)) (Fin 1) ℂ) (v : Nat) :
    colReindex (adapterDim_eq wE wM bits numWin nE1 nE2).symm
        (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
          (kron_vec A (expBasis ((nE1 + nE2) * wE) v)))
      = kron_vec (expBasis (nE1 * wE + nE2 * wE) v) A := by
  have hct : nE1 * wE + nE2 * wE = (nE1 + nE2) * wE := by rw [← Nat.add_mul]
  have hexp_def : expTopIdx wE wM bits numWin (nE1 + nE2)
      = eBaseDefault wE wM bits numWin + (nE1 + nE2) * wE := rfl
  funext j col
  obtain rfl : col = 0 := Subsingleton.elim col 0
  unfold colReindex
  set i : Fin (2 ^ expTopIdx wE wM bits numWin (nE1 + nE2)) :=
    Fin.cast (congrArg (2 ^ ·) (adapterDim_eq wE wM bits numWin nE1 nE2).symm).symm j with hidef
  have hival : (i : Nat) = (j : Nat) := rfl
  set d : Nat := (i : Nat) % 2 ^ eBaseDefault wE wM bits numWin with hddef
  set x : Nat := (i : Nat) / 2 ^ eBaseDefault wE wM bits numWin with hxdef
  have hd : d < 2 ^ eBaseDefault wE wM bits numWin := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hx : x < 2 ^ ((nE1 + nE2) * wE) := by
    rw [hxdef]
    refine Nat.div_lt_of_lt_mul ?_
    calc (i : Nat) < 2 ^ expTopIdx wE wM bits numWin (nE1 + nE2) := i.isLt
      _ = 2 ^ eBaseDefault wE wM bits numWin * 2 ^ ((nE1 + nE2) * wE) := by rw [hexp_def, pow_add]
  have hi : (i : Nat) = x * 2 ^ eBaseDefault wE wM bits numWin + d := by
    rw [hxdef, hddef]; exact (Nat.div_add_mod' (i : Nat) _).symm
  rw [permState_cosetBandSwap_kron_apply wE wM bits numWin (nE1 + nE2) A
        (expBasis ((nE1 + nE2) * wE) v) x d hx hd i hi,
      kron_vec_apply, expBasis_apply, expBasis_apply]
  -- goal: A ⟨d, hd⟩ 0 * (if x = bitReverseVal ((nE1+nE2)*wE) v then 1 else 0)
  --   = (if (kron_vec_high j).val = bitReverseVal (nE1*wE+nE2*wE) v then 1 else 0) * A (kron_vec_low j) 0
  have hhi : (kron_vec_high j : Fin (2 ^ (nE1 * wE + nE2 * wE))).val = x := by
    show (j : Nat) / 2 ^ eBaseDefault wE wM bits numWin = x
    rw [hxdef, hival]
  have hlo : (kron_vec_low j : Fin (2 ^ eBaseDefault wE wM bits numWin)) = ⟨d, hd⟩ := by
    apply Fin.ext
    show (j : Nat) % 2 ^ eBaseDefault wE wM bits numWin = d
    rw [hddef, hival]
  have hbr : bitReverseVal (nE1 * wE + nE2 * wE) v = bitReverseVal ((nE1 + nE2) * wE) v := by rw [hct]
  rw [hhi, hlo, hbr, mul_comm]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.swap_reindex_kron_term

/-- **★★ Deliverable B (swap + reindex on the full ideal target).**  Pushing `colReindex ∘ permState
    cosetBandSwap` through the encoded double sum (`twoBaseFoldIdealTargetState_eq_encKron`) and applying the
    per-term swap gives the CONTROL-HIGH form `∑ₓ∑ᵧ c x y • kron_vec (expBasis (a+b) branch) (enc (label))`. -/
theorem swap_reindex_encKron (wE wM bits numWin nE1 nE2 N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ) (hN : 0 < N) :
    colReindex (adapterDim_eq wE wM bits numWin nE1 nE2).symm
        (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
          (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c))
      = ∑ x ∈ Finset.range ((2 ^ wE) ^ nE1), ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2),
          c x y • kron_vec (expBasis (nE1 * wE + nE2 * wE) (x * (2 ^ wE) ^ nE2 + y))
                    (enc wE wM bits numWin nE1 nE2 N cm (ehCosetLabel g y_inv N hN x y)) := by
  rw [twoBaseFoldIdealTargetState_eq_encKron wE wM bits numWin nE1 nE2 N cm g y_inv c hN]
  funext j z
  obtain rfl : z = 0 := Subsingleton.elim z 0
  simp only [colReindex, permState, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  congr 1
  have hst := congrFun (congrFun (swap_reindex_kron_term wE wM bits numWin nE1 nE2
      (enc wE wM bits numWin nE1 nE2 N cm (ehCosetLabel g y_inv N hN x y)) (x * (2 ^ wE) ^ nE2 + y)) j) 0
  simp only [colReindex, permState] at hst
  exact hst

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.swap_reindex_encKron

open FormalRV.QFT.TwoRegisterQFT (twoRegLabelEncodedOracleState)

/-- **★★★ Deliverable B — the IDEAL encoded-state weld.**  Applying the front bit-reversal adapter to the
    swapped+reindexed ideal two-coset folded target yields EXACTLY the finite-label encoded oracle state
    `twoRegLabelEncodedOracleState` with control registers `(nE1·wE, nE2·wE)`, label `ehCosetLabel`, and the
    orthonormal data encoding `enc`.  `swap_reindex_encKron` (swap to control-high) + `flatControlBitReverse_
    kron_term` (bit-reversal `expBasis → controlBasis`) per term, over the encoded double sum. -/
theorem adapter_ideal_encoded_weld (wE wM bits numWin nE1 nE2 N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ)
    (hN : 0 < N) (hab : 0 < nE1 * wE + nE2 * wE) :
    uc_eval (flatControlBitReverse (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
        * colReindex (adapterDim_eq wE wM bits numWin nE1 nE2).symm
            (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
              (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c))
      = twoRegLabelEncodedOracleState (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)
          (ehCosetLabel g y_inv N hN) c (enc wE wM bits numWin nE1 nE2 N cm) := by
  have hpa : (2 ^ wE) ^ nE1 = 2 ^ (nE1 * wE) := by rw [← pow_mul, Nat.mul_comm]
  have hpb : (2 ^ wE) ^ nE2 = 2 ^ (nE2 * wE) := by rw [← pow_mul, Nat.mul_comm]
  rw [swap_reindex_encKron wE wM bits numWin nE1 nE2 N cm g y_inv c hN]
  unfold twoRegLabelEncodedOracleState
  rw [hpa, hpb, Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [Matrix.mul_smul, flatControlBitReverse_kron_term (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)
        x y hab (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
        (enc wE wM bits numWin nE1 nE2 N cm (ehCosetLabel g y_inv N hN x y))]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.adapter_ideal_encoded_weld

/-- **★★★ Deliverable C — the IDEAL (adapter + two-register QFT) control marginal IS the group-fibre sum.**
    Feed the welded encoded state (`adapter_ideal_encoded_weld`) into the finite-label ideal-QFT control
    marginal (`prob_partial_meas_twoRegLabelEncodedQFTMeasState`, orthonormality discharged by `enc_orth_finN`),
    then reindex the `Fin N` label fibres onto the existing full-register group-fibre ledger
    (`ehCoset_finN_fibreSum_eq_group_fibreSum`).  The measured control statistics of the ideal two-coset folded
    oracle — after the honest bit-reversal adapter and coherent QFT — equal the EH group-fibre sum. -/
theorem adapter_ideal_qft_marginal_group_fibre
    (wE wM bits numWin nE1 nE2 N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ)
    (hbits : numWin * wM = bits) (hN : 0 < N) (ha : 0 < nE1 * wE) (hb : 0 < nE2 * wE)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitAll : ∀ r : Fin N, r.val + (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : ∀ r, r < N → r + (2 ^ cm - 1) * N < 2 ^ eBaseDefault wE wM bits numWin)
    (j k : ℕ) (hj : j < 2 ^ (nE1 * wE)) (hk : k < 2 ^ (nE2 * wE)) :
    prob_partial_meas
        (basis_vector (2 ^ (nE1 * wE + nE2 * wE))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (nE1 * wE))) (⟨k, hk⟩ : Fin (2 ^ (nE2 * wE)))).val)
        (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
          * (uc_eval (flatControlBitReverse (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
              * colReindex (adapterDim_eq wE wM bits numWin nE1 nE2).symm
                  (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                    (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c))))
      = ∑ I : Fin (2 ^ eBaseDefault wE wM bits numWin), Complex.normSq
          (fiberCtrl (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin) c
            (fun x y => ehModexpGroupTarget g y_inv N x y) I
            (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (nE1 * wE))) (⟨k, hk⟩ : Fin (2 ^ (nE2 * wE)))) 0) := by
  rw [adapter_ideal_encoded_weld wE wM bits numWin nE1 nE2 N cm g y_inv c hN
        (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)),
      prob_partial_meas_twoRegLabelEncodedQFTMeasState (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)
        ha hb (ehCosetLabel g y_inv N hN) c (enc wE wM bits numWin nE1 nE2 N cm)
        (fun i i' => enc_orth_finN wE wM bits numWin nE1 nE2 N cm hbits hN hfit0 hfitAll i i') j k hj hk,
      ehCoset_finN_fibreSum_eq_group_fibreSum (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)
        g y_inv N cm c hN hfitT _]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.adapter_ideal_qft_marginal_group_fibre

/-- **★★ Deliverable D — the pmDist deviation SURVIVES the front bit-reversal adapter.**  Inserting the unitary
    `flatControlBitReverse` between the physical/ideal reindexed states and `liftedTwoRegQFT` leaves the pmDist
    bound unchanged (`pmDist_matrix_unitary_invariant` on the adapter AND the QFT), so the Round-44 post-QFT
    pmDist bound carries over verbatim to the adapter-inclusive states. -/
theorem adapter_post_qft_pmDist_le
    (wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwE : 0 < wE) (hwM : 0 < wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N) (hnE1 : 0 < nE1) (hnE2 : 0 < nE2)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : (nE1 + nE2) * wE ≤ expTopIdx wE wM bits numWin (nE1 + nE2)) :
    pmDist
        (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
          * (uc_eval (flatControlBitReverse (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
              * colReindex (adapterDim_eq wE wM bits numWin nE1 nE2).symm
                  (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                    (uc_eval (FormalRV.BQAlgo.Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
                        (ehTwoBaseWindowedInPlaceReducedFold wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv))
                      * foldIdealState wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2)
                          (cFlat wE nE2 c) 0))))
        (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
          * (uc_eval (flatControlBitReverse (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
              * colReindex (adapterDim_eq wE wM bits numWin nE1 nE2).symm
                  (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                    (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c))))
      ≤ (↑(nE1 + nE2)) * Real.sqrt (4 * ((∑ x ∈ Finset.range ((2 ^ wE) ^ nE1),
          ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2), Complex.normSq (c x y)) * (2 * (numWin : ℝ) / 2 ^ cm))) := by
  have hUq : (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))).conjTranspose
      * uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (liftedTwoRegQFT_wellTyped (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)
        (Nat.mul_pos hnE1 hwE) (Nat.mul_pos hnE2 hwE))
  have hUa : (uc_eval (flatControlBitReverse (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))).conjTranspose
      * uc_eval (flatControlBitReverse (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (flatControlBitReverse_wellTyped (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)
        (Nat.lt_of_lt_of_le (Nat.mul_pos hnE1 hwE) (Nat.le_add_right _ _)))
  rw [pmDist_matrix_unitary_invariant _ hUq, pmDist_matrix_unitary_invariant _ hUa,
      ← pmDist_matrix_unitary_invariant
        (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))) hUq]
  exact ehTwoBaseWindowedInPlaceReducedFold_post_qft_pmDist_le wE wM bits N numWin nE1 nE2 g ginv
    y_inv y_inv_inv cm c hwE hwM hb1 hbits hN hnw hN1 hnE1 hnE2 hgg hyi hbudget hle

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.adapter_post_qft_pmDist_le

/-- **★★★ Deliverable D — the NORMALIZED measured good-outcome bound WITH the bit-reversal adapter.**  The
    physical (folded oracle + `flatControlBitReverse` adapter + coherent two-register QFT) measured
    good-outcome probability is `≥` the ideal one minus the Round-44 error, under the single normalization
    `∑ₓ∑ᵧ ‖c x y‖² ≤ 1`.  `good_set_diff_le_two_pmDist` + the adapter-inclusive `pmDist` bound
    (`adapter_post_qft_pmDist_le`) + `pmNorm` propagation through adapter/QFT/reindex/gate (all unitary /
    reindexings).  Composing per outcome with `adapter_ideal_qft_marginal_group_fibre` (Deliverable C) turns
    the ideal side into the EH group-fibre good probability. -/
theorem adapter_post_qft_measured_good_transfer_normalized
    (wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwE : 0 < wE) (hwM : 0 < wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N) (hnE1 : 0 < nE1) (hnE2 : 0 < nE2)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : (nE1 + nE2) * wE ≤ expTopIdx wE wM bits numWin (nE1 + nE2))
    (hcnorm : (∑ x ∈ Finset.range ((2 ^ wE) ^ nE1), ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2),
        Complex.normSq (c x y)) ≤ 1)
    (Good : Finset (Fin (2 ^ (nE1 * wE + nE2 * wE)))) :
    (∑ x ∈ Good, prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (nE1 * wE + nE2 * wE)) x.val)
        (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
          * (uc_eval (flatControlBitReverse (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
              * colReindex (adapterDim_eq wE wM bits numWin nE1 nE2).symm
                  (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                    (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c)))))
      - 2 * (↑(nE1 + nE2)) * Real.sqrt (4 * ((∑ x ∈ Finset.range ((2 ^ wE) ^ nE1),
          ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2), Complex.normSq (c x y)) * (2 * (numWin : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ Good, prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (nE1 * wE + nE2 * wE)) x.val)
          (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
            * (uc_eval (flatControlBitReverse (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
                * colReindex (adapterDim_eq wE wM bits numWin nE1 nE2).symm
                    (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                      (uc_eval (FormalRV.BQAlgo.Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
                          (ehTwoBaseWindowedInPlaceReducedFold wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv))
                        * foldIdealState wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2)
                            (cFlat wE nE2 c) 0)))) := by
  have hwEM : 0 < wE + wM := by omega
  have hUq : (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))).conjTranspose
      * uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (liftedTwoRegQFT_wellTyped (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)
        (Nat.mul_pos hnE1 hwE) (Nat.mul_pos hnE2 hwE))
  have hUa : (uc_eval (flatControlBitReverse (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))).conjTranspose
      * uc_eval (flatControlBitReverse (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (flatControlBitReverse_wellTyped (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)
        (Nat.lt_of_lt_of_le (Nat.mul_pos hnE1 hwE) (Nat.le_add_right _ _)))
  have hUgate : (uc_eval (FormalRV.BQAlgo.Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
        (ehTwoBaseWindowedInPlaceReducedFold wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv))).conjTranspose
      * uc_eval (FormalRV.BQAlgo.Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
        (ehTwoBaseWindowedInPlaceReducedFold wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (wellTyped_toUCom_of_Gate_WellTyped _ _
        (ehWindowInPlaceReducedFold_wellTyped wE wM bits N numWin (nE1 + nE2) (nE1 + nE2)
          (expTopIdx wE wM bits numWin (nE1 + nE2)) (mixedSchedule g y_inv wE nE2)
          (mixedInvSchedule ginv y_inv_inv wE nE2) hwEM hb1 hbits (le_refl _) (le_refl _)))
  have hmass : (∑ e ∈ Finset.range ((2 ^ wE) ^ (nE1 + nE2)), Complex.normSq (cFlat wE nE2 c e)) ≤ 1 := by
    rw [cFlat_normSq_sum wE nE1 nE2 c]; exact hcnorm
  have hnorm_input : pmNorm (foldIdealState wE wM bits numWin (nE1 + nE2) N cm
      (mixedSchedule g y_inv wE nE2) (cFlat wE nE2 c) 0) ≤ 1 :=
    pmNorm_foldIdealState_le wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2)
      (cFlat wE nE2 c) 0 hbits hN hN1 hbudget hmass
  have hnorm_ideal : pmNorm (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c) ≤ 1 := by
    rw [← foldIdealState_mixedSchedule_eq_twoBaseTarget wE wM bits numWin nE1 nE2 N cm g y_inv c hN hnE1]
    exact pmNorm_foldIdealState_le wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2)
      (cFlat wE nE2 c) (nE1 + nE2) hbits hN hN1 hbudget hmass
  have hni : pmNorm (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
        * (uc_eval (flatControlBitReverse (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
            * colReindex (adapterDim_eq wE wM bits numWin nE1 nE2).symm
                (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                  (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c)))) ≤ 1 := by
    rw [pmNorm_matrix_unitary_invariant _ hUq, pmNorm_matrix_unitary_invariant _ hUa,
        pmNorm_colReindex_invariant, pmNorm_permState_invariant]
    exact hnorm_ideal
  have hnp : pmNorm (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
        * (uc_eval (flatControlBitReverse (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
            * colReindex (adapterDim_eq wE wM bits numWin nE1 nE2).symm
                (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                  (uc_eval (FormalRV.BQAlgo.Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
                      (ehTwoBaseWindowedInPlaceReducedFold wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv))
                    * foldIdealState wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2)
                        (cFlat wE nE2 c) 0)))) ≤ 1 := by
    rw [pmNorm_matrix_unitary_invariant _ hUq, pmNorm_matrix_unitary_invariant _ hUa,
        pmNorm_colReindex_invariant, pmNorm_permState_invariant, pmNorm_matrix_unitary_invariant _ hUgate]
    exact hnorm_input
  have hgood := good_set_diff_le_two_pmDist
    (pow_dvd_pow 2 (Nat.le_add_right (nE1 * wE + nE2 * wE) (eBaseDefault wE wM bits numWin))) _ _ hnp hni Good
  have hpm := adapter_post_qft_pmDist_le wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv cm c
    hwE hwM hb1 hbits hN hnw hN1 hnE1 hnE2 hgg hyi hbudget hle
  linarith [hgood, hpm]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.adapter_post_qft_measured_good_transfer_normalized

/-- **★★★ Deliverable D (capstone) — physical good probability ≥ GROUP-FIBRE good probability − error.**
    Combining `adapter_post_qft_measured_good_transfer_normalized` (physical ≥ ideal − error, Deliverable D)
    with `adapter_ideal_qft_marginal_group_fibre` (ideal per-outcome marginal = group-fibre sum, Deliverable C):
    the physical measured good-outcome probability of the LITERAL folded oracle + bit-reversal adapter +
    coherent two-register QFT is `≥` the EH group-fibre good probability minus the Round-44 error, under the
    single coefficient normalization `∑ₓ∑ᵧ ‖c x y‖² ≤ 1`.  This is the coherent-QFT semantic success interface
    to the existing `groupFibreSum` ledger (NOT the resource-scheduled semi-classical QFT, NOT resource weld). -/
theorem adapter_post_qft_group_fibre_good_transfer
    (wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwE : 0 < wE) (hwM : 0 < wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N) (hnE1 : 0 < nE1) (hnE2 : 0 < nE2)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : (nE1 + nE2) * wE ≤ expTopIdx wE wM bits numWin (nE1 + nE2))
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitAll : ∀ r : Fin N, r.val + (2 ^ cm - 1) * N < 2 ^ bits)
    (hfitT : ∀ r, r < N → r + (2 ^ cm - 1) * N < 2 ^ eBaseDefault wE wM bits numWin)
    (hcnorm : (∑ x ∈ Finset.range ((2 ^ wE) ^ nE1), ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2),
        Complex.normSq (c x y)) ≤ 1)
    (Good : Finset (Fin (2 ^ (nE1 * wE + nE2 * wE)))) :
    (∑ x ∈ Good, ∑ I : Fin (2 ^ eBaseDefault wE wM bits numWin), Complex.normSq
        (fiberCtrl (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin) c
          (fun a b => ehModexpGroupTarget g y_inv N a b) I
          (kron_vec_combine (⟨x.val / 2 ^ (nE2 * wE), by
              refine Nat.div_lt_of_lt_mul ?_
              calc x.val < 2 ^ (nE1 * wE + nE2 * wE) := x.isLt
                _ = 2 ^ (nE2 * wE) * 2 ^ (nE1 * wE) := by rw [pow_add, Nat.mul_comm]⟩ : Fin (2 ^ (nE1 * wE)))
            (⟨x.val % 2 ^ (nE2 * wE), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (nE2 * wE)))) 0))
      - 2 * (↑(nE1 + nE2)) * Real.sqrt (4 * ((∑ x ∈ Finset.range ((2 ^ wE) ^ nE1),
          ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2), Complex.normSq (c x y)) * (2 * (numWin : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ Good, prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (nE1 * wE + nE2 * wE)) x.val)
          (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
            * (uc_eval (flatControlBitReverse (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
                * colReindex (adapterDim_eq wE wM bits numWin nE1 nE2).symm
                    (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                      (uc_eval (FormalRV.BQAlgo.Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
                          (ehTwoBaseWindowedInPlaceReducedFold wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv))
                        * foldIdealState wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2)
                            (cFlat wE nE2 c) 0)))) := by
  have hmeas := adapter_post_qft_measured_good_transfer_normalized wE wM bits N numWin nE1 nE2 g ginv
    y_inv y_inv_inv cm c hwE hwM hb1 hbits hN hnw hN1 hnE1 hnE2 hgg hyi hbudget hle hcnorm Good
  have hkey : ∀ x ∈ Good,
      prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (nE1 * wE + nE2 * wE)) x.val)
          (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
            * (uc_eval (flatControlBitReverse (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
                * colReindex (adapterDim_eq wE wM bits numWin nE1 nE2).symm
                    (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                      (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c))))
        = ∑ I : Fin (2 ^ eBaseDefault wE wM bits numWin), Complex.normSq
            (fiberCtrl (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin) c
              (fun a b => ehModexpGroupTarget g y_inv N a b) I
              (kron_vec_combine (⟨x.val / 2 ^ (nE2 * wE), by
                  refine Nat.div_lt_of_lt_mul ?_
                  calc x.val < 2 ^ (nE1 * wE + nE2 * wE) := x.isLt
                    _ = 2 ^ (nE2 * wE) * 2 ^ (nE1 * wE) := by rw [pow_add, Nat.mul_comm]⟩ : Fin (2 ^ (nE1 * wE)))
                (⟨x.val % 2 ^ (nE2 * wE), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (nE2 * wE)))) 0) := by
    intro x _
    have hj : x.val / 2 ^ (nE2 * wE) < 2 ^ (nE1 * wE) := by
      refine Nat.div_lt_of_lt_mul ?_
      calc x.val < 2 ^ (nE1 * wE + nE2 * wE) := x.isLt
        _ = 2 ^ (nE2 * wE) * 2 ^ (nE1 * wE) := by rw [pow_add, Nat.mul_comm]
    have hk : x.val % 2 ^ (nE2 * wE) < 2 ^ (nE2 * wE) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hxeq : x.val
        = (kron_vec_combine (⟨x.val / 2 ^ (nE2 * wE), hj⟩ : Fin (2 ^ (nE1 * wE)))
            (⟨x.val % 2 ^ (nE2 * wE), hk⟩ : Fin (2 ^ (nE2 * wE)))).val :=
      (Nat.div_add_mod' x.val (2 ^ (nE2 * wE))).symm
    conv_lhs => rw [hxeq]
    exact adapter_ideal_qft_marginal_group_fibre wE wM bits numWin nE1 nE2 N cm g y_inv c hbits hN
      (Nat.mul_pos hnE1 hwE) (Nat.mul_pos hnE2 hwE) hfit0 hfitAll hfitT
      (x.val / 2 ^ (nE2 * wE)) (x.val % 2 ^ (nE2 * wE)) hj hk
  rw [Finset.sum_congr rfl hkey] at hmeas
  exact hmeas

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.adapter_post_qft_group_fibre_good_transfer

end FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter
