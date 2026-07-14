/-
  FormalRV.Shor.CFS.CoherentMaskedQPEFixed — the CORRECTED masked period-finding circuit.

  `CoherentMaskedQPESuccess` proved that in `maskedPeriodFindingCircuitOf` the value the inverse-QFT reads is
  `bitReverseVal m e` (little-endian arithmetic register vs MSB-first IQFT), blocking the arithmetic-
  progression peak-law route.  THIS file inserts the FIX: an explicit exponent bit-reversal
  `SQIRPort.bit_reversal_swaps m` on `[gidney25Dim, gidney25Dim+m)` BETWEEN the oracle and the inverse-QFT.

    `maskedPeriodFindingCircuitOfBR := (toUCom selectTruncModexpOf) ; expBitReverse ; IQFT`

  §1 — the reusable bit-reversal-on-a-window action (`uc_eval_bitReverse_expWindow`, the analogue of
       `MidRegisterIQFT.uc_eval_IQFT_expWindow_sum`, reusing `QFT.BitReverseAdapter.bit_reversal_adapter_
       kron_mid`).
  §2 — the corrected circuit + hygiene: `_wellTyped`, `_cnotCount`, `_oneQCount` (BaseUCom accounting; the
       bit-reversal adds `3·⌊m/2⌋` CNOTs + `1` 1q-gate on top of `maskedPeriodFindingCircuitOf`).
  §3 — the SEMANTIC CORRECTION: after the oracle + bit-reversal the exponent register value entering the
       inverse-QFT is EXACTLY `e` (not `bitReverseVal m e`) — `postBR_state` + `overwriteWindow_window_value`.
  §4 — the CORRECTED post-inverse-QFT state on the actual circuit
       (`maskedPeriodFindingCircuitOfBR_postIQFT_state_sum`): coefficient `amp e · (1/√W) · IQFT_matrix m y
       ⟨e, he⟩`, the clean `qpe_amp` convention (raw register value `e`, NOT its bit-reversal).

  No sorry / admit / axiom / native_decide.
-/
import FormalRV.Shor.CFS.CoherentMaskedQPE
import FormalRV.Shor.CFS.CoherentMaskedQPESuccess
import FormalRV.QFT.BitReverseAdapter
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.QFT.IQFTDefinitions
import FormalRV.QFT.IQFTRecursiveArbitrary
import FormalRV.QFT.IQFTCount
import FormalRV.QPE.QPECount
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open FormalRV.Framework (bitReverseVal bitReverseVal_lt bitReverseVal_involutive funbool_to_nat
  funbool_to_nat_lt f_to_vec_kron_split)
open FormalRV.SQIRPort (map_qubits IQFT IQFT_matrix bit_reversal_swaps bit_reversal_swaps_well_typed
  bit_reversal_swaps_bridge wellTyped_map_qubits_shift iqft_wellTyped)
open FormalRV.QFT.BitReverseAdapter (bit_reversal_adapter_kron_mid)
open FormalRV.QFT.TwoRegisterQFT (wellTyped_map_qubits_id_embed)
open FormalRV.Resource (cnotCountU oneQCountU cnotCountU_seq oneQCountU_seq cnotCountU_map_qubits
  oneQCountU_map_qubits cnotCountU_IQFT oneQCountU_IQFT cnotCountU_bit_reversal_swaps
  oneQCountU_bit_reversal_swaps)
open scoped BigOperators

/-! ## §1. Inverse of the endianness: `bit_reversal_swaps` on the exponent WINDOW. -/

/-- **★ Bit-reversal on the exponent window.**  `bit_reversal_swaps m` shifted to start at qubit `a` maps a
    basis state to the one whose window `[a,a+m)` holds the BIT-REVERSAL of its numeric value: it overwrites
    the window value `V = funbool_to_nat m (window of f)` with `bitReverseVal m V`.  Reuses
    `QFT.BitReverseAdapter.bit_reversal_adapter_kron_mid` (middle-factor action) exactly as
    `uc_eval_IQFT_expWindow_sum` reuses the shift/control kron lemmas. -/
theorem uc_eval_bitReverse_expWindow (a m : Nat) (hm : 0 < m) (f : Nat → Bool) :
    uc_eval (map_qubits (fun q => a + q) (bit_reversal_swaps m)
        : FormalRV.Framework.BaseUCom (a + (m + m))) * f_to_vec (a + (m + m)) f
      = f_to_vec (a + (m + m))
          (overwriteWindow a m f (bitReverseVal m (funbool_to_nat m (fun j => f (a + j))))) := by
  rw [f_to_vec_kron_split a (m + m) f, f_to_vec_kron_split m m (fun j => f (a + j))]
  rw [show (map_qubits (fun q => a + q) (bit_reversal_swaps m)
          : FormalRV.Framework.BaseUCom (a + (m + m)))
        = map_qubits (fun q => a + q)
            (map_qubits (fun q => q) (bit_reversal_swaps m)
              : FormalRV.Framework.BaseUCom (m + m))
      from (map_qubits_comp (fun q => a + q) (fun q => q) (bit_reversal_swaps m)).symm]
  have hmid : f_to_vec m (fun j => f (a + j))
      = basis_vector (2 ^ m)
          (bitReverseVal m (bitReverseVal m (funbool_to_nat m (fun j => f (a + j))))) := by
    unfold f_to_vec; rw [bitReverseVal_involutive m _ (funbool_to_nat_lt m _)]
  rw [hmid, bit_reversal_adapter_kron_mid a m m
        (bitReverseVal m (funbool_to_nat m (fun j => f (a + j)))) hm (bitReverseVal_lt m _)
        (f_to_vec a f) (f_to_vec m (fun i => f (a + (m + i))))]
  exact kron_expWindow_reassemble a m f _ (bitReverseVal_lt m _)

/-! ## §2. The corrected circuit + hygiene (well-typed, resource). -/

/-- The exponent bit-reversal as a `BaseUCom` on the full register: `bit_reversal_swaps m` shifted onto the
    exponent register `[gidney25Dim, gidney25Dim+m)`. -/
noncomputable def expBitReverse (accBits w bits numWin numP m : Nat) :
    FormalRV.Framework.BaseUCom (selectModexpDim accBits w bits numWin numP m) :=
  map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (bit_reversal_swaps m)

/-- **★ The CORRECTED masked period-finding circuit**: oracle ; exponent bit-reversal ; inverse-QFT.  The
    oracle stage is EXACTLY `Gate.toUCom (selectTruncModexpOf …)` (same object whose `Gate.tcount` is
    counted); the bit-reversal fixes the little-endian↔MSB-first mismatch so the inverse-QFT transforms `e`. -/
noncomputable def maskedPeriodFindingCircuitOfBR (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) :
    FormalRV.Framework.BaseUCom (selectModexpDim accBits w bits numWin numP m) :=
  UCom.seq (UCom.seq (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
        (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
      (expBitReverse accBits w bits numWin numP m))
    (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (IQFT m))

/-- `expBitReverse` is well-typed on the whole register (shift-embed `bit_reversal_swaps m` into the wider
    dim, scratch above). -/
theorem expBitReverse_wellTyped (accBits w bits numWin numP m : Nat) (hm : 0 < m) :
    UCom.WellTyped (selectModexpDim accBits w bits numWin numP m)
      (expBitReverse accBits w bits numWin numP m) := by
  unfold expBitReverse
  have h1 : UCom.WellTyped (gidney25Dim accBits w bits numWin numP + m)
      (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (bit_reversal_swaps m)) :=
    wellTyped_map_qubits_shift (bit_reversal_swaps m) (bit_reversal_swaps_well_typed m hm)
  rw [show (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (bit_reversal_swaps m)
          : FormalRV.Framework.BaseUCom (selectModexpDim accBits w bits numWin numP m))
        = map_qubits (fun q => q)
            (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (bit_reversal_swaps m))
      from (map_qubits_comp (fun q => q)
        (fun q => gidney25Dim accBits w bits numWin numP + q) (bit_reversal_swaps m)).symm]
  exact wellTyped_map_qubits_id_embed (by simp only [selectModexpDim]; omega) _ h1

/-- **★ The corrected circuit is well-typed as a whole `BaseUCom`.** -/
theorem maskedPeriodFindingCircuitOfBR_wellTyped (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hm : 0 < m) :
    UCom.WellTyped (selectModexpDim accBits w bits numWin numP m)
      (maskedPeriodFindingCircuitOfBR P ainvssOf numP w bits numWin g N m accBits t) := by
  unfold maskedPeriodFindingCircuitOfBR
  refine UCom.WellTyped.seq (UCom.WellTyped.seq ?_ ?_) ?_
  · exact wellTyped_toUCom_of_Gate_WellTyped _ _
      (selectTruncModexpOf_wellTyped P ainvssOf numP w bits numWin g N m accBits t
        hnumP hw hbits haccBits h2t)
  · exact expBitReverse_wellTyped accBits w bits numWin numP m hm
  · have h1 : UCom.WellTyped (gidney25Dim accBits w bits numWin numP + m)
        (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (IQFT m)) :=
      wellTyped_map_qubits_shift (IQFT m) (iqft_wellTyped m hm)
    rw [show (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (IQFT m)
            : FormalRV.Framework.BaseUCom (selectModexpDim accBits w bits numWin numP m))
          = map_qubits (fun q => q)
              (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (IQFT m))
        from (map_qubits_comp (fun q => q)
          (fun q => gidney25Dim accBits w bits numWin numP + q) (IQFT m)).symm]
    exact wellTyped_map_qubits_id_embed (by simp only [selectModexpDim]; omega) _ h1

/-- **Same-object CNOT count of the corrected circuit** = oracle (`BaseUCom`, symbolic) + bit-reversal
    `3·⌊m/2⌋` + IQFT `3·⌊m/2⌋ + m·(m−1)`.  HONEST: the oracle summand is the `BaseUCom` CNOT metric, distinct
    from its reversible `Gate.tcount`.  The bit-reversal summand IS the closed form `3·⌊m/2⌋` — bridged from
    the `SQIRPort.bit_reversal_swaps` variant (which the `BitReverseAdapter` acts through) to the
    `Framework.BaseUCom.bit_reversal_swaps` variant via `bit_reversal_swaps_bridge`, then `cnotCountU_bit_
    reversal_swaps`. -/
theorem maskedPeriodFindingCircuitOfBR_cnotCount (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) :
    cnotCountU (maskedPeriodFindingCircuitOfBR P ainvssOf numP w bits numWin g N m accBits t)
      = cnotCountU (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
          (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
        + 3 * (m / 2) + (3 * (m / 2) + m * (m - 1)) := by
  simp only [maskedPeriodFindingCircuitOfBR, expBitReverse, cnotCountU_seq, cnotCountU_map_qubits,
    cnotCountU_IQFT]
  rw [bit_reversal_swaps_bridge m, cnotCountU_bit_reversal_swaps]

/-- Same-object 1-qubit-gate count of the corrected circuit (companion of the CNOT count): oracle + bit-
    reversal `1` + IQFT `3·(m·(m−1)/2) + m + 2`.  Bit-reversal count bridged as in `_cnotCount`. -/
theorem maskedPeriodFindingCircuitOfBR_oneQCount (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) :
    oneQCountU (maskedPeriodFindingCircuitOfBR P ainvssOf numP w bits numWin g N m accBits t)
      = oneQCountU (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
          (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
        + 1 + (3 * (m * (m - 1) / 2) + m + 2) := by
  simp only [maskedPeriodFindingCircuitOfBR, expBitReverse, oneQCountU_seq, oneQCountU_map_qubits,
    oneQCountU_IQFT]
  rw [bit_reversal_swaps_bridge m, oneQCountU_bit_reversal_swaps]

/-! ## §3. The SEMANTIC CORRECTION — the register entering the inverse-QFT is exactly `e`. -/

/-- The numeric value of an `overwriteWindow …  e` window is exactly `e` (`funbool_to_nat` inverts
    `nat_to_funbool`). -/
theorem overwriteWindow_window_value (a m : Nat) (f : Nat → Bool) (e : Nat) (he : e < 2 ^ m) :
    funbool_to_nat m (fun j => overwriteWindow a m f e (a + j)) = e := by
  have hcong : funbool_to_nat m (fun j => overwriteWindow a m f e (a + j))
      = funbool_to_nat m (FormalRV.Framework.nat_to_funbool m e) := by
    apply FormalRV.Framework.funbool_to_nat_congr
    intro j hj
    simp only [overwriteWindow]
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  rw [hcong, FormalRV.Framework.funbool_to_nat_nat_to_funbool m e he]

/-- **★★ THE FIX WORKS — the exponent register entering the inverse-QFT is exactly `e`.**  Applying the
    exponent bit-reversal `expBitReverse` to the post-oracle output (whose window holds `bitReverseVal m e`,
    by `postOracle_window_eq_bitReverse`) yields the basis state whose exponent window holds the numeric
    value `e` itself (`overwriteWindow … e`, value `e` by `overwriteWindow_window_value`).  This is the
    correction the AP peak-law route needs: the register the inverse-QFT transforms now runs over the true
    period orbit `{e₀+j·r}`, not its bit-reversal. -/
theorem postBR_state (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hm : 0 < m) (e s : Nat) (he : e < 2 ^ m) :
    uc_eval (expBitReverse accBits w bits numWin numP m)
        * f_to_vec (selectModexpDim accBits w bits numWin numP m)
            (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
              (selectTruncSeedInput accBits w bits numWin numP m e s))
      = f_to_vec (selectModexpDim accBits w bits numWin numP m)
          (overwriteWindow (gidney25Dim accBits w bits numWin numP) m
            (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
              (selectTruncSeedInput accBits w bits numWin numP m e s)) e) := by
  have hdim : selectModexpDim accBits w bits numWin numP m
      = gidney25Dim accBits w bits numWin numP + (m + m) := by unfold selectModexpDim; omega
  have hV : bitReverseVal m (funbool_to_nat m (fun j =>
        Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
          (selectTruncSeedInput accBits w bits numWin numP m e s)
          (gidney25Dim accBits w bits numWin numP + j))) = e := by
    rw [postOracle_window_eq_bitReverse P ainvssOf numP w bits numWin g N m accBits t
          hnumP hw hbits haccBits h2t e s he, bitReverseVal_involutive m e he]
  unfold expBitReverse
  rw [hdim, uc_eval_bitReverse_expWindow (gidney25Dim accBits w bits numWin numP) m hm
        (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
          (selectTruncSeedInput accBits w bits numWin numP m e s)), hV]

/-- Overwriting the same window twice keeps only the SECOND value (data/scratch untouched). -/
theorem overwriteWindow_overwriteWindow (a m : Nat) (f : Nat → Bool) (e' y : Nat) :
    overwriteWindow a m (overwriteWindow a m f e') y = overwriteWindow a m f y := by
  funext p
  unfold overwriteWindow
  by_cases h1 : p < a
  · simp [h1]
  · by_cases h2 : p < a + m <;> simp [h1, h2]

/-! ## §4. THEOREM (corrected) — the explicit post-inverse-QFT state with the CLEAN `⟨e⟩` coefficient. -/

/-- **★★★ CORRECTED POST-INVERSE-QFT STATE ★★★.**  Running the CORRECTED circuit
    `maskedPeriodFindingCircuitOfBR` (oracle ; exponent bit-reversal ; inverse-QFT) on the exponent+mask
    input yields the explicit finite superposition whose amplitude on the basis state with exponent window
    overwritten to `y` is `amp e · (1/√W) · IQFT_matrix m y ⟨e % 2^m, _⟩` — and since the sum ranges over
    `e < 2^m`, that index is exactly `⟨e, he⟩` (`pfcBRBranchCoeff_qpe_form`; `e % 2^m = e`), i.e. the register
    value is now `e` itself, NOT `bitReverseVal m e`: the clean `qpe_amp` convention, on the same syntactic
    circuit whose gates are counted.  Composes Theorem A (`selectTruncModexpOf_allE_state_sum`) + `postBR_
    state` (register ↦ `e`) + `uc_eval_IQFT_expWindow_sum` (inverse-QFT expansion).  (The `e % 2^m` form makes
    the Fin index a total function of the summation variable; on the range it IS `e`.) -/
theorem maskedPeriodFindingCircuitOfBR_postIQFT_state_sum (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hm : 0 < m) (amp : Nat → ℂ) (W : Nat) :
    uc_eval (maskedPeriodFindingCircuitOfBR P ainvssOf numP w bits numWin g N m accBits t)
        * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
            (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
              • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                  (selectTruncSeedInput accBits w bits numWin numP m e s))
      = ∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W, ∑ y : Fin (2 ^ m),
          ((amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
              * IQFT_matrix m y ⟨e % 2 ^ m, Nat.mod_lt e (Nat.two_pow_pos m)⟩)
            • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                (overwriteWindow (gidney25Dim accBits w bits numWin numP) m
                  (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                    (selectTruncSeedInput accBits w bits numWin numP m e s)) y.val) := by
  have hdim : selectModexpDim accBits w bits numWin numP m
      = gidney25Dim accBits w bits numWin numP + (m + m) := by unfold selectModexpDim; omega
  have key : ∀ e, e < 2 ^ m → ∀ s,
      uc_eval (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (IQFT m))
          * (uc_eval (expBitReverse accBits w bits numWin numP m)
            * f_to_vec (selectModexpDim accBits w bits numWin numP m)
                (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP m e s)))
        = ∑ y : Fin (2 ^ m),
            IQFT_matrix m y ⟨e % 2 ^ m, Nat.mod_lt e (Nat.two_pow_pos m)⟩
              • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                  (overwriteWindow (gidney25Dim accBits w bits numWin numP) m
                    (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                      (selectTruncSeedInput accBits w bits numWin numP m e s)) y.val) := by
    intro e he s
    rw [postBR_state P ainvssOf numP w bits numWin g N m accBits t hnumP hw hbits haccBits h2t hm e s he]
    rw [hdim]
    erw [uc_eval_IQFT_expWindow_sum (gidney25Dim accBits w bits numWin numP) m hm
          (overwriteWindow (gidney25Dim accBits w bits numWin numP) m
            (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
              (selectTruncSeedInput accBits w bits numWin numP m e s)) e)]
    apply Finset.sum_congr rfl; intro y _
    rw [overwriteWindow_overwriteWindow]
    congr 1
    apply congrArg (IQFT_matrix m y)
    apply Fin.ext
    show funbool_to_nat m (fun j => overwriteWindow (gidney25Dim accBits w bits numWin numP) m
        (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
          (selectTruncSeedInput accBits w bits numWin numP m e s)) e
          (gidney25Dim accBits w bits numWin numP + j)) = e % 2 ^ m
    rw [overwriteWindow_window_value (gidney25Dim accBits w bits numWin numP) m _ e he,
        Nat.mod_eq_of_lt he]
  show (uc_eval (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (IQFT m))
        * (uc_eval (expBitReverse accBits w bits numWin numP m)
          * uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
              (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)))) * _ = _
  rw [← Matrix.mul_assoc (uc_eval (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q)
        (IQFT m))) (uc_eval (expBitReverse accBits w bits numWin numP m)),
      Matrix.mul_assoc _ (uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
        (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))) _,
      selectTruncModexpOf_allE_state_sum P ainvssOf numP w bits numWin g N m accBits t
        hnumP hw hbits haccBits h2t amp W]
  erw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro e he
  erw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [Matrix.mul_smul, Matrix.mul_assoc]
  erw [key e (Finset.mem_range.mp he) s]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [smul_smul]

/-- **★ CORRECTED branch coefficient in `qpe_amp` form.**  For `e < 2^m` the corrected post-IQFT branch
    coefficient's inverse-QFT index is exactly the Fin `⟨e, he⟩` — the RAW register value `e`, NOT its
    bit-reversal.  (`e % 2^m = e` on the range; the register value entering the inverse-QFT is `e` by
    `postBR_state` + `overwriteWindow_window_value`.) -/
theorem pfcBRBranchCoeff_qpe_form (m e : Nat) (he : e < 2 ^ m) (amp : Nat → ℂ) (W : Nat)
    (y : Fin (2 ^ m)) :
    amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹
        * IQFT_matrix m y ⟨e % 2 ^ m, Nat.mod_lt e (Nat.two_pow_pos m)⟩
      = amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹ * IQFT_matrix m y ⟨e, he⟩ := by
  congr 2
  exact Fin.ext (Nat.mod_eq_of_lt he)

/-! ## §5. OUTPUT ENDIANNESS (formal) — the corrected output, read RAW, is the Fourier index `y`. -/

/-- **★ OUTPUT ENDIANNESS RESOLVED.**  Reading the corrected circuit's post-IQFT exponent register with the
    RAW (MSB-first) decoder `rawExpVal` yields exactly the Fourier index `y` — the value the standard peak
    law measures (`basis_vector (2^m) (s_closest …)` / `prob_partial_meas`), NO bit-reversal.  (Contrast the
    LITTLE-endian `natExpVal`, which reads `bitReverseVal m y` — `natExpVal_overwriteWindow_eq_bitReverse`.)
    So the corrected circuit measured in the raw/`s_closest` convention reports the peak index `y` directly:
    the observable now matches the peak-law interface. -/
theorem rawExpVal_overwriteWindow_eq (a m : Nat) (f : Nat → Bool) (y : Nat) (hy : y < 2 ^ m) :
    rawExpVal (a + (m + m)) a m (funbool_to_nat (a + (m + m)) (overwriteWindow a m f y)) = y := by
  rw [rawExpVal_funbool (a + (m + m)) a (overwriteWindow a m f y) m (fun j _ => by omega),
      overwriteWindow_window_value a m f y hy]

/-! ## §6. The CORRECTED raw exponent Born marginal on the actual welded circuit. -/

/-- The CORRECTED `(e,s,y)`-branch coefficient: `amp e · (1/√W) · IQFT_matrix m y ⟨e⟩` — the clean `qpe_amp`
    convention (register value `e`, `= ⟨e,he⟩` on the range by `pfcBRBranchCoeff_qpe_form`).  Depends only on
    `m`, `amp`, `W` (the oracle/layout parameters do not enter the coefficient). -/
noncomputable def qpeBRBranchCoeff (m : Nat) (amp : Nat → ℂ) (W : Nat)
    (a : Nat × Nat × Fin (2 ^ m)) : ℂ :=
  amp a.1 * (Real.sqrt (W : ℝ) : ℂ)⁻¹
    * IQFT_matrix m a.2.2 ⟨a.1 % 2 ^ m, Nat.mod_lt a.1 (Nat.two_pow_pos m)⟩

/-- The `(e,s,y)`-branch basis index (post-oracle output, exponent window overwritten to `y`).  Identical to
    the un-corrected `pfcBranchIdx` (only the coefficient differs between the two circuits). -/
noncomputable def pfcBRBranchIdx (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) (a : Nat × Nat × Fin (2 ^ m)) : Nat :=
  funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
    (overwriteWindow (gidney25Dim accBits w bits numWin numP) m
      (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
        (selectTruncSeedInput accBits w bits numWin numP m a.1 a.2.1)) a.2.2.val)

/-- **★ QPE-recognition building block — the analytic (exp) form of the welded branch coefficient.**  The
    `(e,s,y)`-branch coefficient is `amp e · (1/√W) · (1/√2^m) · exp(-2πi·(e mod 2^m)·y / 2^m)` — the SAME
    `(1/√2^m)·exp(-2πi·x·y/2^m)` kernel `IQFT_matrix` that `Framework.qpe_amp` is built from.  First step of
    recognising an orbit sum of these coefficients as a `qpe_amp`. -/
theorem qpeBRBranchCoeff_eq_exp (m : Nat) (amp : Nat → ℂ) (W : Nat)
    (a : Nat × Nat × Fin (2 ^ m)) :
    qpeBRBranchCoeff m amp W a
      = amp a.1 * (Real.sqrt (W : ℝ) : ℂ)⁻¹ * ((1 : ℂ) / Real.sqrt (2 ^ m : ℝ))
        * Complex.exp (-(2 * Real.pi * Complex.I) * ((a.1 % 2 ^ m : ℕ) : ℂ) * (a.2.2.val : ℂ)
            / (2 ^ m : ℂ)) := by
  unfold qpeBRBranchCoeff IQFT_matrix
  ring

/-- **LOCAL ALGEBRA HELPER (not yet a semantic bridge).**  For a HAND-SUPPLIED image set
    `{(e₀+j·r, s(j), y0) | j < L}` (with `hinj` its injectivity), the coherent inner sum of UNIFORM-amplitude
    branch coefficients equals a constant times the GEOMETRIC exponential sum `∑_{j<L} exp(-2πi·(e₀+j·r)·y0
    / 2^m)`.  ⚠ This does NOT prove that a real `pfcBRBranchIdx` fibre of
    `maskedPeriodFindingCircuitOfBR_rawExp_marginal_fibre` equals that orbit image — it is a self-contained
    algebra identity, kept only as a building block.  It carries only orbit membership/injectivity, NOT any
    peak probability (`e₀`, `r`, `L`, `s(j)` supplied; no `L = 2^m/r`).  NOTE (direction): Gidney 2025's
    actual period-finding layer is TWO-register Ekerå–Håstad (`g^x·h^y mod N`), so this one-register helper
    is at best a simplified-variant lemma — see `GIDNEY25_MODEXP_AUDIT.md`. -/
theorem qpeBRUnif_orbit_sum (m W e0 r L y0 : Nat) (hy0 : y0 < 2 ^ m) (sfn : Nat → Nat)
    (hinj : ∀ j₁ ∈ Finset.range L, ∀ j₂ ∈ Finset.range L,
      ((e0 + j₁ * r, sfn j₁, (⟨y0, hy0⟩ : Fin (2 ^ m))) : Nat × Nat × Fin (2 ^ m))
        = (e0 + j₂ * r, sfn j₂, ⟨y0, hy0⟩) → j₁ = j₂) :
    ∑ a ∈ (Finset.range L).image
        (fun j => ((e0 + j * r, sfn j, (⟨y0, hy0⟩ : Fin (2 ^ m))) : Nat × Nat × Fin (2 ^ m))),
        qpeBRBranchCoeff m (fun _ => (Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹) W a
      = (Real.sqrt (2 ^ m : ℝ) : ℂ)⁻¹ * (Real.sqrt (W : ℝ) : ℂ)⁻¹ * ((1 : ℂ) / Real.sqrt (2 ^ m : ℝ))
        * ∑ j ∈ Finset.range L,
            Complex.exp (-(2 * Real.pi * Complex.I) * ((e0 + j * r) % 2 ^ m : ℕ) * (y0 : ℂ)
              / (2 ^ m : ℂ)) := by
  rw [Finset.sum_image hinj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [qpeBRBranchCoeff_eq_exp]

/-- **★ RAW measured outcome of branch `(e,s,y)` is exactly `y`.**  Reading `pfcBRBranchIdx` with the raw
    (MSB-first) decoder yields the Fourier index `y = a.2.2.val` — the peak/`s_closest` observable. -/
theorem pfcBRBranchIdx_rawExpVal (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) (a : Nat × Nat × Fin (2 ^ m)) :
    rawExpVal (selectModexpDim accBits w bits numWin numP m)
        (gidney25Dim accBits w bits numWin numP) m
        (pfcBRBranchIdx P ainvssOf numP w bits numWin g N m accBits t a) = a.2.2.val := by
  unfold pfcBRBranchIdx
  rw [rawExpVal_funbool (selectModexpDim accBits w bits numWin numP m)
        (gidney25Dim accBits w bits numWin numP) _ m (fun j _ => by simp only [selectModexpDim]; omega),
      overwriteWindow_window_value (gidney25Dim accBits w bits numWin numP) m _ a.2.2.val a.2.2.isLt]

/-- **★★★ CORRECTED RAW EXPONENT MEASUREMENT PROBABILITY ★★★.**  The Born probability of reading the RAW
    (MSB-first) exponent outcome `y0` after the CORRECTED circuit `maskedPeriodFindingCircuitOfBR` is the
    PHASE-PRESERVING fibre sum: for each basis index `i` with `rawExpVal(i)=y0`, the squared modulus of the
    coherent sum of the `(e,s,y)`-branch amplitudes `qpeBRBranchCoeff` landing on `i`.  On the SAME welded
    circuit whose gates are counted; measured in the raw/`s_closest` convention (`pfcBRBranchIdx_rawExpVal`:
    branch `(e,s,y)` reads `y`).  Consumes `maskedPeriodFindingCircuitOfBR_postIQFT_state_sum` (no re-derived
    state) + the reusable `rawExpMarginalProb_basis_sum`. -/
theorem maskedPeriodFindingCircuitOfBR_rawExp_marginal (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hm : 0 < m) (amp : Nat → ℂ) (W : Nat) (y0 : Nat) :
    rawExpMarginalProb (selectModexpDim accBits w bits numWin numP m)
        (gidney25Dim accBits w bits numWin numP) m
        (uc_eval (maskedPeriodFindingCircuitOfBR P ainvssOf numP w bits numWin g N m accBits t)
          * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
              (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                    (selectTruncSeedInput accBits w bits numWin numP m e s))) y0
      = ∑ i : Fin (2 ^ selectModexpDim accBits w bits numWin numP m),
          if rawExpVal (selectModexpDim accBits w bits numWin numP m)
              (gidney25Dim accBits w bits numWin numP) m i.val = y0 then
            Complex.normSq (∑ a ∈ ((Finset.range (2 ^ m)) ×ˢ
                ((Finset.range W) ×ˢ (Finset.univ : Finset (Fin (2 ^ m))))).filter
                (fun a => pfcBRBranchIdx P ainvssOf numP w bits numWin g N m accBits t a = i.val),
              qpeBRBranchCoeff m amp W a)
          else 0 := by
  rw [maskedPeriodFindingCircuitOfBR_postIQFT_state_sum P ainvssOf numP w bits numWin g N m accBits t
        hnumP hw hbits haccBits h2t hm amp W,
      show (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W, ∑ y : Fin (2 ^ m),
              ((amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                  * IQFT_matrix m y ⟨e % 2 ^ m, Nat.mod_lt e (Nat.two_pow_pos m)⟩)
                • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                    (overwriteWindow (gidney25Dim accBits w bits numWin numP) m
                      (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                        (selectTruncSeedInput accBits w bits numWin numP m e s)) y.val))
            = ∑ a ∈ ((Finset.range (2 ^ m)) ×ˢ
                ((Finset.range W) ×ˢ (Finset.univ : Finset (Fin (2 ^ m))))),
              qpeBRBranchCoeff m amp W a
                • basis_vector (2 ^ selectModexpDim accBits w bits numWin numP m)
                    (pfcBRBranchIdx P ainvssOf numP w bits numWin g N m accBits t a)
        from by simp only [Finset.sum_product]; rfl,
      rawExpMarginalProb_basis_sum (selectModexpDim accBits w bits numWin numP m)
        (gidney25Dim accBits w bits numWin numP) m _
        (qpeBRBranchCoeff m amp W)
        (pfcBRBranchIdx P ainvssOf numP w bits numWin g N m accBits t) y0]

/-- **★ SIMPLIFIED fibre form — the outcome `y0` fibre only receives branches with `y = y0`.**  In the raw
    marginal, the fibre condition `rawExpVal(i)=y0` forces every contributing branch to have Fourier outcome
    `a.2.2.val = y0` (by `pfcBRBranchIdx_rawExpVal`), so the coherent inner sum is over exactly the branches
    with raw Fourier outcome `y0`.  This is the immediate bridge before applying `qpe_prob_peak_bound`. -/
theorem maskedPeriodFindingCircuitOfBR_rawExp_marginal_fibre (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hm : 0 < m) (amp : Nat → ℂ) (W : Nat) (y0 : Nat) :
    rawExpMarginalProb (selectModexpDim accBits w bits numWin numP m)
        (gidney25Dim accBits w bits numWin numP) m
        (uc_eval (maskedPeriodFindingCircuitOfBR P ainvssOf numP w bits numWin g N m accBits t)
          * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
              (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                    (selectTruncSeedInput accBits w bits numWin numP m e s))) y0
      = ∑ i : Fin (2 ^ selectModexpDim accBits w bits numWin numP m),
          if rawExpVal (selectModexpDim accBits w bits numWin numP m)
              (gidney25Dim accBits w bits numWin numP) m i.val = y0 then
            Complex.normSq (∑ a ∈ ((Finset.range (2 ^ m)) ×ˢ
                ((Finset.range W) ×ˢ (Finset.univ : Finset (Fin (2 ^ m))))).filter
                (fun a => pfcBRBranchIdx P ainvssOf numP w bits numWin g N m accBits t a = i.val
                  ∧ a.2.2.val = y0),
              qpeBRBranchCoeff m amp W a)
          else 0 := by
  rw [maskedPeriodFindingCircuitOfBR_rawExp_marginal P ainvssOf numP w bits numWin g N m accBits t
        hnumP hw hbits haccBits h2t hm amp W y0]
  apply Finset.sum_congr rfl; intro i _
  by_cases hi : rawExpVal (selectModexpDim accBits w bits numWin numP m)
      (gidney25Dim accBits w bits numWin numP) m i.val = y0
  · rw [if_pos hi, if_pos hi]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro a _
    constructor
    · intro hidx
      exact ⟨hidx, by
        rw [← pfcBRBranchIdx_rawExpVal P ainvssOf numP w bits numWin g N m accBits t a, hidx, hi]⟩
    · exact fun h => h.1
  · rw [if_neg hi, if_neg hi]

#verify_clean uc_eval_bitReverse_expWindow
#verify_clean expBitReverse_wellTyped
#verify_clean maskedPeriodFindingCircuitOfBR_wellTyped
#verify_clean maskedPeriodFindingCircuitOfBR_cnotCount
#verify_clean maskedPeriodFindingCircuitOfBR_oneQCount
#verify_clean overwriteWindow_window_value
#verify_clean postBR_state
#verify_clean overwriteWindow_overwriteWindow
#verify_clean maskedPeriodFindingCircuitOfBR_postIQFT_state_sum
#verify_clean pfcBRBranchCoeff_qpe_form
#verify_clean rawExpVal_overwriteWindow_eq
#verify_clean qpeBRBranchCoeff_eq_exp
#verify_clean qpeBRUnif_orbit_sum
#verify_clean pfcBRBranchIdx_rawExpVal
#verify_clean maskedPeriodFindingCircuitOfBR_rawExp_marginal
#verify_clean maskedPeriodFindingCircuitOfBR_rawExp_marginal_fibre

end FormalRV.CFS
