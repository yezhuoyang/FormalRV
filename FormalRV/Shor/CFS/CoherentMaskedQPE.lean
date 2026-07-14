/-
  FormalRV.Shor.CFS.CoherentMaskedQPE — toward masked period-finding on the welded coherent SELECT.

  The target Born marginal (`CoherentAllE.selectTruncModexpOf_allE_masked_target_marginal`) throws away
  the exponent-register PHASE/coherence.  Masked period finding needs the full post-oracle PURE state
  (all amplitudes retained) and an inverse-QFT measurement of the EXPONENT register.  This file:
    * `selectTruncModexpOf_allE_state_sum` — the full post-oracle pure state on the ACTUAL gate
      `C = selectTruncModexpOf …`: `uc_eval (toUCom C)` of the exponent+mask superposition equals the
      explicit `∑_{e,s}` of output basis states (amplitudes intact — NOT a marginal).  This is a
      state-vector EXPANSION for arbitrary `amp`/`W`; it is a genuinely NORMALIZED unit vector exactly
      under `0 < W ∧ ∑_e ‖amp e‖² = 1` — proved by `selectTruncModexpOf_allE_state_normalized`
      (Parseval on the distinct `(e,s)` output basis indices via `basis_sum_normSq_weighted`).

  It also builds the SYNTACTIC masked period-finding circuit
    * `maskedPeriodFindingCircuitOf` — `UCom.seq` of the oracle `Gate.toUCom (selectTruncModexpOf …)`
      with an inverse-QFT on the EXPONENT register `[gidney25Dim, gidney25Dim+m)` (`SQIRPort.IQFT`
      shifted by `map_qubits`) — and `maskedPeriodFindingCircuitOf_state_eq` (the state after the whole
      circuit = the inverse-QFT applied to the post-oracle state, via `uc_eval (UCom.seq …)` + Theorem A).

  §3 — HYGIENE on the WHOLE composed `BaseUCom`:
    * `maskedPeriodFindingCircuitOf_wellTyped` — the entire circuit (oracle ; shifted IQFT) is well-typed
      at `selectModexpDim` (not just the oracle).  Needs `0 < m`.
    * `maskedPeriodFindingCircuitOf_cnotCount` / `_oneQCount` — same-object `BaseUCom` gate counts =
      oracle's (symbolic) + the closed-form IQFT counts.  HONEST metric caveat: the oracle summand stays as
      `cnotCountU (Gate.toUCom …)` — a DIFFERENT metric from its reversible `Gate.tcount` (no bridge exists).

  §4 — THEOREM C.1 `maskedPeriodFindingCircuitOf_postIQFT_state_sum`: the EXPLICIT post-inverse-QFT state on
  the ACTUAL circuit.  The middle-register `IQFT` expansion is now PROVED (via the reusable
  `MidRegisterIQFT.uc_eval_IQFT_kron_mid` = shift-kron ∘ control-kron ∘ `iqft_correct`, and
  `uc_eval_IQFT_expWindow_sum`): `uc_eval (maskedPeriodFindingCircuitOf …) * input = ∑_{e,s,y} (amp e ·
  1/√W · IQFT_matrix m y v_{e,s}) · |output with exponent window overwritten to y⟩`.  ENDIANNESS is HONEST:
  `v_{e,s}` is the literal register value (`funbool_to_nat` of the window), which equals `bitReverseVal m e`
  because `decodeExp` is little-endian while `f_to_vec` is MSB-first — NOT idealized to `e`.

  §5 — THEOREM C.2 `maskedPeriodFindingCircuitOf_exp_marginal`: the EXPONENT-register Born measurement
  probability, measuring the MIDDLE register IN PLACE (`CoherentMaskedMeasure.expMarginalProb` via
  `natExpVal`, NOT target marginalization).  It is the PHASE-PRESERVING fibre sum
  `∑_i [natExpVal(i)=y0]·‖∑_{(e,s,y): idx=i} amp e·1/√W·IQFT_matrix m y v_{e,s}‖²` — each fibre amplitude is
  the COHERENT sum over branches landing on that basis index, so interference between exponent branches
  sharing a post-oracle environment is retained (via the reusable `expMarginalProb_basis_sum`).

  HONEST — what remains OPEN: masked-QPE SUCCESS (the inverse-QFT PEAK law connecting this exact measurement
  probability to discrete-log / period recovery — the load-bearing quantum keystone, `EkeraHastad`
  post-processing) is NOT proved here; only the EXACT measurement-probability formula is.  Efficiency (the
  `2^m`-branch SELECT is exponential; paper's per-`|e⟩`-bit oracle unbuilt) and small `Δ_N(L)` (Assumption 1)
  remain as before.
-/
import FormalRV.Shor.CFS.CoherentAllE
import FormalRV.Shor.CFS.MidRegisterIQFT
import FormalRV.QFT.IQFTDef
import FormalRV.QFT.IQFTCorrectness
import FormalRV.QPE.PhaseKickback.ShiftedCascade
import FormalRV.Resource.UComCount
import FormalRV.QPE.QPECount
import FormalRV.QFT.IQFTCount
import FormalRV.Shor.MainAlgorithm.QuantumAndContinuedFractions.QuantumPrimitives

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open FormalRV.SQIRPort (map_qubits IQFT iqft_wellTyped iqft_correct wellTyped_map_qubits_shift
  uc_eval_control_register_circuit_kron_vec vec_eq_sum_basis IQFT_matrix IQFT_matrix_mul_basis_apply)
open FormalRV.QFT.TwoRegisterQFT (wellTyped_map_qubits_id_embed uc_eval_map_qubits_shift_kron_vec)
open FormalRV.Resource (cnotCountU oneQCountU cnotCountU_seq oneQCountU_seq cnotCountU_map_qubits
  oneQCountU_map_qubits cnotCountU_IQFT oneQCountU_IQFT)
open scoped BigOperators

/-- **★ POST-ORACLE STATE-VECTOR EXPANSION (amplitudes intact) ★.**  `uc_eval (toUCom C)` of the ONE
    gate `C = selectTruncModexpOf …` applied to the exponent+mask input vector is the explicit sum over
    `(e,s)` of the output basis states — each `(e,s)`-branch keeps its amplitude `amp e · 1/√W` (the
    exponent register still reads `e`, the target register `s + f̃(e)`), so PHASE/coherence is preserved
    (vs. the phase-blind `targetMarginalProb`).  Pure linearity of the single unitary (per-branch
    `uc_eval`); holds for ARBITRARY `amp`, `W` (it is a NORMALIZED pure state only under the extra
    `0 < W` ∧ `∑_e ‖amp e‖² = 1` hypotheses — see `selectTruncModexpOf_allE_state_normalized`).  This is
    the phase-preserving object the inverse-QFT/masked-QPE step will measure. -/
theorem selectTruncModexpOf_allE_state_sum (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (amp : Nat → ℂ) (W : Nat) :
    uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
          (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
        * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
            (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
              • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                  (selectTruncSeedInput accBits w bits numWin numP m e s))
      = ∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
          (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
            • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP m e s)) := by
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [Matrix.mul_smul, selectTruncModexpOf_uc_eval P ainvssOf numP w bits numWin g N m accBits t
        hnumP hw hbits haccBits h2t (selectTruncSeedInput accBits w bits numWin numP m e s)]

/-- **Normalized post-oracle pure state**: under `0 < W` and a normalized exponent superposition
    `∑_e ‖amp e‖² = 1`, the post-oracle state is a genuine UNIT vector (`∑_i ‖ψ_i‖² = 1`) — so
    `selectTruncModexpOf_allE_state_sum` really is a normalized pure state.  (Per-`e` table contract
    `hPOf` + no-wrap `hnw`, used to make the `(e,s)` output basis states distinct / Parseval-summable.) -/
theorem selectTruncModexpOf_allE_state_normalized (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (amp : Nat → ℂ) (W : Nat) (hW : 0 < W)
    (hnorm : ∑ e ∈ Finset.range (2 ^ m), Complex.normSq (amp e) = 1)
    (hPOf : ∀ e, e < 2 ^ m → ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvssOf e j k < P j ∧ residueConst g N (P j) e k * ainvssOf e j k % (P j) = 1)
    (hnw : ∀ e, e < 2 ^ m → truncCleanReadout P numP g N m bits t e + W ≤ N / 2 ^ t) :
    ∑ i : Fin (2 ^ (selectModexpDim accBits w bits numWin numP m)),
        Complex.normSq
          ((uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
                (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
            * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
                (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                  • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                      (selectTruncSeedInput accBits w bits numWin numP m e s))) i 0) = 1 := by
  have htarg : ∀ e, e < 2 ^ m → ∀ s, s < W →
      natTargetVal (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
        (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
          (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
            (selectTruncSeedInput accBits w bits numWin numP m e s)))
        = s + truncCleanReadout P numP g N m bits t e := by
    intro e he s hs
    rw [natTargetVal_funbool _ _ (accBits + 1)
          (target_idx_lt_selectModexpDim accBits w bits numWin numP m)]
    exact selectTruncModexpOf_seed_readout P ainvssOf numP w bits numWin g N m accBits t hnumP hw
      hbits haccBits h2t hQfit e he (hPOf e he) W s hs (hnw e he)
  rw [selectTruncModexpOf_allE_state_sum P ainvssOf numP w bits numWin g N m accBits t
        hnumP hw hbits haccBits h2t amp W,
      show (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
              (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                    (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                      (selectTruncSeedInput accBits w bits numWin numP m e s)))
          = ∑ p ∈ (Finset.range (2 ^ m)) ×ˢ (Finset.range W),
              (amp p.1 * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • basis_vector (2 ^ (selectModexpDim accBits w bits numWin numP m))
                    (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                      (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                        (selectTruncSeedInput accBits w bits numWin numP m p.1 p.2)))
          from by
            rw [Finset.sum_product]
            apply Finset.sum_congr rfl; intro e _; dsimp only
            apply Finset.sum_congr rfl; intro s _; dsimp only; rw [f_to_vec]]
  rw [basis_sum_normSq_weighted (selectModexpDim accBits w bits numWin numP m)
        ((Finset.range (2 ^ m)) ×ˢ (Finset.range W))
        (fun p => amp p.1 * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
        (fun p => funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
          (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
            (selectTruncSeedInput accBits w bits numWin numP m p.1 p.2)))
        (fun p _ => funbool_to_nat_lt _ _)
        (fun p hp q hq heq => by
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp hq
          have hep : natExpVal (selectModexpDim accBits w bits numWin numP m)
              (gidney25Dim accBits w bits numWin numP) m
              (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP m p.1 p.2))) = p.1 := by
            rw [natExpVal_funbool _ _ _ m (fun j _ => by simp only [selectModexpDim]; omega)]
            exact selectTruncModexpOf_exp_preserved P ainvssOf numP w bits numWin g N m accBits t
              hnumP hw hbits haccBits h2t p.1 p.2 hp.1
          have hqq : natExpVal (selectModexpDim accBits w bits numWin numP m)
              (gidney25Dim accBits w bits numWin numP) m
              (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP m q.1 q.2))) = q.1 := by
            rw [natExpVal_funbool _ _ _ m (fun j _ => by simp only [selectModexpDim]; omega)]
            exact selectTruncModexpOf_exp_preserved P ainvssOf numP w bits numWin g N m accBits t
              hnumP hw hbits haccBits h2t q.1 q.2 hq.1
          have heq_e : p.1 = q.1 := by
            rw [← hep, ← hqq]
            exact congrArg (natExpVal (selectModexpDim accBits w bits numWin numP m)
              (gidney25Dim accBits w bits numWin numP) m) heq
          have h1 := htarg p.1 hp.1 p.2 hp.2
          have h2 := htarg q.1 hq.1 q.2 hq.2
          have h3 : natTargetVal (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
              (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP m p.1 p.2)))
              = natTargetVal (selectModexpDim accBits w bits numWin numP m) (accBits + 1)
                (funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
                  (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                    (selectTruncSeedInput accBits w bits numWin numP m q.1 q.2))) := congrArg _ heq
          rw [h1, h2, heq_e] at h3
          exact Prod.ext heq_e (by omega)),
      Finset.sum_product]
  rw [← hnorm]
  apply Finset.sum_congr rfl; intro e _
  dsimp only
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Complex.normSq_mul,
      show Complex.normSq ((Real.sqrt (W : ℝ) : ℂ)⁻¹) = 1 / W by
        rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity), one_div]]
  field_simp

/-! ## §2. The syntactic masked period-finding circuit (oracle ; inverse-QFT on the exponent register). -/

/-- **The syntactic masked period-finding circuit**: the coherent oracle `selectTruncModexpOf` followed
    by an inverse-QFT on the EXPONENT register `[gidney25Dim, gidney25Dim+m)` (the `m`-qubit `IQFT`
    shifted into place by `map_qubits (·+gidney25Dim)`).  ONE `BaseUCom`, oracle component EXACTLY
    `selectTruncModexpOf`. -/
noncomputable def maskedPeriodFindingCircuitOf (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) :
    BaseUCom (selectModexpDim accBits w bits numWin numP m) :=
  UCom.seq (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
      (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
    (FormalRV.SQIRPort.map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q)
      (FormalRV.SQIRPort.IQFT m))

/-- **★ MASKED PERIOD-FINDING STATE AT THE INVERSE-QFT STAGE ★.**  Running the full syntactic circuit
    `maskedPeriodFindingCircuitOf` on the exponent+mask input equals the inverse-QFT (on the exponent
    register) applied to the POST-ORACLE state (`selectTruncModexpOf_allE_state_sum`).  Exact, on the
    actual circuit — the phase-preserving state the exponent measurement will read.  (The EXPLICIT
    post-IQFT finite-sum needs the middle-register IQFT expansion — see the header.) -/
theorem maskedPeriodFindingCircuitOf_state_eq (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (amp : Nat → ℂ) (W : Nat) :
    uc_eval (maskedPeriodFindingCircuitOf P ainvssOf numP w bits numWin g N m accBits t)
        * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
            (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
              • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                  (selectTruncSeedInput accBits w bits numWin numP m e s))
      = uc_eval (FormalRV.SQIRPort.map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q)
            (FormalRV.SQIRPort.IQFT m))
          * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
              (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                    (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                      (selectTruncSeedInput accBits w bits numWin numP m e s))) := by
  unfold maskedPeriodFindingCircuitOf
  rw [show uc_eval (UCom.seq (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
          (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
          (FormalRV.SQIRPort.map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q)
            (FormalRV.SQIRPort.IQFT m)))
        = uc_eval (FormalRV.SQIRPort.map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q)
            (FormalRV.SQIRPort.IQFT m))
          * uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
              (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)) from rfl,
      Matrix.mul_assoc]
  congr 1
  exact selectTruncModexpOf_allE_state_sum P ainvssOf numP w bits numWin g N m accBits t
    hnumP hw hbits haccBits h2t amp W

/-! ## §3. Hygiene: the WHOLE composed `BaseUCom` is well-typed, and its resource decomposes on the same object. -/

/-- **★ The masked period-finding circuit is WELL-TYPED as a whole `BaseUCom`.**  Not just the oracle:
    `UCom.seq (Gate.toUCom … selectTruncModexpOf) (map_qubits (·+gidney25Dim) (IQFT m))` uses only qubits
    `< selectModexpDim`.  Oracle part via `selectTruncModexpOf_wellTyped` + the `Gate→UCom` bridge; IQFT part
    by shift-embedding `IQFT m` (well-typed at `gidney25Dim+m`) into the wider `selectModexpDim` (scratch
    above).  Needs `0 < m` (for `iqft_wellTyped`). -/
theorem maskedPeriodFindingCircuitOf_wellTyped (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hm : 0 < m) :
    UCom.WellTyped (selectModexpDim accBits w bits numWin numP m)
      (maskedPeriodFindingCircuitOf P ainvssOf numP w bits numWin g N m accBits t) := by
  unfold maskedPeriodFindingCircuitOf
  refine UCom.WellTyped.seq ?_ ?_
  · exact wellTyped_toUCom_of_Gate_WellTyped (selectModexpDim accBits w bits numWin numP m)
      (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
      (selectTruncModexpOf_wellTyped P ainvssOf numP w bits numWin g N m accBits t
        hnumP hw hbits haccBits h2t)
  · have h1 : UCom.WellTyped (gidney25Dim accBits w bits numWin numP + m)
        (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (IQFT m)) :=
      wellTyped_map_qubits_shift (IQFT m) (iqft_wellTyped m hm)
    rw [show (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (IQFT m)
            : FormalRV.Framework.BaseUCom (selectModexpDim accBits w bits numWin numP m))
          = map_qubits (fun q => q)
              (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (IQFT m))
        from (map_qubits_comp (fun q => q)
          (fun q => gidney25Dim accBits w bits numWin numP + q) (IQFT m)).symm]
    exact wellTyped_map_qubits_id_embed (by simp only [selectModexpDim]; omega)
      (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (IQFT m)) h1

/-- **Same-object CNOT count of the composed circuit.**  `cnotCountU` distributes over `UCom.seq` and is
    invariant under `map_qubits`, so the whole circuit's CNOT count is the oracle's (as a `BaseUCom`) plus
    the closed-form IQFT CNOT count `3·⌊m/2⌋ + m·(m−1)`.  HONEST NOTE: the oracle summand is left as
    `cnotCountU (Gate.toUCom …)` — the `BaseUCom` CNOT metric — which is a DIFFERENT metric from the oracle's
    reversible `Gate.tcount` (`selectTruncModexpOf_tcount`); no `tcount ↔ cnotCountU` bridge exists, so this
    is internal `BaseUCom`-level accounting, not a fused third-party gate tally. -/
theorem maskedPeriodFindingCircuitOf_cnotCount (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) :
    cnotCountU (maskedPeriodFindingCircuitOf P ainvssOf numP w bits numWin g N m accBits t)
      = cnotCountU (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
          (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
        + (3 * (m / 2) + m * (m - 1)) := by
  unfold maskedPeriodFindingCircuitOf
  rw [cnotCountU_seq, cnotCountU_map_qubits, cnotCountU_IQFT]

/-- **Same-object single-qubit-gate count of the composed circuit** (companion of the CNOT count): oracle's
    `BaseUCom` 1Q count plus the closed-form IQFT 1Q count `3·(m·(m−1)/2) + m + 2`.  Same honest metric
    caveat as `maskedPeriodFindingCircuitOf_cnotCount`. -/
theorem maskedPeriodFindingCircuitOf_oneQCount (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) :
    oneQCountU (maskedPeriodFindingCircuitOf P ainvssOf numP w bits numWin g N m accBits t)
      = oneQCountU (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
          (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
        + (3 * (m * (m - 1) / 2) + m + 2) := by
  unfold maskedPeriodFindingCircuitOf
  rw [oneQCountU_seq, oneQCountU_map_qubits, oneQCountU_IQFT]

/-! ## §4. THEOREM C.1 — explicit post-inverse-QFT state (finite sum over `(e, s, y)`). -/

/-- **★★★ EXPLICIT POST-INVERSE-QFT STATE ★★★.**  Running the ACTUAL syntactic circuit
    `maskedPeriodFindingCircuitOf` on the exponent+mask input yields the EXPLICIT finite superposition
    over exponent `e`, mask seed `s`, and measured Fourier outcome `y`: the amplitude on the basis state
    whose exponent window has been OVERWRITTEN to `y` (data/scratch untouched, `overwriteWindow`) is
    `amp e · (1/√W) · IQFT_matrix m y v_{e,s}`, where `v_{e,s} = funbool_to_nat m (window bits of the
    post-oracle output)` is the exponent register's NUMERIC value seen by the inverse-QFT.  Same circuit
    object whose T-count is counted; phase-preserving (`IQFT_matrix` is complex — coherence intact).

    ENDIANNESS (honest): the exponent register is little-endian (`decodeExp`, position `gidney25Dim+k` has
    weight `2^k`) while `f_to_vec`/`funbool_to_nat` read MSB-first, so `v_{e,s}` is the BIT-REVERSAL of the
    logical exponent `e` (`= bitReverseVal m e` via `selectTruncModexpOf_exp_preserved`); it is written here
    as the literal register value `funbool_to_nat m (fun j => output (gidney25Dim + j))`, not idealized. -/
theorem maskedPeriodFindingCircuitOf_postIQFT_state_sum (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hm : 0 < m) (amp : Nat → ℂ) (W : Nat) :
    uc_eval (maskedPeriodFindingCircuitOf P ainvssOf numP w bits numWin g N m accBits t)
        * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
            (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
              • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                  (selectTruncSeedInput accBits w bits numWin numP m e s))
      = ∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W, ∑ y : Fin (2 ^ m),
          ((amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
              * IQFT_matrix m y ⟨funbool_to_nat m (fun j =>
                    Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                      (selectTruncSeedInput accBits w bits numWin numP m e s)
                      (gidney25Dim accBits w bits numWin numP + j)),
                  funbool_to_nat_lt m _⟩)
            • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                (overwriteWindow (gidney25Dim accBits w bits numWin numP) m
                  (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                    (selectTruncSeedInput accBits w bits numWin numP m e s)) y.val) := by
  have hdim : selectModexpDim accBits w bits numWin numP m
      = gidney25Dim accBits w bits numWin numP + (m + m) := by
    unfold selectModexpDim; omega
  have key : ∀ e s,
      uc_eval (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (IQFT m)
            : FormalRV.Framework.BaseUCom (selectModexpDim accBits w bits numWin numP m))
          * f_to_vec (selectModexpDim accBits w bits numWin numP m)
              (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                (selectTruncSeedInput accBits w bits numWin numP m e s))
        = ∑ y : Fin (2 ^ m),
            IQFT_matrix m y ⟨funbool_to_nat m (fun j =>
                  Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                    (selectTruncSeedInput accBits w bits numWin numP m e s)
                    (gidney25Dim accBits w bits numWin numP + j)),
                funbool_to_nat_lt m _⟩
              • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                  (overwriteWindow (gidney25Dim accBits w bits numWin numP) m
                    (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                      (selectTruncSeedInput accBits w bits numWin numP m e s)) y.val) := by
    intro e s
    rw [hdim]
    exact uc_eval_IQFT_expWindow_sum (gidney25Dim accBits w bits numWin numP) m hm
      (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
        (selectTruncSeedInput accBits w bits numWin numP m e s))
  rw [maskedPeriodFindingCircuitOf_state_eq P ainvssOf numP w bits numWin g N m accBits t
        hnumP hw hbits haccBits h2t amp W]
  -- `uc_eval` returns a `Square`, so the product uses the `CStarMatrix` `HMul` instance (defeq to the
  -- plain `Matrix` one) — `erw` matches `Matrix.mul_sum` up to that instance defeq.
  erw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [Matrix.mul_smul, key e s, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [smul_smul]

/-! ## §5. THEOREM C.2 — exponent-register Born measurement probability (phase-preserving fibre sum). -/

/-- The complex amplitude of the `(e, s, y)` branch in the post-inverse-QFT masked period-finding state
    (see `maskedPeriodFindingCircuitOf_postIQFT_state_sum`): `amp e · (1/√W) · IQFT_matrix m y v_{e,s}`. -/
noncomputable def pfcBranchCoeff (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) (amp : Nat → ℂ) (W : Nat)
    (a : Nat × Nat × Fin (2 ^ m)) : ℂ :=
  amp a.1 * (Real.sqrt (W : ℝ) : ℂ)⁻¹
    * IQFT_matrix m a.2.2 ⟨funbool_to_nat m (fun j =>
        Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
          (selectTruncSeedInput accBits w bits numWin numP m a.1 a.2.1)
          (gidney25Dim accBits w bits numWin numP + j)), funbool_to_nat_lt m _⟩

/-- The basis index of the `(e, s, y)` branch: the post-oracle output with its exponent window overwritten
    to the Fourier outcome `y` (data/scratch untouched). -/
noncomputable def pfcBranchIdx (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) (a : Nat × Nat × Fin (2 ^ m)) : Nat :=
  funbool_to_nat (selectModexpDim accBits w bits numWin numP m)
    (overwriteWindow (gidney25Dim accBits w bits numWin numP) m
      (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
        (selectTruncSeedInput accBits w bits numWin numP m a.1 a.2.1)) a.2.2.val)

/-- **★★★ EXPONENT-REGISTER MEASUREMENT PROBABILITY ★★★.**  The Born probability of reading exponent
    outcome `y0` after the ACTUAL masked period-finding circuit is the PHASE-PRESERVING fibre sum: for each
    basis index `i` whose exponent register decodes to `y0`, the squared modulus of the COHERENT sum of the
    `(e, s, y)`-branch amplitudes landing on `i`.  Interference between exponent branches sharing a
    post-oracle environment (same target value `s + f̃(e)`) is RETAINED — the honest QPE marginal, obtained
    by measuring the MIDDLE exponent register in place (`expMarginalProb`, NOT target marginalization).  On
    the same syntactic circuit whose T-count is counted. -/
theorem maskedPeriodFindingCircuitOf_exp_marginal (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hm : 0 < m) (amp : Nat → ℂ) (W : Nat) (y0 : Nat) :
    expMarginalProb (selectModexpDim accBits w bits numWin numP m)
        (gidney25Dim accBits w bits numWin numP) m
        (uc_eval (maskedPeriodFindingCircuitOf P ainvssOf numP w bits numWin g N m accBits t)
          * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
              (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                    (selectTruncSeedInput accBits w bits numWin numP m e s))) y0
      = ∑ i : Fin (2 ^ selectModexpDim accBits w bits numWin numP m),
          if natExpVal (selectModexpDim accBits w bits numWin numP m)
              (gidney25Dim accBits w bits numWin numP) m i.val = y0 then
            Complex.normSq (∑ a ∈ ((Finset.range (2 ^ m)) ×ˢ
                ((Finset.range W) ×ˢ (Finset.univ : Finset (Fin (2 ^ m))))).filter
                (fun a => pfcBranchIdx P ainvssOf numP w bits numWin g N m accBits t a = i.val),
              pfcBranchCoeff P ainvssOf numP w bits numWin g N m accBits t amp W a)
          else 0 := by
  rw [maskedPeriodFindingCircuitOf_postIQFT_state_sum P ainvssOf numP w bits numWin g N m accBits t
        hnumP hw hbits haccBits h2t hm amp W,
      show (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W, ∑ y : Fin (2 ^ m),
              ((amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                  * IQFT_matrix m y ⟨funbool_to_nat m (fun j =>
                        Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                          (selectTruncSeedInput accBits w bits numWin numP m e s)
                          (gidney25Dim accBits w bits numWin numP + j)), funbool_to_nat_lt m _⟩)
                • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                    (overwriteWindow (gidney25Dim accBits w bits numWin numP) m
                      (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
                        (selectTruncSeedInput accBits w bits numWin numP m e s)) y.val))
            = ∑ a ∈ ((Finset.range (2 ^ m)) ×ˢ
                ((Finset.range W) ×ˢ (Finset.univ : Finset (Fin (2 ^ m))))),
              pfcBranchCoeff P ainvssOf numP w bits numWin g N m accBits t amp W a
                • basis_vector (2 ^ selectModexpDim accBits w bits numWin numP m)
                    (pfcBranchIdx P ainvssOf numP w bits numWin g N m accBits t a)
        from by simp only [Finset.sum_product]; rfl,
      expMarginalProb_basis_sum (selectModexpDim accBits w bits numWin numP m)
        (gidney25Dim accBits w bits numWin numP) m _
        (pfcBranchCoeff P ainvssOf numP w bits numWin g N m accBits t amp W)
        (pfcBranchIdx P ainvssOf numP w bits numWin g N m accBits t) y0]

/-! ## The post-oracle state + masked period-finding circuit pass the VERIFIER gate (axiom-clean). -/

#verify_clean selectTruncModexpOf_allE_state_sum
#verify_clean selectTruncModexpOf_allE_state_normalized
#verify_clean maskedPeriodFindingCircuitOf_state_eq
#verify_clean maskedPeriodFindingCircuitOf_wellTyped
#verify_clean maskedPeriodFindingCircuitOf_cnotCount
#verify_clean maskedPeriodFindingCircuitOf_oneQCount
#verify_clean maskedPeriodFindingCircuitOf_postIQFT_state_sum
#verify_clean maskedPeriodFindingCircuitOf_exp_marginal

end FormalRV.CFS
