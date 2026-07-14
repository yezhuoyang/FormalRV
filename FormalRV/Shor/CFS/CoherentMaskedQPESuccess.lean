/-
  FormalRV.Shor.CFS.CoherentMaskedQPESuccess — toward masked-QPE SUCCESS on the welded circuit.

  Builds on `CoherentMaskedQPE` (Theorem C.1 post-IQFT state, Theorem C.2 exponent Born marginal).  This
  file OPERATIONALIZES the endianness (the reviewer's hard prerequisite) and normalization, then exposes the
  QPE-amplitude structure of the exponent measurement.

  §1 — ENDIANNESS (bit-reversal made explicit, not handwaved):
    * `postOracle_window_eq_bitReverse` — the post-oracle exponent-register NUMERIC value seen by the
      inverse-QFT equals `bitReverseVal m e` (the little-endian arithmetic seed vs the MSB-first `f_to_vec`).
    * `natExpVal_overwriteWindow_eq_bitReverse` — the MEASURED exponent outcome (`natExpVal`) of a window
      overwritten to Fourier index `y` equals `bitReverseVal m y`.

  §2 — NORMALIZATION: `expMarginalProb_total_eq_normSq` (the exponent distribution sums to `∑‖ψ‖²`) and the
      genuine-probability corollary via unitarity of the whole circuit.

  IMPORTANT FINDING (see §3 header): the LEAN-PROVED fact is that the value the inverse-QFT transforms is
  `bitReverseVal m e`, NOT `e` (the arithmetic register is little-endian — the oracle selects branch `e` by
  `decodeExp` — while the inverse-QFT reads MSB-first).  CONSEQUENCE (a correct inference, not a formalized
  theorem): a period orbit is transformed as a bit-reversed set, which generically is NOT an arithmetic
  progression, so the existing AP peak-law route (`qpe_prob_peak_bound`) does not apply to THIS circuit
  as-built.  The FIX is an explicit exponent bit-reversal (`SQIRPort.bit_reversal_swaps m`, the existing
  `QFT.BitReverseAdapter`) before the IQFT — built in `CoherentMaskedQPEFixed`, not silently assumed.

  No sorry / admit / axiom / native_decide.
-/
import FormalRV.Shor.CFS.CoherentMaskedQPE
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.QPE.QPEAmplitude
import FormalRV.Core.UComUnitary
import FormalRV.Shor.VerifiedShor.WindowedSwapLoaderWithDataClear.SourceIndexArithmetic
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open FormalRV.Framework (bitReverseVal bitReverseVal_testBit bitReverseVal_lt bitReverseVal_involutive
  funbool_to_nat funbool_to_nat_congr nat_to_funbool)
open FormalRV.SQIRPort (IQFT_matrix)
open VerifiedShor.Windowed (nat_to_funbool_eq_testBit)
open scoped BigOperators

/-! ## §1. Endianness bridges — the bit-reversal made explicit. -/

/-- `expBit` (the seed/guard bit extractor) is exactly `Nat.testBit`. -/
theorem expBit_eq_testBit (e k : Nat) : expBit e k = e.testBit k := by
  unfold expBit; rw [Nat.testBit_eq_decide_div_mod_eq]

/-- `matchesExpB = true` unpacks to per-bit equality with `expBit` (the converse of `decodeExp_of_expBits`
    at the bit level). -/
theorem matchesExpB_bit (eBase e : Nat) (f : Nat → Bool) :
    ∀ (m : Nat), matchesExpB eBase e f m = true → ∀ k, k < m → f (eBase + k) = expBit e k
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | (m + 1), h, k, hk => by
      rw [matchesExpB, Bool.and_eq_true, beq_iff_eq] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | hk'
      · exact matchesExpB_bit eBase e f m h.1 k hk'
      · rw [hk']; exact h.2

/-- **★ ENDIANNESS BRIDGE (a).**  The NUMERIC value of the post-oracle exponent register — as the
    inverse-QFT reads it (`funbool_to_nat`, MSB-first) — is `bitReverseVal m e`, NOT `e`.  The little-endian
    arithmetic seed (`decodeExp = e`) is bit-reversed relative to the MSB-first `f_to_vec` convention. -/
theorem postOracle_window_eq_bitReverse (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (e s : Nat) (he : e < 2 ^ m) :
    funbool_to_nat m (fun j =>
        Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
          (selectTruncSeedInput accBits w bits numWin numP m e s)
          (gidney25Dim accBits w bits numWin numP + j))
      = bitReverseVal m e := by
  have hdec := selectTruncModexpOf_exp_preserved P ainvssOf numP w bits numWin g N m accBits t
    hnumP hw hbits haccBits h2t e s he
  have hmatch : matchesExpB (gidney25Dim accBits w bits numWin numP) e
      (Gate.applyNat (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t)
        (selectTruncSeedInput accBits w bits numWin numP m e s)) m = true :=
    (matchesExpB_iff_decode (gidney25Dim accBits w bits numWin numP) _ m e).mpr
      (by rw [hdec, Nat.mod_eq_of_lt he])
  have hbit := matchesExpB_bit (gidney25Dim accBits w bits numWin numP) e _ m hmatch
  unfold bitReverseVal
  apply funbool_to_nat_congr
  intro j hj
  rw [hbit j hj, expBit_eq_testBit]

/-- **★ ENDIANNESS BRIDGE (b).**  The MEASURED exponent outcome (`natExpVal`, MSB-first) of a state whose
    exponent window was overwritten to the raw Fourier index `y` is `bitReverseVal m y` — the raw IQFT index
    and the measured register value differ by a bit-reversal. -/
theorem natExpVal_overwriteWindow_eq_bitReverse (a m : Nat) (f : Nat → Bool) (y : Nat) :
    natExpVal (a + (m + m)) a m (funbool_to_nat (a + (m + m)) (overwriteWindow a m f y))
      = bitReverseVal m y := by
  rw [natExpVal_funbool (a + (m + m)) a (overwriteWindow a m f y) m (fun j hj => by omega)]
  refine decodeExp_of_expBits a m (bitReverseVal m y) (overwriteWindow a m f y)
    (bitReverseVal_lt m y) (fun k hk => ?_)
  simp only [overwriteWindow]
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, nat_to_funbool_eq_testBit,
      expBit_eq_testBit, bitReverseVal_testBit m y k hk]

/-! ## §2. Normalization — the exponent measurement is a genuine probability distribution. -/

/-- **Norm preservation under a well-typed circuit.**  `uc_eval` of a well-typed `BaseUCom` is unitary
    (`uc_eval_unitary_of_wellTyped`), so it preserves the total squared norm `∑_i ‖·‖²` of a column vector. -/
theorem sum_normSq_uc_eval_preserved {dim : Nat} (c : FormalRV.Framework.BaseUCom dim)
    (h : UCom.WellTyped dim c) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    ∑ i : Fin (2 ^ dim), Complex.normSq ((uc_eval c * ψ) i 0)
      = ∑ i : Fin (2 ^ dim), Complex.normSq (ψ i 0) := by
  have key : ∀ (φ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ),
      (φ.conjTranspose * φ) 0 0 = ((∑ i : Fin (2 ^ dim), Complex.normSq (φ i 0) : ℝ) : ℂ) := by
    intro φ
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have huc : (uc_eval c * ψ).conjTranspose * (uc_eval c * ψ) = ψ.conjTranspose * ψ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (uc_eval c).conjTranspose, uc_eval_unitary_of_wellTyped c h, Matrix.one_mul]
  have h00 := congrArg (fun M => M 0 0) huc
  simp only [key (uc_eval c * ψ), key ψ] at h00
  exact_mod_cast h00

/-- **★ THE EXPONENT MEASUREMENT DISTRIBUTION SUMS TO 1** on the ACTUAL circuit, under `0 < W` and a
    normalized exponent superposition `∑_e ‖amp e‖² = 1` (+ per-`e` table contract `hPOf`, no-wrap `hnw`).
    So `maskedPeriodFindingCircuitOf_exp_marginal` really is a genuine probability distribution.  Proof:
    the whole circuit's `uc_eval` is unitary (`sum_normSq_uc_eval_preserved` twice — pull the norm back
    through the composed circuit and re-push through the oracle), landing on
    `selectTruncModexpOf_allE_state_normalized`. -/
theorem maskedPeriodFindingCircuitOf_exp_marginal_total (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hm : 0 < m) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (amp : Nat → ℂ) (W : Nat)
    (hW : 0 < W) (hnorm : ∑ e ∈ Finset.range (2 ^ m), Complex.normSq (amp e) = 1)
    (hPOf : ∀ e, e < 2 ^ m → ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvssOf e j k < P j ∧ residueConst g N (P j) e k * ainvssOf e j k % (P j) = 1)
    (hnw : ∀ e, e < 2 ^ m → truncCleanReadout P numP g N m bits t e + W ≤ N / 2 ^ t) :
    ∑ y0 ∈ Finset.range (2 ^ m),
        expMarginalProb (selectModexpDim accBits w bits numWin numP m)
          (gidney25Dim accBits w bits numWin numP) m
          (uc_eval (maskedPeriodFindingCircuitOf P ainvssOf numP w bits numWin g N m accBits t)
            * (∑ e ∈ Finset.range (2 ^ m), ∑ s ∈ Finset.range W,
                (amp e * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                  • f_to_vec (selectModexpDim accBits w bits numWin numP m)
                      (selectTruncSeedInput accBits w bits numWin numP m e s))) y0 = 1 := by
  rw [expMarginalProb_total_eq_normSq,
      sum_normSq_uc_eval_preserved
        (maskedPeriodFindingCircuitOf P ainvssOf numP w bits numWin g N m accBits t)
        (maskedPeriodFindingCircuitOf_wellTyped P ainvssOf numP w bits numWin g N m accBits t
          hnumP hw hbits haccBits h2t hm) _,
      ← sum_normSq_uc_eval_preserved
        (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
          (selectTruncModexpOf P ainvssOf numP w bits numWin g N m accBits t))
        (wellTyped_toUCom_of_Gate_WellTyped _ _
          (selectTruncModexpOf_wellTyped P ainvssOf numP w bits numWin g N m accBits t
            hnumP hw hbits haccBits h2t)) _]
  exact selectTruncModexpOf_allE_state_normalized P ainvssOf numP w bits numWin g N m accBits t
    hnumP hw hbits haccBits h2t hQfit amp W hW hnorm hPOf hnw

/-! ## §3. QPE-amplitude form of the branch coefficient — and the bit-reversal OBSTRUCTION to success.

  The `(e,s,y)`-branch coefficient of the post-IQFT state (Theorem C.1 / C.2) is, by endianness bridge (a),
  `amp e · (1/√W) · IQFT_matrix m y (bitReverseVal m e)` — the exponent register value the inverse-QFT
  transforms is `bitReverseVal m e`, NOT `e`.

  ★ WHY THE EXISTING PEAK-LAW ROUTE IS BLOCKED (reviewer steps 4–5).  What is PROVED in Lean here is
  exactly: the inverse-QFT's input register value is `bitReverseVal m e` (`postOracle_window_eq_bitReverse`)
  and the measured outcome is `bitReverseVal m y` (`natExpVal_overwriteWindow_eq_bitReverse`).  The reference
  peak law `Framework.qpe_prob_peak_bound` (`qpe_amp m y θ = (1/√2^m)·∑_x e^{2πi x θ}·IQFT_matrix m y x`, RAW
  register value `x`) lower-bounds `qpe_prob` at the closest integer to `2^m·θ` — but that ROUTE needs the
  register value to run over an ARITHMETIC PROGRESSION as the period orbit does.  Here the amplitude is
  `∑_{e ∈ orbit} … · IQFT_matrix m y (bitReverseVal m e)`, over the values `{bitReverseVal m e : e ∈ orbit}`;
  since the arithmetic register is little-endian (oracle `decodeExp`) but the inverse-QFT reads MSB-first,
  a period-`r` orbit `{e₀+j·r}` is transformed as the BIT-REVERSED set `{bitReverseVal m (e₀+j·r)}`, which
  GENERICALLY is not an arithmetic progression — so the AP peak-law route does NOT apply (this
  non-concentration is a correct INFERENCE from the proved bit-reversal, NOT itself a Lean theorem, and no
  counterexample is formalized).  The FIX (see `CoherentMaskedQPEFixed`) inserts an explicit exponent
  bit-reversal `SQIRPort.bit_reversal_swaps m` before the inverse-QFT (the existing `QFT.BitReverseAdapter`,
  `|bitReverseVal m e⟩ ↦ |e⟩`): with the register value `= e`, the amplitude becomes `∑ IQFT_matrix m y e`
  over `{e₀+j·r}` and `qpe_prob_peak_bound` applies.  We do NOT claim masked-QPE success for THIS un-reversed
  circuit. -/

/-- **★ QPE-amplitude form of the branch coefficient.**  Via endianness bridge (a), the `(e,s,y)`-branch
    coefficient is exactly `amp e · (1/√W) · IQFT_matrix m y (bitReverseVal m e)` — the register value the
    inverse-QFT sees is the BIT-REVERSAL of the logical exponent `e`.  This is the `qpe_amp`-convention shape
    (raw `IQFT_matrix` index), with the honest `bitReverseVal` exposed (the obstruction above). -/
theorem pfcBranchCoeff_qpe_form (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (amp : Nat → ℂ) (W : Nat) (a : Nat × Nat × Fin (2 ^ m)) (ha : a.1 < 2 ^ m) :
    pfcBranchCoeff P ainvssOf numP w bits numWin g N m accBits t amp W a
      = amp a.1 * (Real.sqrt (W : ℝ) : ℂ)⁻¹
        * IQFT_matrix m a.2.2 ⟨bitReverseVal m a.1, bitReverseVal_lt m a.1⟩ := by
  unfold pfcBranchCoeff
  exact congrArg
    (fun z : Fin (2 ^ m) => amp a.1 * (Real.sqrt (W : ℝ) : ℂ)⁻¹ * IQFT_matrix m a.2.2 z)
    (Fin.ext (postOracle_window_eq_bitReverse P ainvssOf numP w bits numWin g N m accBits t
      hnumP hw hbits haccBits h2t a.1 a.2.1 ha))

#verify_clean expBit_eq_testBit
#verify_clean matchesExpB_bit
#verify_clean postOracle_window_eq_bitReverse
#verify_clean natExpVal_overwriteWindow_eq_bitReverse
#verify_clean sum_normSq_uc_eval_preserved
#verify_clean maskedPeriodFindingCircuitOf_exp_marginal_total
#verify_clean pfcBranchCoeff_qpe_form

end FormalRV.CFS
