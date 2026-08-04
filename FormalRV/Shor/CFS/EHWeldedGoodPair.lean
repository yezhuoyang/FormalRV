/-
  FormalRV.Shor.CFS.EHWeldedGoodPair — the ACTUAL welded-circuit good-pair event probability, and the
  honest (hypothesis-gated) bridge to the Ekerå–Håstad PLUS Lemma-7 lower bound.

  Building on the raw two-register `(j,k)` Born marginal (`EHTwoRegBornMarginal`) and its normalization
  (`EHTwoRegNormalization`), this file:
    • defines the PLUS-convention good-pair predicate `EHGoodPairPlus ℓ m d j k`;
    • defines the ACTUAL welded good-pair event probability `ehWeldedGoodPairProbPlus` (the raw marginal of
      the welded `ehPeriodFindingCircuitBR` summed over good `(j,k)` — NO abstract `maskedGoodProb`, NO new
      probability model);
    • proves the boring probability facts: nonnegativity and `≤ 1` (the latter DIRECTLY from
      `ehPeriodFindingCircuitBR_rawTwoReg_marginal_total_eq_one` — no new normalization);
    • proves the PROVABLE branch expansion `ehWeldedGoodPairProbPlus_branch_fibre_sum` (welded event
      probability = coherent branch-fibre sum from `..._rawTwoReg_marginal_pair`; NO EH reference);
    • represents Gidney's ASSUMPTION 2 as the EXPLICIT welded masking contract
      `WeldedGidneyAssumption2Plus` (a lower-bound/stability shape, `(1−pDeviant)·ehPlusLemma7Expr ≤` the
      ACTUAL welded event probability — NOT an exact equality), and derives the welded good-pair lower
      bound `(1−pDeviant)·2^{-(ℓ+m+2)}` from it (`ehWeldedGoodPairProbPlus_ge_under_assumption2`);
    • CARRIES the Ekerå connection through `S : EkeraDLPSuccess` (`ehWeldedEkeraShortDLPSuccess_ge`, the
      same abstract measurement-distribution witness as `Capstone`).

  ⚠ NOT closed here: (a) the exact identification of the welded (masked/truncated) coherent fibre with the
  ideal EH phase sum — the `WeldedGidneyAssumption2Plus.degradation` obligation, an EXPLICIT premise, not
  asserted; (b) the marginal-decomposition LINK from the welded marginal to the carried `S` (built in
  `EHWeldedEkeraDecomposition`).  We do NOT claim full welded Shor success.  No
  `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.EHTwoRegNormalization
import FormalRV.Shor.CFS.EHPlusConvention
import FormalRV.Shor.CFS.EkeraSuccess
import FormalRV.Shor.CFS.SuccessMinimization

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Framework (f_to_vec)
open scoped BigOperators

/-! ## §1. The PLUS-convention good-pair predicate. -/

/-- **PLUS good-pair predicate.**  Frequency pair `(j,k)` is good iff the balanced residue
    (`Int.bmod`) of `2^m·k − d·j` modulo `2^(ℓ+m)` is small (`|·| ≤ 2^(m-2)`).  This is the reviewer's PLUS
    convention (cf. `EHPlusConvention.ehBePlus` fibre `x + b·d = e`); `Int.bmod` is `cresid`. -/
def EHGoodPairPlus (ℓ m d j k : ℕ) : Prop :=
  |Int.bmod ((2 : ℤ) ^ m * (k : ℤ) - (d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 2)

instance (ℓ m d j k : ℕ) : Decidable (EHGoodPairPlus ℓ m d j k) := by
  unfold EHGoodPairPlus; infer_instance

/-! ## §2. The actual welded good-pair event probability. -/

/-- **★ THE ACTUAL WELDED GOOD-PAIR EVENT PROBABILITY.**  The raw two-register `(j,k)` Born marginal of the
    ACTUAL welded circuit `ehPeriodFindingCircuitBR` (with EH register widths `nx = ℓ+m`, `ny = ℓ`), on the
    uniform `(x,y,s)` exponent+mask input, SUMMED over the good pairs `EHGoodPairPlus ℓ m d j k`.  No
    abstract probability model — this is literally the welded raw marginal restricted to the good event. -/
noncomputable def ehWeldedGoodPairProbPlus (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) : ℝ :=
  ∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
    if EHGoodPairPlus ℓ m d j.val k.val then
      ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
        (gidney25Dim accBits w bits numWin numP) (ℓ + m) ℓ
        (uc_eval (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
          * (∑ x : Fin (2 ^ (ℓ + m)), ∑ y : Fin (2 ^ ℓ), ∑ s ∈ Finset.range W,
              (amp (x.val + 2 ^ (ℓ + m) * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
                    (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
                      (x.val + 2 ^ (ℓ + m) * y.val) s)))
        j.val k.val
    else 0

/-! ## §3. Boring probability facts: nonnegativity and total bound. -/

/-- The raw two-register marginal weight is nonnegative (a sum of `Complex.normSq`). -/
theorem ehTwoRegMarginalProb_nonneg (dim gid nx ny : ℕ)
    (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (j k : ℕ) :
    0 ≤ ehTwoRegMarginalProb dim gid nx ny ψ j k := by
  unfold ehTwoRegMarginalProb decoderMarginalProb
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact Complex.normSq_nonneg _
  · exact le_refl 0

/-- The welded good-pair event probability is nonnegative. -/
theorem ehWeldedGoodPairProbPlus_nonneg (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) :
    0 ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W := by
  unfold ehWeldedGoodPairProbPlus
  apply Finset.sum_nonneg; intro j _
  apply Finset.sum_nonneg; intro k _
  split_ifs
  · exact ehTwoRegMarginalProb_nonneg _ _ _ _ _ _ _
  · exact le_refl 0

/-- **★ THE WELDED GOOD-PAIR EVENT PROBABILITY IS `≤ 1`.**  It is a sub-sum of the raw `(j,k)` marginal,
    which SUMS TO 1 (`ehPeriodFindingCircuitBR_rawTwoReg_marginal_total_eq_one`) under `0 < W`,
    `W ≤ 2^(accBits+1)`, and a normalized `amp`.  No new normalization proof — reuses the total-mass-1
    theorem and per-pair nonnegativity. -/
theorem ehWeldedGoodPairProbPlus_le_one (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hℓ : 0 < ℓ) (amp : ℕ → ℂ) (W : ℕ) (hW : 0 < W)
    (hWfit : W ≤ 2 ^ (accBits + 1))
    (hnorm : ∑ x : Fin (2 ^ (ℓ + m)), ∑ y : Fin (2 ^ ℓ),
        Complex.normSq (amp (x.val + 2 ^ (ℓ + m) * y.val)) = 1) :
    ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W ≤ 1 := by
  unfold ehWeldedGoodPairProbPlus
  rw [← ehPeriodFindingCircuitBR_rawTwoReg_marginal_total_eq_one P ainvssOf numP w bits numWin g N
        (ℓ + m) ℓ d M accBits t hnumP hw hbits haccBits h2t (by omega) hℓ amp W hW hWfit hnorm]
  apply Finset.sum_le_sum; intro j _
  apply Finset.sum_le_sum; intro k _
  split_ifs
  · exact le_refl _
  · exact ehTwoRegMarginalProb_nonneg _ _ _ _ _ _ _

/-! ## §4. The Ekerå–Håstad PLUS Lemma-7 expression (named abbreviation). -/

/-- **The Ekerå–Håstad PLUS Lemma-7 expression** for a balanced residue `c`: the RHS of
    `EHPlusConvention.ekera_lemma7_unconditional_plus`.  This is the IDEAL, UNIFORM good-pair expression
    (phase sum over `ehEPlus`/`ehBePlus`); it does NOT depend on the welded amplitude or `W`. -/
noncomputable def ehPlusLemma7Expr (ℓ m d : ℕ) (c : ℤ) : ℝ :=
  (1 / (2 : ℝ) ^ (2 * (2 * ℓ + m)))
    * ∑ e ∈ EHPlusConvention.ehEPlus ℓ m d, Complex.normSq (∑ b ∈ EHPlusConvention.ehBePlus ℓ m d e,
        Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m))
          * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1)) * (c : ℝ) : ℝ) * Complex.I))

/-- The PLUS Lemma-7 expression enjoys the Ekerå–Håstad good-pair lower bound `≥ 2^{-(ℓ+m+2)}` (a thin
    restatement of `ekera_lemma7_unconditional_plus` through the `ehPlusLemma7Expr` abbreviation). -/
theorem ehPlusLemma7Expr_lower (ℓ m d : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m)
    (c : ℤ) (hc : |c| ≤ 2 ^ (m - 2)) :
    (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) ≤ ehPlusLemma7Expr ℓ m d c :=
  EHPlusConvention.ekera_lemma7_unconditional_plus ℓ m d hℓ hm hdlt c hc

/-! ## §5. The PROVABLE branch-level expansion of the actual welded event probability. -/

/-- **★★★ WELDED GOOD-PAIR PROBABILITY = COHERENT BRANCH-FIBRE SUM.**  The ACTUAL welded good-pair event
    probability equals the sum over good `(j,k)` of the PHASE-PRESERVING coherent fibre expression from
    `ehPeriodFindingCircuitBR_rawTwoReg_marginal_pair` — for each `i` in the `(j,k)` frequency fibre, the
    squared modulus of the coherent sum of the `ehBranchCoeff` landing on `i`.  LHS is literally
    `ehWeldedGoodPairProbPlus`; this makes NO reference to the Ekerå–Håstad phase expression — it is pure
    unfolding of the welded marginal, the honest starting point for the (still-open) masking analysis. -/
theorem ehWeldedGoodPairProbPlus_branch_fibre_sum (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hℓ : 0 < ℓ) (amp : ℕ → ℂ) (W : ℕ) :
    ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W
      = ∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
          if EHGoodPairPlus ℓ m d j.val k.val then
            ∑ i : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ)),
              if rawExpVal (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
                    (gidney25Dim accBits w bits numWin numP) (ℓ + m) i.val = j.val
                  ∧ rawExpVal (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
                    (gidney25Dim accBits w bits numWin numP + (ℓ + m)) ℓ i.val = k.val then
                Complex.normSq (∑ a ∈ (ehBranchSet (ℓ + m) ℓ W).filter
                    (fun a => ehBranchIdx P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t a
                      = i.val),
                  ehBranchCoeff (ℓ + m) ℓ amp W a)
              else 0
          else 0 := by
  unfold ehWeldedGoodPairProbPlus
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  rw [ehPeriodFindingCircuitBR_rawTwoReg_marginal_pair P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M
      accBits t hnumP hw hbits haccBits h2t (by omega) hℓ amp W j.val k.val j.isLt]

/-! ## §6. The uniform EH amplitude and its normalization. -/

/-- The uniform amplitude over the two-register exponent space (size `2^(2ℓ+m)`). -/
noncomputable def ehUniformAmp (ℓ m : ℕ) : ℕ → ℂ := fun _ => (Real.sqrt ((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)⁻¹

/-- The uniform EH amplitude is normalized: `∑_{x,y} ‖ehUniformAmp (x+2^(ℓ+m)·y)‖² = 1`.  So the `= 1`
    normalization theorems apply to `ehWeldedGoodPairProbPlus … (ehUniformAmp ℓ m) W`. -/
theorem ehUniformAmp_normalized (ℓ m : ℕ) :
    ∑ x : Fin (2 ^ (ℓ + m)), ∑ y : Fin (2 ^ ℓ),
        Complex.normSq (ehUniformAmp ℓ m (x.val + 2 ^ (ℓ + m) * y.val)) = 1 := by
  have key : Complex.normSq ((Real.sqrt ((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)⁻¹) = 1 / (2 : ℝ) ^ (2 * ℓ + m) := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity), one_div]
  simp only [ehUniformAmp, key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ((2 ^ (ℓ + m) : ℕ) : ℝ) = (2 : ℝ) ^ (ℓ + m) by push_cast; ring,
      show ((2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ ℓ by push_cast; ring, ← mul_assoc, ← pow_add,
      show ℓ + m + ℓ = 2 * ℓ + m by ring]
  field_simp

/-! ## §7. The honest bridges: exact (refactored) and the masking-stability lower bound. -/

/-- **The (open) welded ↔ PLUS EXACT fibre identity.**  Premise that the welded event probability equals
    the IDEAL `ehPlusLemma7Expr`.  ⚠ For the MASKED/TRUNCATED welded circuit and a GENERAL `amp`, exact
    equality is the wrong shape (and too strong to discharge): the ideal RHS ignores `amp`/`W` and the
    masking.  Prefer `WeldedPlusFibreLower` (stability lower bound, uniform `amp`).  Kept only as an
    explicit premise. -/
def WeldedPlusFibreExpr (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) (c : ℤ) : Prop :=
  ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W
    = ehPlusLemma7Expr ℓ m d c

/-- Welded good-pair lower bound gated by the EXACT fibre identity (refactored through
    `ehPlusLemma7Expr`; see the warning on `WeldedPlusFibreExpr`). -/
theorem ehWeldedGoodPairProbPlus_ge_of_fibre (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m)
    (amp : ℕ → ℂ) (W : ℕ) (c : ℤ) (hc : |c| ≤ 2 ^ (m - 2))
    (hfibre : WeldedPlusFibreExpr P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W c) :
    (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ))
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W := by
  rw [hfibre]; exact ehPlusLemma7Expr_lower ℓ m d hℓ hm hdlt c hc

/-- **The masking-STABILITY lower bound premise (the right shape).**  Gidney-style masking degrades the
    ideal PLUS good-pair mass by at most a factor `(1 − pDeviant)`: the ACTUAL welded event probability (on
    the UNIFORM amplitude) is at least `(1 − pDeviant)` times the ideal `ehPlusLemma7Expr`.  A lower bound,
    NOT an exact equality — the correct shape for a masked/truncated circuit.  Still an explicit premise
    (the masking analysis is not done here); its conclusion side is the ACTUAL welded event probability. -/
def WeldedPlusFibreLower (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ) (c : ℤ) (pDeviant : ℝ) : Prop :=
  (1 - pDeviant) * ehPlusLemma7Expr ℓ m d c
    ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
        (ehUniformAmp ℓ m) W

/-- **★★ WELDED GOOD-PAIR LOWER BOUND FROM MASKING STABILITY (bare premise).**  Under the masking-stability
    premise `WeldedPlusFibreLower` and `pDeviant ≤ 1`, the ACTUAL welded good-pair event probability (uniform
    amplitude) is at least `(1 − pDeviant)·2^{-(ℓ+m+2)}` — the Ekerå–Håstad good-pair bound degraded by the
    masking factor.  Reuses `ehPlusLemma7Expr_lower` (= `ekera_lemma7_unconditional_plus`) and monotonicity
    of `(1 − pDeviant)·(·)`.  (The `0 ≤ pDeviant` requirement lives in the operational contract
    `WeldedGidneyAssumption2Plus`, where it is used; it is not needed for this bound.)  NO `EkeraSuccess`. -/
theorem ehWeldedGoodPairProbPlus_ge_of_stability (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m)
    (W : ℕ) (c : ℤ) (hc : |c| ≤ 2 ^ (m - 2)) (pDeviant : ℝ) (hpD1 : pDeviant ≤ 1)
    (hstab : WeldedPlusFibreLower P ainvssOf numP w bits numWin g N ℓ m d M accBits t W c pDeviant) :
    (1 - pDeviant) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ))
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (ehUniformAmp ℓ m) W :=
  le_trans (mul_le_mul_of_nonneg_left (ehPlusLemma7Expr_lower ℓ m d hℓ hm hdlt c hc) (by linarith)) hstab

/-! ## §8. The named operational masking contract (Gidney Assumption 2, PLUS) and its consequences. -/

/-- **★ WELDED GIDNEY ASSUMPTION 2 (PLUS) — the operational masking contract.**  A NON-VACUOUS, narrowly
    named bundle carrying (i) `0 ≤ pDeviant ≤ 1` and (ii) the masking-degradation obligation on the ACTUAL
    welded event probability: the welded good-pair mass (uniform amplitude) is at least `(1 − pDeviant)`
    times the ideal `ehPlusLemma7Expr`.  This IS Gidney's empirical Assumption 2 (measurement stability
    under masking), NOT a Lean algebra lemma: the welded oracle's truncated readout deviates from the ideal
    EH target (`SelectTruncEHModexp.selectTruncEHModexpOf_seed_deviation_global` /
    `EHMaskedDeviation`), and converting that VALUE-deviation into the PROBABILITY-degradation factor
    `(1 − pDeviant)` is the empirical stability step.  Every field's subject is the ACTUAL welded event
    probability — NO `maskedGoodProb`, NO abstract model. -/
structure WeldedGidneyAssumption2Plus (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ) (c : ℤ) (pDeviant : ℝ) : Prop where
  pDev_nonneg : 0 ≤ pDeviant
  pDev_le_one : pDeviant ≤ 1
  degradation : (1 - pDeviant) * ehPlusLemma7Expr ℓ m d c
    ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W

/-- The operational contract yields the bare stability lower bound premise. -/
theorem WeldedGidneyAssumption2Plus.to_WeldedPlusFibreLower {P : ℕ → ℕ} {ainvssOf : ℕ → ℕ → ℕ → ℕ}
    {numP w bits numWin g N ℓ m d M accBits t W : ℕ} {c : ℤ} {pDeviant : ℝ}
    (h : WeldedGidneyAssumption2Plus P ainvssOf numP w bits numWin g N ℓ m d M accBits t W c pDeviant) :
    WeldedPlusFibreLower P ainvssOf numP w bits numWin g N ℓ m d M accBits t W c pDeviant :=
  h.degradation

/-- **★★★ WELDED GOOD-PAIR LOWER BOUND UNDER GIDNEY ASSUMPTION 2 (PLUS).**  From the operational masking
    contract `WeldedGidneyAssumption2Plus` (which carries `0 ≤ pDeviant ≤ 1` and the degradation), the
    ACTUAL welded good-pair event probability is at least `(1 − pDeviant)·2^{-(ℓ+m+2)}` — the Ekerå–Håstad
    good-pair bound degraded by the masking factor.  All obligations are inside the explicit contract; the
    conclusion subject is the actual welded event probability. -/
theorem ehWeldedGoodPairProbPlus_ge_under_assumption2 (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m)
    (W : ℕ) (c : ℤ) (hc : |c| ≤ 2 ^ (m - 2)) (pDeviant : ℝ)
    (h : WeldedGidneyAssumption2Plus P ainvssOf numP w bits numWin g N ℓ m d M accBits t W c pDeviant) :
    (1 - pDeviant) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ))
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (ehUniformAmp ℓ m) W :=
  ehWeldedGoodPairProbPlus_ge_of_stability P ainvssOf numP w bits numWin g N ℓ m d M accBits t hℓ hm
    hdlt W c hc pDeviant h.pDev_le_one h.to_WeldedPlusFibreLower

/-! ## §9. Connection to the existing Ekerå 2023 single-run success theorem. -/

/-- **⚠ LEGACY / SUPERSEDED.**  This theorem carries an ARBITRARY `S : EkeraDLPSuccess` (the abstract seam).
    It is SUPERSEDED by `EHWeldedEkeraDecomposition`, which CONSTRUCTS the Ekerå instance from the welded
    marginal (`ehWeldedEkeraInstance` / `ehWeldedEkeraSuccess_ge_of_decomposition` /
    `ehWeldedCircuit_final_carried_bounds`).  New headline theorems must use the welded instance, not an
    arbitrary `S`.  Kept only for reference.
    **WELDED EH SHORT-DLP SUCCESS — welded good-pair bound + carried Ekerå postprocessing.**  For the
    ACTUAL welded circuit `ehPeriodFindingCircuitBR`, combines:
    (1) the welded good-pair lower bound `(1−pDeviant)·2^{-(ℓ+m+2)} ≤ ehWeldedGoodPairProbPlus …` (from the
        explicit welded masking contract `WeldedGidneyAssumption2Plus`, i.e. Gidney Assumption 2), and
    (2) the Ekerå 2023 Theorem-1 single-run recovery bound `ekeraGoodFactor τ · ekeraBalancedFactor Δ t τ ≤
        S.successProb` (from the CARRIED postprocessing contract `S : EkeraDLPSuccess`, whose Lemma-1 /
        Lemma-2 obligations are the abstract measurement-distribution seam — the SAME honest carrying as
        `Capstone`).  Reuses `EkeraDLPSuccess.success_ge` VERBATIM.
    The marginal-decomposition LINK from the welded marginal to the Ekerå instance is now BUILT in
    `EHWeldedEkeraDecomposition` (`ehWeldedEkeraInstance` constructs `measProb`/`condGood` from the welded
    marginal).  This theorem nonetheless remains SUPERSEDED, because it carries an ARBITRARY `S` rather than
    the welded-derived instance.  Here `S` is carried as the abstract quantum-distribution witness. -/
theorem ehWeldedEkeraShortDLPSuccess_ge (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m)
    (W : ℕ) (c : ℤ) (hc : |c| ≤ 2 ^ (m - 2)) (pDeviant : ℝ)
    (hA2 : WeldedGidneyAssumption2Plus P ainvssOf numP w bits numWin g N ℓ m d M accBits t W c pDeviant)
    (S : EkeraDLPSuccess) :
    ((1 - pDeviant) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ))
        ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
            (ehUniformAmp ℓ m) W)
      ∧ (ekeraGoodFactor S.τ * ekeraBalancedFactor S.Δ S.t S.τ ≤ S.successProb) :=
  ⟨ehWeldedGoodPairProbPlus_ge_under_assumption2 P ainvssOf numP w bits numWin g N ℓ m d M accBits t
      hℓ hm hdlt W c hc pDeviant hA2, S.success_ge⟩

/-! ## §10. The `pDeviant` smallness bridge (value-deviation → probability-degradation floor). -/

/-- **The welded deviation → probability EMPIRICAL step.**  Gidney's masking analysis converts the PROVEN
    value-deviation `ε` of the welded truncated readout from the ideal EH target
    (`SelectTruncEHModexp.selectTruncEHModexpOf_seed_deviation_global` /
    `EHMaskedDeviation.ehTruncReadout_deviation_of_dev_bound`) into a probability-deviation factor
    `pDeviant ≤ 2·√ε` (the `ε/S`-style infidelity bound; `MaskedAmplitude` /
    `SuccessMinimization.cfs_deviant_bound`).  We keep ONLY this probability-degradation step here as an
    explicit premise — the value-deviation `ε ≥ 0` is proven elsewhere and is NOT hidden inside it. -/
def WeldedDeviantSmallness (pDeviant ε : ℝ) : Prop := 0 ≤ ε ∧ pDeviant ≤ 2 * Real.sqrt ε

/-- The smallness premise gives the AM-GM usable form `pDeviant ≤ 2√ε ≤ S + ε/S` for any `S > 0`
    (`SuccessMinimization.cfs_deviant_bound`).  (Weaker direction: consequence of `pDeviant ≤ 2√ε`.) -/
theorem WeldedDeviantSmallness.le_amgm {pDeviant ε : ℝ} (h : WeldedDeviantSmallness pDeviant ε)
    (S : ℝ) (hS : 0 < S) : pDeviant ≤ S + ε / S :=
  le_trans h.2 (cfs_deviant_bound ε S h.1 hS)

/-- **The masking per-shot deviant-rate bound (the actual probability statement).**  Gidney's masked
    period-finding gives, for EVERY mask width `S > 0`, a per-shot deviant probability
    `pDeviant ≤ S + ε/S`, where `ε` is the PROVEN value-deviation of the welded truncated readout
    (`SelectTruncEHModexp.selectTruncEHModexpOf_seed_deviation_global` /
    `EHMaskedDeviation.ehTruncReadout_deviation_of_dev_bound`).  This `∀S`-parameterized probability bound
    is the empirical masking content; `ε` itself is proven elsewhere and NOT hidden inside. -/
def WeldedDeviantUpperBound (pDeviant ε : ℝ) : Prop := ∀ S : ℝ, 0 < S → pDeviant ≤ S + ε / S

/-- **★★ THE SMALLNESS DISCHARGE (correct direction).**  From the actual masking bound
    `∀S>0, pDeviant ≤ S+ε/S`, INSTANTIATING the optimizer `S = √ε` (`SuccessMinimization.cfs_deviant_min`:
    `√ε + ε/√ε = 2√ε`) proves `pDeviant ≤ 2√ε`, i.e. establishes `WeldedDeviantSmallness pDeviant ε`.  This
    is NOT `cfs_deviant_bound` run backwards — it uses the value AT the minimizer.  Requires `0 < ε`. -/
theorem WeldedDeviantUpperBound.to_smallness {pDeviant ε : ℝ} (h : WeldedDeviantUpperBound pDeviant ε)
    (hε : 0 < ε) : WeldedDeviantSmallness pDeviant ε :=
  ⟨le_of_lt hε, le_of_le_of_eq (h (Real.sqrt ε) (Real.sqrt_pos.mpr hε)) (cfs_deviant_min ε hε)⟩

/-- **★★ WELDED GOOD-PAIR FLOOR WITH EXPLICIT SMALLNESS.**  Threading the empirical smallness
    `pDeviant ≤ 2√ε` into the welded good-pair bound: the ACTUAL welded good-pair mass (uniform amplitude)
    is at least `(1 − 2√ε)·2^{-(ℓ+m+2)}` — a NON-TRIVIAL floor whenever `2√ε < 1`, no longer collapsing at
    `pDeviant = 1`.  Combines `ehWeldedGoodPairProbPlus_ge_under_assumption2` with the smallness premise
    (`2^{-…} ≥ 0` gives the monotonicity in `1 − pDeviant`). -/
theorem ehWeldedGoodPairProbPlus_ge_of_smallness (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m)
    (W : ℕ) (c : ℤ) (hc : |c| ≤ 2 ^ (m - 2)) (pDeviant ε : ℝ)
    (hA2 : WeldedGidneyAssumption2Plus P ainvssOf numP w bits numWin g N ℓ m d M accBits t W c pDeviant)
    (hsmall : WeldedDeviantSmallness pDeviant ε) :
    (1 - 2 * Real.sqrt ε) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ))
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (ehUniformAmp ℓ m) W := by
  have hbase := ehWeldedGoodPairProbPlus_ge_under_assumption2 P ainvssOf numP w bits numWin g N ℓ m d M
    accBits t hℓ hm hdlt W c hc pDeviant hA2
  have hmono : (1 - 2 * Real.sqrt ε) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ))
      ≤ (1 - pDeviant) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) :=
    mul_le_mul_of_nonneg_right (by linarith [hsmall.2]) (by positivity)
  linarith [hbase, hmono]

#verify_clean ehTwoRegMarginalProb_nonneg
#verify_clean ehWeldedGoodPairProbPlus_nonneg
#verify_clean ehWeldedGoodPairProbPlus_le_one
#verify_clean ehPlusLemma7Expr_lower
#verify_clean ehWeldedGoodPairProbPlus_branch_fibre_sum
#verify_clean ehUniformAmp_normalized
#verify_clean ehWeldedGoodPairProbPlus_ge_of_fibre
#verify_clean ehWeldedGoodPairProbPlus_ge_of_stability
#verify_clean WeldedGidneyAssumption2Plus.to_WeldedPlusFibreLower
#verify_clean ehWeldedGoodPairProbPlus_ge_under_assumption2
#verify_clean ehWeldedEkeraShortDLPSuccess_ge
#verify_clean WeldedDeviantSmallness.le_amgm
#verify_clean WeldedDeviantUpperBound.to_smallness
#verify_clean ehWeldedGoodPairProbPlus_ge_of_smallness

end FormalRV.CFS

#verify_clean FormalRV.CFS.WeldedGidneyAssumption2Plus
#verify_clean FormalRV.CFS.WeldedDeviantSmallness
#verify_clean FormalRV.CFS.WeldedDeviantUpperBound
