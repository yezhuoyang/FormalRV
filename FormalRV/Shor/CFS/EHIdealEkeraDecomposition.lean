/-
  FormalRV.Shor.CFS.EHIdealEkeraDecomposition — the Ekerå Lemma-1/Lemma-2 decomposition on the IDEAL
  direct-plus EH distribution (reviewer cont-77 architecture).

  After the cont-76 correction: the Ekerå distributional obligations belong on the IDEAL exact direct-plus EH
  Born distribution `ehCircuitMeasProbPlus` (the faithful EH/Gauss-sum law of `EHDirectPlusCircuitBorn` /
  `EHDirectPlusNoWrapReindex`), NOT on the actual truncated/masked welded marginal.  This file is the IDEAL
  analogue of `EHWeldedEkeraDecomposition` — same shape, but over `ehCircuitMeasProbPlus ℓ m d j k` (no
  truncation, no masking, no `P`/`W`/`accBits` parameters).  The ideal success is then transferred to the actual
  welded circuit by Gidney Assumption 2 at the final success-event level (see `EHWeldedAssumption2` /
  the A2 success transfer), NOT by claiming actual = ideal.

  ⚠ These are IDEAL-DISTRIBUTION results.  `IdealLemma1Plus`/`IdealLemma2Plus` are the Ekerå 2023 Lemma-1/Lemma-2
  obligations on the ideal distribution (still carried, discharged via the direct-plus EH / trigamma /
  balanced-lattice machinery — NOT here).  No truncated-marginal L1/L2, no short-DLP factorized detour, no
  outcome-dependent phase functions, no peak floor as `ekeraGoodFactor`.  No `sorry`/`admit`/`axiom`/`native_decide`.

  ⚠⚠ KNOWN SEMANTIC LIMITATION (cont-79 — the cont-78 "τ-good needs no refactor" audit was WRONG).
  `idealGoodMassPlus` sums over `EHGoodPairPlus` — the Ekerå–Håstad 1702.00249 good pair (`|c| ≤ 2^(m-2)`,
  τ-INDEPENDENT, giving the ≥1/8 AGGREGATE floor).  Its conditional `idealCondGoodPlus` is FIXED (≈ the QPE peak
  `4/π² ≈ 0.4`) and does NOT grow with `τ`.  But `EkeraDLPSuccess.condGood` (fed by `idealCondGoodPlus` in
  `idealPlusEkeraInstance`) is the Ekerå 2023 (arXiv:2309.01754) "τ-GOOD" conditional, for which
  `ekeraGoodFactor τ → 1` as `τ` grows.  Hence `IdealLemma1Plus.good_ratio : ekeraGoodFactor τ ≤ idealCondGoodPlus`
  is UNSATISFIABLE for large `τ` (numerically confirmed, `ekera_tau_good_mismatch_demo.py`) — the τ-amplification is
  NOT achievable with `EHGoodPairPlus`.  The faithful τ-good event (a τ-dependent widening region) is defined in
  arXiv:2309.01754, which is NOT in `Library/` (only 1702.00249 and 2505.15917 are), so it cannot be defined
  faithfully here yet.  All theorems below remain SOUND (conditional on their hypotheses); the caveat is that
  `IdealLemma1Plus` with a large-`τ` `ekeraGoodFactor` is a stronger hypothesis than `EHGoodPairPlus` supports.
  FIX OPTIONS: (a) parametrise the good predicate (abstract τ-good); (b) obtain 2309.01754 and define τ-good +
  `L^τ(j)`; (c) scope to the 1702.00249 ≥1/8 aggregate (fixed `1/8` factor, no τ-amplification — already proved).
-/
import FormalRV.Shor.CFS.EHDirectPlusCircuitBorn
import FormalRV.Shor.CFS.EkeraSuccess
import FormalRV.Shor.CFS.EkeraGoodFactorBound
import FormalRV.Shor.CFS.EHWeldedGoodPair
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open scoped BigOperators

/-! ## §1. The ideal direct-plus first-register marginals (over `ehCircuitMeasProbPlus`). -/

/-- **Ideal first-register marginal** `measProb j = ∑_k P(j,k)` on the exact direct-plus EH Born distribution. -/
noncomputable def idealFirstRegMarginalPlus (ℓ m d j : ℕ) : ℝ :=
  ∑ k : Fin (2 ^ ℓ), ehCircuitMeasProbPlus ℓ m d j k.val

/-- **Ideal good-pair mass at `j`** `goodMass j = ∑_{k : good} P(j,k)`. -/
noncomputable def idealGoodMassPlus (ℓ m d j : ℕ) : ℝ :=
  ∑ k : Fin (2 ^ ℓ), if EHGoodPairPlus ℓ m d j k.val then ehCircuitMeasProbPlus ℓ m d j k.val else 0

/-- **Ideal conditional good probability** (DIVISION-SAFE): `goodMass/measProb`, `0` at zero measure. -/
noncomputable def idealCondGoodPlus (ℓ m d j : ℕ) : ℝ :=
  if idealFirstRegMarginalPlus ℓ m d j = 0 then 0
  else idealGoodMassPlus ℓ m d j / idealFirstRegMarginalPlus ℓ m d j

/-- **Ideal success mass over the balanced set** `∑_{j ∈ balancedJ} goodMass j`. -/
noncomputable def idealPlusSuccessMass (ℓ m d : ℕ) (balancedJ : Finset ℕ) : ℝ :=
  ∑ j ∈ balancedJ, idealGoodMassPlus ℓ m d j

/-! ## §2. Nonnegativity, good-mass ≤ marginal, and the division-safe identity. -/

theorem idealFirstRegMarginalPlus_nonneg (ℓ m d j : ℕ) : 0 ≤ idealFirstRegMarginalPlus ℓ m d j :=
  Finset.sum_nonneg (fun _ _ => ehCircuitMeasProbPlus_nonneg _ _ _ _ _)

theorem idealGoodMassPlus_nonneg (ℓ m d j : ℕ) : 0 ≤ idealGoodMassPlus ℓ m d j := by
  refine Finset.sum_nonneg (fun k _ => ?_)
  split_ifs
  · exact ehCircuitMeasProbPlus_nonneg _ _ _ _ _
  · exact le_refl 0

theorem idealGoodMassPlus_le_measProb (ℓ m d j : ℕ) :
    idealGoodMassPlus ℓ m d j ≤ idealFirstRegMarginalPlus ℓ m d j := by
  unfold idealGoodMassPlus idealFirstRegMarginalPlus
  refine Finset.sum_le_sum (fun k _ => ?_)
  split_ifs
  · exact le_refl _
  · exact ehCircuitMeasProbPlus_nonneg _ _ _ _ _

/-- **★ THE DIVISION-SAFE IDENTITY.**  `measProb j · condGood j = goodMass j` for every `j`. -/
theorem idealMeasProb_mul_condGood (ℓ m d j : ℕ) :
    idealFirstRegMarginalPlus ℓ m d j * idealCondGoodPlus ℓ m d j = idealGoodMassPlus ℓ m d j := by
  unfold idealCondGoodPlus
  split_ifs with h
  · rw [mul_zero]
    have h1 := idealGoodMassPlus_nonneg ℓ m d j
    have h2 := idealGoodMassPlus_le_measProb ℓ m d j
    rw [h] at h2; linarith
  · rw [mul_comm, div_mul_cancel₀ _ h]

/-! ## §3. The Ekerå Lemma-1/Lemma-2 obligations ON THE IDEAL distribution + the constructed instance. -/

/-- **IDEAL Ekerå Lemma 1 (direct-plus).**  On the ideal EH Born distribution: every balanced `j` has positive
    first-register measure, and its conditional good probability meets the Ekerå good factor `ekeraGoodFactor τ`
    (Ekerå 2023 Lemma 1 via the trigamma good-fraction on the ideal distribution — carried, not discharged here). -/
structure IdealLemma1Plus (ℓ m d τ : ℕ) (balancedJ : Finset ℕ) : Prop where
  bal_pos : ∀ j ∈ balancedJ, idealFirstRegMarginalPlus ℓ m d j ≠ 0
  good_ratio : ∀ j ∈ balancedJ,
    ekeraGoodFactor τ ≤ idealGoodMassPlus ℓ m d j / idealFirstRegMarginalPlus ℓ m d j

/-- **IDEAL Ekerå Lemma 2 (direct-plus).**  On the ideal EH Born distribution: the first-register marginal mass
    on the balanced set is at least the Ekerå balanced factor `ekeraBalancedFactor Δ tE τ` (Ekerå 2023 Lemma 2 via
    the balanced-lattice geometry on the ideal distribution — carried, not discharged here). -/
structure IdealLemma2Plus (ℓ m d τ Δ tE : ℕ) (balancedJ : Finset ℕ) : Prop where
  balanced : ekeraBalancedFactor Δ tE τ ≤ ∑ j ∈ balancedJ, idealFirstRegMarginalPlus ℓ m d j

/-- **★★ THE IDEAL-DISTRIBUTION-DERIVED EKERÅ CONTRACT.**  An `EkeraDLPSuccess` whose `measProb`/`condGood` are
    the IDEAL direct-plus first-register marginal and conditional good probability — constructed from the ideal
    marginals + the two ideal obligations (`IdealLemma1Plus`, `IdealLemma2Plus`).  NOT an arbitrary `S`, NOT the
    welded marginal. -/
noncomputable def idealPlusEkeraInstance (ℓ m d τ Δ tE : ℕ) (balancedJ : Finset ℕ)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : IdealLemma1Plus ℓ m d τ balancedJ) (hL2 : IdealLemma2Plus ℓ m d τ Δ tE balancedJ) :
    EkeraDLPSuccess where
  ℓm := ℓ + m
  τ := τ
  Δ := Δ
  t := tE
  measProb := idealFirstRegMarginalPlus ℓ m d
  condGood := idealCondGoodPlus ℓ m d
  balancedJ := balancedJ
  measProb_nonneg := idealFirstRegMarginalPlus_nonneg ℓ m d
  balancedJ_sub := hbal_sub
  good_obl := fun j hj => by
    show ekeraGoodFactor τ ≤ idealCondGoodPlus ℓ m d j
    unfold idealCondGoodPlus
    rw [if_neg (hL1.bal_pos j hj)]
    exact hL1.good_ratio j hj
  balanced_obl := hL2.balanced

/-- The constructed ideal instance's `successProb` IS the ideal good-pair mass over the balanced outcomes. -/
theorem idealPlusEkeraInstance_successProb_eq (ℓ m d τ Δ tE : ℕ) (balancedJ : Finset ℕ)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : IdealLemma1Plus ℓ m d τ balancedJ) (hL2 : IdealLemma2Plus ℓ m d τ Δ tE balancedJ) :
    (idealPlusEkeraInstance ℓ m d τ Δ tE balancedJ hbal_sub hL1 hL2).successProb
      = idealPlusSuccessMass ℓ m d balancedJ := by
  unfold EkeraDLPSuccess.successProb idealPlusSuccessMass
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact idealMeasProb_mul_condGood ℓ m d j

/-! ## §4. The ideal decomposition theorem (Ekerå two-factor success on the ideal distribution). -/

/-- **★★★ IDEAL EKERÅ TWO-FACTOR SUCCESS (direct-plus).**  From the IDEAL Ekerå Lemma-1 and Lemma-2 obligations,
    the ideal success mass over the balanced set is at least `ekeraGoodFactor τ · ekeraBalancedFactor Δ tE τ` —
    the reusable `EkeraDLPSuccess.success_ge` on the ideal-distribution instance.  This is the ideal-side endpoint;
    Gidney A2 then transfers it to the actual welded circuit. -/
theorem idealPlusEkeraSuccess_ge_of_decomposition (ℓ m d τ Δ tE : ℕ) (balancedJ : Finset ℕ)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : IdealLemma1Plus ℓ m d τ balancedJ) (hL2 : IdealLemma2Plus ℓ m d τ Δ tE balancedJ) :
    ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ ≤ idealPlusSuccessMass ℓ m d balancedJ := by
  rw [← idealPlusEkeraInstance_successProb_eq ℓ m d τ Δ tE balancedJ hbal_sub hL1 hL2]
  exact (idealPlusEkeraInstance ℓ m d τ Δ tE balancedJ hbal_sub hL1 hL2).success_ge

/-! ## §5. Lemma-1 REDUCTION for the 1702.00249 EH-good pair (NOT Ekerå-2023 τ-good — cont-79/80).

    ⚠⚠ `badMassPlus` and `idealCondGoodPlus_ge_of_badMassBound` below are 1702.00249-good-pair (`EHGoodPairPlus`,
    τ-INDEPENDENT) HELPERS ONLY.  They do NOT discharge the Ekerå-2023 (2309.01754) Lemma 1: `EHGoodPairPlus` is
    NOT the τ-good event, so `ekeraGoodFactor τ ≤ idealCondGoodPlus` (via the bad-mass bound) is unsatisfiable for
    large τ (cont-79).  The FAITHFUL τ-good Lemma-1 lives in `EHIdealEkera2023.lean` (`IdealLemma1TauPlus` over
    `IdealTauGoodPairPlus`, threshold `2^{m+τ}`).  Do NOT use `idealCondGoodPlus_ge_of_badMassBound` to establish
    `ekeraGoodFactor` for the amplified endpoint. -/

/-- The ideal BAD-pair mass at `j`: `∑_{k : ¬good} P(j,k)` (the complement of `idealGoodMassPlus`). -/
noncomputable def badMassPlus (ℓ m d j : ℕ) : ℝ :=
  ∑ k : Fin (2 ^ ℓ), if EHGoodPairPlus ℓ m d j k.val then 0 else ehCircuitMeasProbPlus ℓ m d j k.val

/-- Good mass + bad mass = first-register marginal (partition of the `k`-sum). -/
theorem idealGoodMassPlus_add_badMassPlus (ℓ m d j : ℕ) :
    idealGoodMassPlus ℓ m d j + badMassPlus ℓ m d j = idealFirstRegMarginalPlus ℓ m d j := by
  unfold idealGoodMassPlus badMassPlus idealFirstRegMarginalPlus
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs <;> ring

/-- **★★★ LEMMA-1 REDUCTION (the ALGEBRAIC half is PROVED; only the Fourier bad-mass bound remains).**  GIVEN the
    single missing Ekerå-2023 Lemma-1 Fourier/Gauss-sum tail bound `badMassPlus j ≤ trigamma(2^τ)·marginal j`, the
    ideal conditional good probability meets the Ekerå good factor: `ekeraGoodFactor τ ≤ idealCondGoodPlus j`.  Proof
    = the PROVEN trigamma half `ekeraGoodFactor_le_clamped_trigamma` (`ekeraGoodFactor τ ≤ max 0 (1 − trigamma(2^τ))`)
    composed with `good + bad = marginal` and `condGood = good/marginal ≥ 1 − trigamma(2^τ)`.  This REDUCES
    `IdealLemma1Plus.good_ratio` to the ONE named Fourier bound `badMassPlus j ≤ trigamma(2^τ)·marginal j` (the
    remaining measurement-distribution content — the Gauss-sum tail over the `|c| > 2^(m-2)` complement, NOT in the
    repo yet).  NOT a wrapper: it discharges the entire algebraic part and names the exact missing identity. -/
theorem idealCondGoodPlus_ge_of_badMassBound (ℓ m d τ j : ℕ)
    (hne : idealFirstRegMarginalPlus ℓ m d j ≠ 0)
    (hbad : badMassPlus ℓ m d j
      ≤ FormalRV.CFS.Trigamma.trigamma ((2 : ℝ) ^ τ) * idealFirstRegMarginalPlus ℓ m d j) :
    ekeraGoodFactor τ ≤ idealCondGoodPlus ℓ m d j := by
  have hmpos : 0 < idealFirstRegMarginalPlus ℓ m d j :=
    lt_of_le_of_ne (idealFirstRegMarginalPlus_nonneg ℓ m d j) (Ne.symm hne)
  have hdecomp := idealGoodMassPlus_add_badMassPlus ℓ m d j
  have hcond : idealCondGoodPlus ℓ m d j
      = idealGoodMassPlus ℓ m d j / idealFirstRegMarginalPlus ℓ m d j := by
    unfold idealCondGoodPlus; rw [if_neg hne]
  have hcond_nonneg : 0 ≤ idealCondGoodPlus ℓ m d j := by
    rw [hcond]; exact div_nonneg (idealGoodMassPlus_nonneg ℓ m d j) (le_of_lt hmpos)
  have hcond_ge : 1 - FormalRV.CFS.Trigamma.trigamma ((2 : ℝ) ^ τ) ≤ idealCondGoodPlus ℓ m d j := by
    rw [hcond, le_div_iff₀ hmpos]; nlinarith [hdecomp, hbad]
  exact le_trans (ekeraGoodFactor_le_clamped_trigamma τ) (max_le hcond_nonneg hcond_ge)

#verify_clean idealFirstRegMarginalPlus_nonneg
#verify_clean idealGoodMassPlus_nonneg
#verify_clean idealGoodMassPlus_le_measProb
#verify_clean idealMeasProb_mul_condGood
#verify_clean idealPlusEkeraInstance_successProb_eq
#verify_clean idealPlusEkeraSuccess_ge_of_decomposition
#verify_clean idealGoodMassPlus_add_badMassPlus
#verify_clean idealCondGoodPlus_ge_of_badMassBound

end FormalRV.CFS
