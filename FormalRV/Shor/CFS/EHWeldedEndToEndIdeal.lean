/-
  FormalRV.Shor.CFS.EHWeldedEndToEndIdeal — the cont-77 IDEAL-route end-to-end: Ekerå Lemma-1/2 on the IDEAL
  direct-plus EH distribution, then a Gidney-A2 SUCCESS-EVENT transfer to the actual welded truncated circuit.

  This SUPERSEDES `gidney25_welded_EH_end_to_end_under_Assumption2` (which carried `WeldedLemma1Plus`/
  `WeldedLemma2Plus` on the actual truncated/masked welded marginal — the wrong long-term shape per cont-76/77).
  Here the Ekerå distributional obligations (`IdealLemma1Plus`/`IdealLemma2Plus`) live on the IDEAL exact
  distribution `ehCircuitMeasProbPlus` (where the faithful direct-plus EH / Gauss-sum law lives), the ideal
  two-factor success is `idealPlusEkeraSuccess_ge_of_decomposition`, and Gidney Assumption 2 transfers that
  success to the actual welded circuit at the FINAL SUCCESS-EVENT level (`Gidney25A2SuccessTransferEH`), NOT at
  the all-good-pair level and NOT by claiming actual = ideal.

  ⚠ Anti-cheat: no actual = ideal, no short-DLP factorized detour, no per-pair peak floor as `ekeraGoodFactor`,
  no truncated-marginal L1/L2.  The A2 success transfer is the ONE named assumption bridging ideal → actual
  (the Step-2-fork gap, genuinely assumed).  No `sorry`/`admit`/`axiom`/`native_decide`.  No resource counting.

  ⚠⚠ SUPERSEDED FOR EKERÅ-2023 AMPLIFICATION (cont-80).  `gidney25_welded_EH_end_to_end_via_ideal` / `_paper` /
  `_paper_opt` here use `IdealLemma1Plus`, whose good event is `EHGoodPairPlus` (1702.00249, τ-INDEPENDENT).  cont-79
  showed that with `ekeraGoodFactor τ → 1` this Lemma-1 hypothesis is UNSATISFIABLE for large τ (the amplification is
  unreachable).  These theorems remain SOUND CONDITIONAL PLUMBING, but the CANONICAL amplified endpoint is now
  `EHWeldedEndToEndTau.gidney25_welded_EH_end_to_end_via_ideal_tau` (FAITHFUL Ekerå-2023 τ-good, `EHIdealEkera2023`).
  For the fully-sound τ-free route, use the 1702.00249 `≥1/8` aggregate (`ehGroupPlusGoodPairProbBornAll_ge_eighth`).
-/
import FormalRV.Shor.CFS.EHIdealEkeraDecomposition
import FormalRV.Shor.CFS.EHWeldedEkeraDecomposition
import FormalRV.Shor.CFS.EHWeldedAssumption2
import FormalRV.Shor.CFS.EkeraHastad
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open scoped BigOperators

/-- **★★★ Gidney Assumption 2 — the SUCCESS-EVENT transfer (direct-plus EH).**  The masked-measurement-stability
    transfer at the FINAL Ekerå success event (not the all-good-pair event): the actual welded good-mass on the
    balanced set is at least `(1 − pDeviant)` times the IDEAL success mass `idealPlusSuccessMass`.  `pDeviant ∈ [0,1]`
    is the paper's shot-failure rate.  This is the one named assumption bridging the ideal distribution to the
    actual truncated/masked welded circuit (the exact-vs-truncated gap the Step-2 fork shows is genuinely assumed). -/
structure Gidney25A2SuccessTransferEH
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ) (balancedJ : Finset ℕ) (pDeviant : ℝ) : Prop where
  /-- The shot-failure rate is a genuine probability. -/
  hpd_nonneg : 0 ≤ pDeviant
  hpd_le_one : pDeviant ≤ 1
  /-- Paper Assumption 2 at the success-event level: `(1−pDeviant)·idealSuccessMass ≤ actualWeldedSuccessMass`. -/
  transfer : (1 - pDeviant) * idealPlusSuccessMass ℓ m d balancedJ
    ≤ ∑ j ∈ balancedJ,
        ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W j

/-- **★★★ END-TO-END via the IDEAL Ekerå lemmas + A2 SUCCESS transfer (cont-77 canonical).**  On the actual
    welded syntactic circuit `ehPeriodFindingCircuitBR` / `selectTruncEHModexpOf`, under the IDEAL Ekerå Lemma-1
    (`hL1`) and Lemma-2 (`hL2`) — proved on the IDEAL direct-plus EH distribution, NOT the truncated marginal —
    and the Gidney-A2 success-event transfer (`hA2`), plus the Ekerå–Håstad factoring data, BOTH hold:
    (1) the actual welded good-mass on the balanced set is at least the ideal Ekerå two-factor success
        `ekeraGoodFactor τ · ekeraBalancedFactor Δ tE τ` degraded by the A2 loss `(1−pDeviant)`;
    (2) the factors are recovered (`ekera_hastad_recovery`, deterministic from `d`).
    NO actual `WeldedLemma1Plus`/`WeldedLemma2Plus`; the distributional obligations are on the IDEAL distribution
    and the ideal→actual bridge is the single A2 success transfer. -/
theorem gidney25_welded_EH_end_to_end_via_ideal
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ)
    (τ Δ tE : ℕ) (balancedJ : Finset ℕ) (pDeviant : ℝ) (p q : ℕ)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : IdealLemma1Plus ℓ m d τ balancedJ)
    (hL2 : IdealLemma2Plus ℓ m d τ Δ tE balancedJ)
    (hA2 : Gidney25A2SuccessTransferEH P ainvssOf numP w bits numWin g N ℓ m d M accBits t W balancedJ pDeviant)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((1 - pDeviant) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ)
        ≤ ∑ j ∈ balancedJ,
            ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W j)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  refine ⟨?_, ekera_hastad_recovery p q d N hd hNpq hp hq⟩
  have hideal := idealPlusEkeraSuccess_ge_of_decomposition ℓ m d τ Δ tE balancedJ hbal_sub hL1 hL2
  have h01 : (0 : ℝ) ≤ 1 - pDeviant := by linarith [hA2.hpd_le_one]
  have hmul : (1 - pDeviant) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ)
      ≤ (1 - pDeviant) * idealPlusSuccessMass ℓ m d balancedJ :=
    mul_le_mul_of_nonneg_left hideal h01
  exact le_trans hmul hA2.transfer

/-! ## §2. PAPER-SHAPED A2 success transfer (literal `pDeviant ≤ maskProp + ε/maskProp`) + optimized `2√ε`. -/

/-- **★★★ PAPER-SHAPED A2 SUCCESS transfer.**  As `Gidney25A2SuccessTransferEH`, but with the shot-failure rate
    bounded by the LITERAL paper form `pDeviant ≤ maskProp + ε/maskProp` (Gidney main.tex l.808), optimized to
    `2√ε` at `maskProp=√ε` via `paperDeviant_opt`. -/
structure Gidney25PaperA2SuccessTransferEH
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ) (balancedJ : Finset ℕ)
    (pDeviant maskProp ε : ℝ) : Prop where
  hpd_nonneg : 0 ≤ pDeviant
  hpd_le_one : pDeviant ≤ 1
  /-- Paper l.808: the LITERAL two-error sum `pDeviant ≤ maskProp + ε/maskProp`. -/
  hpd_paper : pDeviant ≤ maskProp + ε / maskProp
  transfer : (1 - pDeviant) * idealPlusSuccessMass ℓ m d balancedJ
    ≤ ∑ j ∈ balancedJ,
        ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W j

/-- The literal-paper success transfer forgets `hpd_paper` to give the plain `Gidney25A2SuccessTransferEH`. -/
theorem Gidney25PaperA2SuccessTransferEH.to_success_transfer
    {P : ℕ → ℕ} {ainvssOf : ℕ → ℕ → ℕ → ℕ}
    {numP w bits numWin g N ℓ m d M accBits t : ℕ} {W : ℕ} {balancedJ : Finset ℕ}
    {pDeviant maskProp ε : ℝ}
    (hpaper : Gidney25PaperA2SuccessTransferEH P ainvssOf numP w bits numWin g N ℓ m d M accBits t W
      balancedJ pDeviant maskProp ε) :
    Gidney25A2SuccessTransferEH P ainvssOf numP w bits numWin g N ℓ m d M accBits t W balancedJ pDeviant where
  hpd_nonneg := hpaper.hpd_nonneg
  hpd_le_one := hpaper.hpd_le_one
  transfer := hpaper.transfer

/-- **★★★ END-TO-END with the LITERAL paper A2 shape.**  The actual welded balanced good-mass is at least
    `(1 − (maskProp + ε/maskProp))·(ekeraGoodFactor τ · ekeraBalancedFactor Δ tE τ)` (the ideal Ekerå success
    degraded by the paper's literal shot-failure bound), ∧ factor recovery. -/
theorem gidney25_welded_EH_end_to_end_via_ideal_paper
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ)
    (τ Δ tE : ℕ) (balancedJ : Finset ℕ) (pDeviant maskProp ε : ℝ) (p q : ℕ)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : IdealLemma1Plus ℓ m d τ balancedJ)
    (hL2 : IdealLemma2Plus ℓ m d τ Δ tE balancedJ)
    (hA2 : Gidney25PaperA2SuccessTransferEH P ainvssOf numP w bits numWin g N ℓ m d M accBits t W
      balancedJ pDeviant maskProp ε)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((1 - (maskProp + ε / maskProp)) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ)
        ≤ ∑ j ∈ balancedJ,
            ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W j)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  refine ⟨?_, ekera_hastad_recovery p q d N hd hNpq hp hq⟩
  have hmain := (gidney25_welded_EH_end_to_end_via_ideal P ainvssOf numP w bits numWin g N ℓ m d M accBits t W
    τ Δ tE balancedJ pDeviant p q hbal_sub hL1 hL2 hA2.to_success_transfer hd hNpq hp hq).1
  have hX : (0 : ℝ) ≤ ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ :=
    mul_nonneg (ekeraGoodFactor_nonneg τ) (ekeraBalancedFactor_nonneg Δ tE τ)
  have hle : 1 - (maskProp + ε / maskProp) ≤ 1 - pDeviant := by linarith [hA2.hpd_paper]
  have hmul := mul_le_mul_of_nonneg_right hle hX
  linarith [hmul, hmain]

/-- **★ OPTIMIZED `2√ε` version.**  At `maskProp = √ε` the paper's `maskProp + ε/maskProp` optimizes to `2√ε`
    (`paperDeviant_opt`), so the degradation becomes the paper's headline `1 − 2√ε`. -/
theorem gidney25_welded_EH_end_to_end_via_ideal_paper_opt
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ)
    (τ Δ tE : ℕ) (balancedJ : Finset ℕ) (pDeviant ε : ℝ) (p q : ℕ) (hε : 0 ≤ ε)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : IdealLemma1Plus ℓ m d τ balancedJ)
    (hL2 : IdealLemma2Plus ℓ m d τ Δ tE balancedJ)
    (hA2 : Gidney25PaperA2SuccessTransferEH P ainvssOf numP w bits numWin g N ℓ m d M accBits t W
      balancedJ pDeviant (Real.sqrt ε) ε)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((1 - 2 * Real.sqrt ε) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ)
        ≤ ∑ j ∈ balancedJ,
            ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W j)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  have h := gidney25_welded_EH_end_to_end_via_ideal_paper P ainvssOf numP w bits numWin g N ℓ m d M accBits t W
    τ Δ tE balancedJ pDeviant (Real.sqrt ε) ε p q hbal_sub hL1 hL2 hA2 hd hNpq hp hq
  rwa [paperDeviant_opt ε hε] at h

/-! ## §3. NON-VACUITY GUARDS: the degraded success floor is NONNEGATIVE in the meaningful regime. -/

/-- **★ Non-vacuity guard (optimized).**  Under `2√ε ≤ 1` (the meaningful regime), the degraded success floor
    `(1 − 2√ε)·(ekeraGoodFactor τ · ekeraBalancedFactor Δ tE τ)` is NONNEGATIVE and lower-bounds the actual welded
    balanced good-mass — a genuine (not negative/vacuous) success floor. -/
theorem gidney25_welded_EH_end_to_end_via_ideal_paper_opt_nontrivial
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ)
    (τ Δ tE : ℕ) (balancedJ : Finset ℕ) (pDeviant ε : ℝ) (p q : ℕ)
    (hε : 0 ≤ ε) (hεle : 2 * Real.sqrt ε ≤ 1)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : IdealLemma1Plus ℓ m d τ balancedJ)
    (hL2 : IdealLemma2Plus ℓ m d τ Δ tE balancedJ)
    (hA2 : Gidney25PaperA2SuccessTransferEH P ainvssOf numP w bits numWin g N ℓ m d M accBits t W
      balancedJ pDeviant (Real.sqrt ε) ε)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (0 ≤ (1 - 2 * Real.sqrt ε) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ))
      ∧ ((1 - 2 * Real.sqrt ε) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ)
          ≤ ∑ j ∈ balancedJ,
              ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W j)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  have h := gidney25_welded_EH_end_to_end_via_ideal_paper_opt P ainvssOf numP w bits numWin g N ℓ m d M accBits t
    W τ Δ tE balancedJ pDeviant ε p q hε hbal_sub hL1 hL2 hA2 hd hNpq hp hq
  refine ⟨?_, h.1, h.2⟩
  have hX : (0 : ℝ) ≤ ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ :=
    mul_nonneg (ekeraGoodFactor_nonneg τ) (ekeraBalancedFactor_nonneg Δ tE τ)
  exact mul_nonneg (by linarith [hεle]) hX

/-- **★ Non-vacuity guard (literal paper form).**  Under `maskProp + ε/maskProp ≤ 1`, the degraded floor
    `(1 − (maskProp + ε/maskProp))·(ekeraGoodFactor·ekeraBalancedFactor)` is NONNEGATIVE and lower-bounds the actual
    welded balanced good-mass. -/
theorem gidney25_welded_EH_end_to_end_via_ideal_paper_nontrivial
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ)
    (τ Δ tE : ℕ) (balancedJ : Finset ℕ) (pDeviant maskProp ε : ℝ) (p q : ℕ)
    (hle1 : maskProp + ε / maskProp ≤ 1)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : IdealLemma1Plus ℓ m d τ balancedJ)
    (hL2 : IdealLemma2Plus ℓ m d τ Δ tE balancedJ)
    (hA2 : Gidney25PaperA2SuccessTransferEH P ainvssOf numP w bits numWin g N ℓ m d M accBits t W
      balancedJ pDeviant maskProp ε)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (0 ≤ (1 - (maskProp + ε / maskProp)) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ))
      ∧ ((1 - (maskProp + ε / maskProp)) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ)
          ≤ ∑ j ∈ balancedJ,
              ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W j)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  have h := gidney25_welded_EH_end_to_end_via_ideal_paper P ainvssOf numP w bits numWin g N ℓ m d M accBits t
    W τ Δ tE balancedJ pDeviant maskProp ε p q hbal_sub hL1 hL2 hA2 hd hNpq hp hq
  refine ⟨?_, h.1, h.2⟩
  have hX : (0 : ℝ) ≤ ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ :=
    mul_nonneg (ekeraGoodFactor_nonneg τ) (ekeraBalancedFactor_nonneg Δ tE τ)
  exact mul_nonneg (by linarith [hle1]) hX

#verify_clean gidney25_welded_EH_end_to_end_via_ideal
#verify_clean Gidney25PaperA2SuccessTransferEH.to_success_transfer
#verify_clean gidney25_welded_EH_end_to_end_via_ideal_paper
#verify_clean gidney25_welded_EH_end_to_end_via_ideal_paper_opt
#verify_clean gidney25_welded_EH_end_to_end_via_ideal_paper_opt_nontrivial
#verify_clean gidney25_welded_EH_end_to_end_via_ideal_paper_nontrivial

end FormalRV.CFS

#verify_clean FormalRV.CFS.Gidney25PaperA2SuccessTransferEH
