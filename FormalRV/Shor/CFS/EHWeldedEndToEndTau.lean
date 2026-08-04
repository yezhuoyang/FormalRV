/-
  FormalRV.Shor.CFS.EHWeldedEndToEndTau — the cont-81 CANONICAL end-to-end on the FAITHFUL Ekerå-2023 τ-good model,
  with the ACTUAL (welded) success event ALSO the τ-good event (reviewer cont-81 P0 gate).

  cont-80 built the faithful IDEAL τ-good model but the A2 transfer / end-to-end still concluded over
  `∑ ehWeldedGoodMassPlus` — the OLD fixed-threshold `EHGoodPairPlus` on the welded side, reintroducing the cont-79
  event mismatch on the actual side.  This file fixes that: the welded success event is `ehWeldedTauGoodMassPlus`
  (the SAME τ-DEPENDENT `IdealTauGoodPairPlus`, threshold `2^{m+τ}`) on the ACTUAL welded marginal, so the τ-good
  event is τ-good on BOTH ideal and actual sides.  No `ehWeldedGoodMassPlus` in the canonical τ route.

  Anti-cheat: no actual = ideal, no `EHGoodPairPlus` as τ-good (neither side), no fake balanced set, no per-pair
  peak floor as `ekeraGoodFactor`.  The A2 success transfer is the ONE ideal→actual assumption; Lemma 1/2 carried.
  No `sorry`/`admit`/`axiom`/`native_decide`.  No resource counting.
-/
import FormalRV.Shor.CFS.EHIdealEkera2023
import FormalRV.Shor.CFS.EHIdealEkeraLemma1Tail
import FormalRV.Shor.CFS.EHIdealEkeraLemma2Card
import FormalRV.Shor.CFS.EHWeldedEkeraDecomposition
import FormalRV.Shor.CFS.EHWeldedAssumption2
import FormalRV.Shor.CFS.EkeraHastad
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open scoped BigOperators

/-! ## §1. The ACTUAL (welded) τ-good marginals — same τ-good event on the actual marginal. -/

/-- **Welded τ-good mass at `j`** `∑_{k : τ-good} weldedMarginal(j,k)` — the ACTUAL welded marginal restricted to
    the FAITHFUL τ-good event `IdealTauGoodPairPlus` (threshold `2^{m+τ}`), NOT the old `EHGoodPairPlus`. -/
noncomputable def ehWeldedTauGoodMassPlus (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W τ : ℕ) (j : ℕ) : ℝ :=
  ∑ k : Fin (2 ^ ℓ),
    if IdealTauGoodPairPlus ℓ m d τ j k.val then
      ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
        (gidney25Dim accBits w bits numWin numP) (ℓ + m) ℓ
        (ehWeldedUniformState P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W) j k.val
    else 0

/-- **Welded τ-good conditional probability** (division-safe). -/
noncomputable def ehWeldedTauCondGoodPlus (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W τ : ℕ) (j : ℕ) : ℝ :=
  if ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j = 0 then 0
  else ehWeldedTauGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W τ j
        / ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j

/-- **Welded τ-good success mass over the balanced set** — the ACTUAL welded τ-amplified success event. -/
noncomputable def ehWeldedTauSuccessMass (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W τ : ℕ) (balancedJ : Finset ℕ) : ℝ :=
  ∑ j ∈ balancedJ, ehWeldedTauGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W τ j

theorem ehWeldedTauGoodMassPlus_nonneg (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W τ : ℕ) (j : ℕ) :
    0 ≤ ehWeldedTauGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W τ j := by
  unfold ehWeldedTauGoodMassPlus
  refine Finset.sum_nonneg (fun k _ => ?_)
  split_ifs
  · exact ehTwoRegMarginalProb_nonneg _ _ _ _ _ _ _
  · exact le_refl 0

theorem ehWeldedTauGoodMassPlus_le_measProb (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W τ : ℕ) (j : ℕ) :
    ehWeldedTauGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W τ j
      ≤ ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j := by
  unfold ehWeldedTauGoodMassPlus ehWeldedFirstRegMarginalPlus
  refine Finset.sum_le_sum (fun k _ => ?_)
  split_ifs
  · exact le_refl _
  · exact ehTwoRegMarginalProb_nonneg _ _ _ _ _ _ _

/-- **★ Division-safe identity** `measProb · condGood = tauGoodMass` on the actual welded marginal. -/
theorem ehWeldedTauMeasProb_mul_condGood (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W τ : ℕ) (j : ℕ) :
    ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j
        * ehWeldedTauCondGoodPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W τ j
      = ehWeldedTauGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W τ j := by
  unfold ehWeldedTauCondGoodPlus
  split_ifs with h
  · rw [mul_zero]
    have h1 := ehWeldedTauGoodMassPlus_nonneg P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W τ j
    have h2 := ehWeldedTauGoodMassPlus_le_measProb P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W τ j
    rw [h] at h2; linarith
  · rw [mul_comm, div_mul_cancel₀ _ h]

/-! ## §2. CORRECTED A2 success transfer + canonical end-to-end — τ-good on BOTH sides. -/

/-- **★★★ Gidney A2 SUCCESS transfer, τ-good model (CORRECTED).**  The ACTUAL welded τ-good success mass
    `ehWeldedTauSuccessMass` (NOT the old `ehWeldedGoodMassPlus`) is at least `(1 − pDeviant)` times the ideal
    τ-good success mass.  The single ideal→actual bridge, now with the τ-good event on BOTH sides. -/
structure Gidney25A2SuccessTransferEHtau
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W τ : ℕ) (balancedJ : Finset ℕ) (pDeviant : ℝ) : Prop where
  hpd_nonneg : 0 ≤ pDeviant
  hpd_le_one : pDeviant ≤ 1
  transfer : (1 - pDeviant) * idealTauPlusSuccessMass ℓ m d τ balancedJ
    ≤ ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W τ balancedJ

/-- **★★★ CANONICAL END-TO-END on the FAITHFUL Ekerå-2023 τ-good model, τ-good on BOTH sides (cont-81).**  The
    ACTUAL welded τ-good success mass is at least the ideal Ekerå-2023 two-factor success
    `ekeraGoodFactor τ · ekeraBalancedFactor Δ tE τ` degraded by the A2 loss `(1−pDeviant)`, ∧ factor recovery.
    Both the ideal side (`IdealLemma1TauPlus`/`IdealLemma2BalancedPlus`) AND the actual conclusion
    (`ehWeldedTauSuccessMass`) use the τ-DEPENDENT `IdealTauGoodPairPlus` — NO `ehWeldedGoodMassPlus`. -/
theorem gidney25_welded_EH_end_to_end_via_ideal_tau
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ)
    (τ Δ tE : ℕ) (balancedJ : Finset ℕ) (pDeviant : ℝ) (p q : ℕ)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : IdealLemma1TauPlus ℓ m d τ balancedJ)
    (hL2 : IdealLemma2BalancedPlus ℓ m d τ Δ tE balancedJ)
    (hA2 : Gidney25A2SuccessTransferEHtau P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ balancedJ pDeviant)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((1 - pDeviant) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ)
        ≤ ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W τ balancedJ)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  refine ⟨?_, ekera_hastad_recovery p q d N hd hNpq hp hq⟩
  have hideal := idealTauPlusEkeraSuccess_ge_of_decomposition ℓ m d τ Δ tE balancedJ hbal_sub hL1 hL2
  have h01 : (0 : ℝ) ≤ 1 - pDeviant := by linarith [hA2.hpd_le_one]
  exact le_trans (mul_le_mul_of_nonneg_left hideal h01) hA2.transfer

/-- **★★★★ CANONICAL END-TO-END, IDEAL LEMMA 1 DISCHARGED (cont-84).**  Same conclusion as
    `gidney25_welded_EH_end_to_end_via_ideal_tau`, but `hL1` is NO LONGER carried — the τ-good Ekerå-2023
    Lemma 1 (`IdealLemma1TauPlus`) is PROVEN internally by `IdealLemma1TauPlus_closed` (Pillar A exact uniform
    marginal `1/2^{ℓ+m}` ∘ Pillar B trigamma tail), under the standard side conditions `1 ≤ ℓ`, `0 < d < 2^m`.
    The ONLY remaining ideal-side obligation is `hL2` (the t-balanced lattice measure); plus the A2 transfer and
    factoring data. -/
theorem gidney25_welded_EH_end_to_end_via_ideal_tau_L1closed
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ)
    (τ Δ tE : ℕ) (balancedJ : Finset ℕ) (pDeviant : ℝ) (p q : ℕ)
    (hℓ : 1 ≤ ℓ) (hd0 : 0 < d) (hdlt : d < 2 ^ m)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL2 : IdealLemma2BalancedPlus ℓ m d τ Δ tE balancedJ)
    (hA2 : Gidney25A2SuccessTransferEHtau P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ balancedJ pDeviant)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((1 - pDeviant) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ)
        ≤ ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W τ balancedJ)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) :=
  gidney25_welded_EH_end_to_end_via_ideal_tau P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ Δ tE
    balancedJ pDeviant p q hbal_sub (IdealLemma1TauPlus_closed ℓ m d τ balancedJ hℓ hd0 hdlt) hL2 hA2 hd hNpq hp hq

/-- **★★★★★ CANONICAL END-TO-END, IDEAL LEMMAS 1 AND 2 BOTH DISCHARGED (cont-85).**  Neither `hL1` nor `hL2` is
    carried: Lemma 1 via `IdealLemma1TauPlus_closed` (cont-84), Lemma 2 via `IdealLemma2BalancedPlus_of_card` on the
    REAL lattice-balanced set `idealBalancedJPlus ℓ m tE τ`.  The ONLY ideal-side residual is now the pure
    geometry-of-numbers CARDINALITY bound `IdealBalancedCardBound ℓ m τ Δ tE`
    (`ekeraBalancedFactor Δ tE τ · 2^{ℓ+m} ≤ |idealBalancedJPlus ℓ m tE τ|`) — NOT a probability wrapper.  Remaining:
    that cardinality bound + the A2 success transfer + factoring data.  Conclusion over `ehWeldedTauSuccessMass`. -/
theorem gidney25_welded_EH_end_to_end_via_ideal_tau_L1L2closed
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ)
    (τ Δ tE : ℕ) (pDeviant : ℝ) (p q : ℕ)
    (hℓ : 1 ≤ ℓ) (hd0 : 0 < d) (hdlt : d < 2 ^ m)
    (hcard : IdealBalancedCardBound ℓ m τ Δ tE)
    (hA2 : Gidney25A2SuccessTransferEHtau P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ
      (idealBalancedJPlus ℓ m tE τ) pDeviant)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((1 - pDeviant) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ)
        ≤ ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W τ
            (idealBalancedJPlus ℓ m tE τ))
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) :=
  gidney25_welded_EH_end_to_end_via_ideal_tau_L1closed P ainvssOf numP w bits numWin g N ℓ m d M accBits t W
    τ Δ tE (idealBalancedJPlus ℓ m tE τ) pDeviant p q hℓ hd0 hdlt (idealBalancedJPlus_subset ℓ m tE τ)
    (IdealLemma2BalancedPlus_of_card ℓ m d τ Δ tE hcard) hA2 hd hNpq hp hq

/-- **★★★★★★ CANONICAL END-TO-END, IDEAL LEMMAS 1 AND 2 BOTH FULLY PROVEN (cont-86).**  Neither `hL1`, `hL2`, NOR
    the cardinality bound `hcard` is carried: Lemma 1 via `IdealLemma1TauPlus_closed` (cont-84), Lemma 2 via
    `IdealLemma2BalancedPlus_closed` (cont-86) which discharges the geometry-of-numbers cardinality
    `IdealBalancedCardBound` at the PAPER constant `m ≤ ℓ+Δ` (tight per-`a` count `2B-g ≤ 2B`, union bound).  The ideal
    side is now FULLY internal; the ONLY remaining hypotheses are the paper side conditions `1≤ℓ, 0<d<2^m, tE+τ≤m,
    m≤ℓ+Δ`, the A2 success transfer, and the factoring data.  Conclusion over `ehWeldedTauSuccessMass`. -/
theorem gidney25_welded_EH_end_to_end_via_ideal_tau_L1L2Lclosed
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ)
    (τ Δ tE : ℕ) (pDeviant : ℝ) (p q : ℕ)
    (hℓ : 1 ≤ ℓ) (hd0 : 0 < d) (hdlt : d < 2 ^ m) (hτtE : tE + τ ≤ m) (hmld : m ≤ ℓ + Δ)
    (hA2 : Gidney25A2SuccessTransferEHtau P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ
      (idealBalancedJPlus ℓ m tE τ) pDeviant)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((1 - pDeviant) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ)
        ≤ ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W τ
            (idealBalancedJPlus ℓ m tE τ))
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) :=
  gidney25_welded_EH_end_to_end_via_ideal_tau_L1closed P ainvssOf numP w bits numWin g N ℓ m d M accBits t W
    τ Δ tE (idealBalancedJPlus ℓ m tE τ) pDeviant p q hℓ hd0 hdlt (idealBalancedJPlus_subset ℓ m tE τ)
    (IdealLemma2BalancedPlus_closed ℓ m d τ Δ tE hℓ hτtE hmld) hA2 hd hNpq hp hq

/-! ## §3. Concrete-balanced-set corollary — specialize to the REAL lattice-balanced set `idealBalancedJPlus`. -/

/-- **★ Canonical τ end-to-end SPECIALIZED to the concrete Ekerå t-balanced set `idealBalancedJPlus ℓ m tE τ`**
    (Def 3), discharging `hbal_sub` via `idealBalancedJPlus_subset`.  No free `balancedJ`. -/
theorem gidney25_welded_EH_end_to_end_via_ideal_tau_concrete
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ)
    (τ Δ tE : ℕ) (pDeviant : ℝ) (p q : ℕ)
    (hL1 : IdealLemma1TauPlus ℓ m d τ (idealBalancedJPlus ℓ m tE τ))
    (hL2 : IdealLemma2BalancedPlus ℓ m d τ Δ tE (idealBalancedJPlus ℓ m tE τ))
    (hA2 : Gidney25A2SuccessTransferEHtau P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ
      (idealBalancedJPlus ℓ m tE τ) pDeviant)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((1 - pDeviant) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ)
        ≤ ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W τ
            (idealBalancedJPlus ℓ m tE τ))
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) :=
  gidney25_welded_EH_end_to_end_via_ideal_tau P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ Δ tE
    (idealBalancedJPlus ℓ m tE τ) pDeviant p q (idealBalancedJPlus_subset ℓ m tE τ) hL1 hL2 hA2 hd hNpq hp hq

/-! ## §4. PAPER-SHAPED A2 for the τ route (`pDeviant ≤ maskProp + ε/maskProp`) + optimized `2√ε` + guards. -/

/-- **★★★ PAPER-SHAPED A2 SUCCESS transfer, τ route.**  As `Gidney25A2SuccessTransferEHtau`, with the literal
    paper shot-failure bound `pDeviant ≤ maskProp + ε/maskProp` (Gidney main.tex l.808). -/
structure Gidney25PaperA2SuccessTransferEHtau
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W τ : ℕ) (balancedJ : Finset ℕ)
    (pDeviant maskProp ε : ℝ) : Prop where
  hpd_nonneg : 0 ≤ pDeviant
  hpd_le_one : pDeviant ≤ 1
  hpd_paper : pDeviant ≤ maskProp + ε / maskProp
  transfer : (1 - pDeviant) * idealTauPlusSuccessMass ℓ m d τ balancedJ
    ≤ ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W τ balancedJ

/-- The literal-paper τ success transfer forgets `hpd_paper` to give the plain `Gidney25A2SuccessTransferEHtau`. -/
theorem Gidney25PaperA2SuccessTransferEHtau.to_success_transfer
    {P : ℕ → ℕ} {ainvssOf : ℕ → ℕ → ℕ → ℕ}
    {numP w bits numWin g N ℓ m d M accBits t : ℕ} {W τ : ℕ} {balancedJ : Finset ℕ}
    {pDeviant maskProp ε : ℝ}
    (hpaper : Gidney25PaperA2SuccessTransferEHtau P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ
      balancedJ pDeviant maskProp ε) :
    Gidney25A2SuccessTransferEHtau P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ balancedJ pDeviant where
  hpd_nonneg := hpaper.hpd_nonneg
  hpd_le_one := hpaper.hpd_le_one
  transfer := hpaper.transfer

/-- **★★★ τ END-TO-END with the LITERAL paper A2 shape.**  `(1 − (maskProp + ε/maskProp))·(ekeraGoodFactor τ ·
    ekeraBalancedFactor Δ tE τ) ≤ actual welded τ-good success mass`, ∧ factor recovery. -/
theorem gidney25_welded_EH_end_to_end_via_ideal_tau_paper
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ)
    (τ Δ tE : ℕ) (balancedJ : Finset ℕ) (pDeviant maskProp ε : ℝ) (p q : ℕ)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : IdealLemma1TauPlus ℓ m d τ balancedJ)
    (hL2 : IdealLemma2BalancedPlus ℓ m d τ Δ tE balancedJ)
    (hA2 : Gidney25PaperA2SuccessTransferEHtau P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ
      balancedJ pDeviant maskProp ε)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((1 - (maskProp + ε / maskProp)) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ)
        ≤ ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W τ balancedJ)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  refine ⟨?_, ekera_hastad_recovery p q d N hd hNpq hp hq⟩
  have hmain := (gidney25_welded_EH_end_to_end_via_ideal_tau P ainvssOf numP w bits numWin g N ℓ m d M accBits t
    W τ Δ tE balancedJ pDeviant p q hbal_sub hL1 hL2 hA2.to_success_transfer hd hNpq hp hq).1
  have hX : (0 : ℝ) ≤ ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ :=
    mul_nonneg (ekeraGoodFactor_nonneg τ) (ekeraBalancedFactor_nonneg Δ tE τ)
  have hle : 1 - (maskProp + ε / maskProp) ≤ 1 - pDeviant := by linarith [hA2.hpd_paper]
  exact le_trans (mul_le_mul_of_nonneg_right hle hX) hmain

/-- **★ OPTIMIZED `2√ε` version.**  At `maskProp = √ε`, `maskProp + ε/maskProp = 2√ε` (`paperDeviant_opt`). -/
theorem gidney25_welded_EH_end_to_end_via_ideal_tau_paper_opt
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ)
    (τ Δ tE : ℕ) (balancedJ : Finset ℕ) (pDeviant ε : ℝ) (p q : ℕ) (hε : 0 ≤ ε)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : IdealLemma1TauPlus ℓ m d τ balancedJ)
    (hL2 : IdealLemma2BalancedPlus ℓ m d τ Δ tE balancedJ)
    (hA2 : Gidney25PaperA2SuccessTransferEHtau P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ
      balancedJ pDeviant (Real.sqrt ε) ε)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((1 - 2 * Real.sqrt ε) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ)
        ≤ ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W τ balancedJ)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  have h := gidney25_welded_EH_end_to_end_via_ideal_tau_paper P ainvssOf numP w bits numWin g N ℓ m d M accBits t
    W τ Δ tE balancedJ pDeviant (Real.sqrt ε) ε p q hbal_sub hL1 hL2 hA2 hd hNpq hp hq
  rwa [paperDeviant_opt ε hε] at h

/-- **★ Non-vacuity guard (τ route).**  Under `2√ε ≤ 1`, the degraded τ success floor is NONNEGATIVE and
    lower-bounds the actual welded τ-good success mass. -/
theorem gidney25_welded_EH_end_to_end_via_ideal_tau_paper_opt_nontrivial
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ)
    (τ Δ tE : ℕ) (balancedJ : Finset ℕ) (pDeviant ε : ℝ) (p q : ℕ)
    (hε : 0 ≤ ε) (hεle : 2 * Real.sqrt ε ≤ 1)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : IdealLemma1TauPlus ℓ m d τ balancedJ)
    (hL2 : IdealLemma2BalancedPlus ℓ m d τ Δ tE balancedJ)
    (hA2 : Gidney25PaperA2SuccessTransferEHtau P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ
      balancedJ pDeviant (Real.sqrt ε) ε)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (0 ≤ (1 - 2 * Real.sqrt ε) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ))
      ∧ ((1 - 2 * Real.sqrt ε) * (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ)
          ≤ ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W τ balancedJ)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  have h := gidney25_welded_EH_end_to_end_via_ideal_tau_paper_opt P ainvssOf numP w bits numWin g N ℓ m d M accBits t
    W τ Δ tE balancedJ pDeviant ε p q hε hbal_sub hL1 hL2 hA2 hd hNpq hp hq
  refine ⟨?_, h.1, h.2⟩
  exact mul_nonneg (by linarith [hεle])
    (mul_nonneg (ekeraGoodFactor_nonneg τ) (ekeraBalancedFactor_nonneg Δ tE τ))

#verify_clean ehWeldedTauGoodMassPlus_nonneg
#verify_clean ehWeldedTauGoodMassPlus_le_measProb
#verify_clean ehWeldedTauMeasProb_mul_condGood
#verify_clean gidney25_welded_EH_end_to_end_via_ideal_tau
#verify_clean gidney25_welded_EH_end_to_end_via_ideal_tau_L1closed
#verify_clean gidney25_welded_EH_end_to_end_via_ideal_tau_L1L2closed
#verify_clean gidney25_welded_EH_end_to_end_via_ideal_tau_L1L2Lclosed
#verify_clean gidney25_welded_EH_end_to_end_via_ideal_tau_concrete
#verify_clean Gidney25PaperA2SuccessTransferEHtau.to_success_transfer
#verify_clean gidney25_welded_EH_end_to_end_via_ideal_tau_paper
#verify_clean gidney25_welded_EH_end_to_end_via_ideal_tau_paper_opt
#verify_clean gidney25_welded_EH_end_to_end_via_ideal_tau_paper_opt_nontrivial

end FormalRV.CFS

#verify_clean FormalRV.CFS.Gidney25PaperA2SuccessTransferEHtau
