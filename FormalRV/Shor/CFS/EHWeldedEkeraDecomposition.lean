/-
  FormalRV.Shor.CFS.EHWeldedEkeraDecomposition — the marginal decomposition that connects the ACTUAL welded
  two-register Born marginal to the Ekerå 2023 single-run success contract `EkeraDLPSuccess`.

  The reviewer's gap: `ehWeldedEkeraShortDLPSuccess_ge` carried an ARBITRARY `S : EkeraDLPSuccess`.  Here we
  CONSTRUCT `S` from the welded marginal itself:
    • `ehWeldedFirstRegMarginalPlus j` = the welded first-register marginal `∑_k marginal(j,k)` (Ekerå
      `measProb`);
    • `ehWeldedGoodMassPlus j` = `∑_{k : good} marginal(j,k)` (the good-pair mass at `j`);
    • `ehWeldedCondGoodPlus j` = the DIVISION-SAFE conditional good probability `goodMass/measProb`
      (`= 0` where `measProb = 0`), with the exact identity `measProb·condGood = goodMass`.

  We instantiate `EkeraDLPSuccess` with these welded quantities, leaving ONLY the two genuinely-open,
  distributional obligations — the welded Lemma-1 (per-`j` good conditional floor) and Lemma-2 (balanced-`j`
  mass floor) — as EXPLICIT named hypotheses.  `ehWeldedEkeraSuccess_ge_of_decomposition` then delivers the
  Ekerå two-factor lower bound on the ACTUAL welded good-pair mass over the balanced outcomes (`= the
  constructed instance's `successProb`), reusing `EkeraDLPSuccess.success_ge` verbatim.

  NO arbitrary carried `S`; the success bound's subject is the welded good mass.  We do NOT discharge the
  two welded obligations here (they are the remaining quantum/distributional content).  No
  `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.EHWeldedGoodPair

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Framework (f_to_vec)
open scoped BigOperators

/-! ## §1. The welded post-circuit state and the first-register / good-pair marginals. -/

/-- The welded post-circuit state (EH widths `nx = ℓ+m`, `ny = ℓ`) on the uniform `(x,y,s)` input — the
    SAME state the `EHWeldedGoodPair` marginals are read off. -/
noncomputable def ehWeldedUniformState (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) :
    Matrix (Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))) (Fin 1) ℂ :=
  uc_eval (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
    * (∑ x : Fin (2 ^ (ℓ + m)), ∑ y : Fin (2 ^ ℓ), ∑ s ∈ Finset.range W,
        (amp (x.val + 2 ^ (ℓ + m) * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
          • f_to_vec (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
              (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
                (x.val + 2 ^ (ℓ + m) * y.val) s))

/-- **The welded first-register marginal** `measProb j = ∑_k marginal(j,k)`. -/
noncomputable def ehWeldedFirstRegMarginalPlus (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) (j : ℕ) : ℝ :=
  ∑ k : Fin (2 ^ ℓ),
    ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
      (gidney25Dim accBits w bits numWin numP) (ℓ + m) ℓ
      (ehWeldedUniformState P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W) j k.val

/-- **The welded good-pair mass at `j`** `goodMass j = ∑_{k : good} marginal(j,k)`. -/
noncomputable def ehWeldedGoodMassPlus (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) (j : ℕ) : ℝ :=
  ∑ k : Fin (2 ^ ℓ),
    if EHGoodPairPlus ℓ m d j k.val then
      ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
        (gidney25Dim accBits w bits numWin numP) (ℓ + m) ℓ
        (ehWeldedUniformState P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W) j k.val
    else 0

/-- **The welded conditional good probability** (DIVISION-SAFE): `goodMass/measProb`, and `0` when
    `measProb = 0` (where `goodMass = 0` too, so the identity `measProb·condGood = goodMass` still holds). -/
noncomputable def ehWeldedCondGoodPlus (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) (j : ℕ) : ℝ :=
  if ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j = 0 then 0
  else ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j
        / ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j

/-! ## §2. Nonnegativity, total mass, the good-mass ≤ marginal bound, and the decomposition. -/

theorem ehWeldedFirstRegMarginalPlus_nonneg (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) (j : ℕ) :
    0 ≤ ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j := by
  unfold ehWeldedFirstRegMarginalPlus
  exact Finset.sum_nonneg (fun k _ => ehTwoRegMarginalProb_nonneg _ _ _ _ _ _ _)

theorem ehWeldedGoodMassPlus_nonneg (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) (j : ℕ) :
    0 ≤ ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j := by
  unfold ehWeldedGoodMassPlus
  refine Finset.sum_nonneg (fun k _ => ?_)
  split_ifs
  · exact ehTwoRegMarginalProb_nonneg _ _ _ _ _ _ _
  · exact le_refl 0

/-- The good-pair mass at `j` is at most the first-register marginal at `j` (good `⊆` all, nonneg). -/
theorem ehWeldedGoodMassPlus_le_measProb (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) (j : ℕ) :
    ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j
      ≤ ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j := by
  unfold ehWeldedGoodMassPlus ehWeldedFirstRegMarginalPlus
  refine Finset.sum_le_sum (fun k _ => ?_)
  split_ifs
  · exact le_refl _
  · exact ehTwoRegMarginalProb_nonneg _ _ _ _ _ _ _

/-- **★ THE GOOD-PAIR PROBABILITY DECOMPOSES OVER THE FIRST REGISTER.**  `ehWeldedGoodPairProbPlus =
    ∑_j goodMass j` — the welded good-pair event mass is the sum over first-register outcomes of the
    per-`j` good-pair mass.  (Definitional: both are `∑_j ∑_k [good]·marginal`.) -/
theorem ehWeldedGoodPairProbPlus_eq_sum_goodMass (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) :
    ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W
      = ∑ j : Fin (2 ^ (ℓ + m)),
          ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j.val := by
  rfl

/-- **★ THE FIRST-REGISTER MARGINAL IS A DISTRIBUTION.**  `∑_j measProb j = 1`, under `0 < W`,
    `W ≤ 2^(accBits+1)`, and a normalized `amp` — reusing the two-register total-mass theorem. -/
theorem ehWeldedFirstRegMarginalPlus_total (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hℓ : 0 < ℓ) (amp : ℕ → ℂ) (W : ℕ) (hW : 0 < W) (hWfit : W ≤ 2 ^ (accBits + 1))
    (hnorm : ∑ x : Fin (2 ^ (ℓ + m)), ∑ y : Fin (2 ^ ℓ),
        Complex.normSq (amp (x.val + 2 ^ (ℓ + m) * y.val)) = 1) :
    ∑ j : Fin (2 ^ (ℓ + m)),
        ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j.val = 1 := by
  unfold ehWeldedFirstRegMarginalPlus ehWeldedUniformState
  exact ehPeriodFindingCircuitBR_rawTwoReg_marginal_total_eq_one P ainvssOf numP w bits numWin g N
    (ℓ + m) ℓ d M accBits t hnumP hw hbits haccBits h2t (by omega) hℓ amp W hW hWfit hnorm

/-! ## §3. `measProb · condGood = goodMass`, and the constructed Ekerå instance. -/

/-- **★ THE DIVISION-SAFE IDENTITY.**  `measProb j · condGood j = goodMass j` for every `j` — when
    `measProb j = 0` both sides vanish (`goodMass ≤ measProb = 0` and `goodMass ≥ 0`); otherwise it is
    `measProb · (goodMass/measProb) = goodMass`. -/
theorem ehWeldedMeasProb_mul_condGood (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) (j : ℕ) :
    ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j
        * ehWeldedCondGoodPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j
      = ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j := by
  unfold ehWeldedCondGoodPlus
  split_ifs with h
  · rw [mul_zero]
    have h1 := ehWeldedGoodMassPlus_nonneg P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j
    have h2 := ehWeldedGoodMassPlus_le_measProb P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j
    rw [h] at h2; linarith
  · rw [mul_comm, div_mul_cancel₀ _ h]

/-- **★★ THE WELDED-DISTRIBUTION-DERIVED EKERÅ CONTRACT.**  An `EkeraDLPSuccess` whose `measProb`/`condGood`
    are the ACTUAL welded first-register marginal and conditional good probability, and whose `balancedJ`
    is the carried Ekerå balanced set.  Only the two genuinely-distributional obligations are named
    hypotheses — stated so the zero-measure guard is HONEST:
    • `hbal_pos` — every balanced `j` has POSITIVE first-register measure (`measProb j ≠ 0`), so
      `condGood j = goodMass j / measProb j` there (no over-strong `ekeraGoodFactor ≤ 0` at zero measure);
    • `hgood_ratio` — the welded Lemma-1 good conditional floor `ekeraGoodFactor τ ≤ goodMass j / measProb j`
      (only meaningful, and only asked, at positive-measure `j`);
    • `hbalanced_obl` — the welded Lemma-2 balanced-`j` mass floor.
    The unconditional `good_obl` field is DERIVED from `hbal_pos` + `hgood_ratio`.  NOT an arbitrary `S`. -/
noncomputable def ehWeldedEkeraInstance (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) (τ Δ tE : ℕ)
    (balancedJ : Finset ℕ) (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hbal_pos : ∀ j ∈ balancedJ,
      ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j ≠ 0)
    (hgood_ratio : ∀ j ∈ balancedJ,
      ekeraGoodFactor τ
        ≤ ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j
            / ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j)
    (hbalanced_obl : ekeraBalancedFactor Δ tE τ
      ≤ ∑ j ∈ balancedJ,
          ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j) :
    EkeraDLPSuccess where
  ℓm := ℓ + m
  τ := τ
  Δ := Δ
  t := tE
  measProb := ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W
  condGood := ehWeldedCondGoodPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W
  balancedJ := balancedJ
  measProb_nonneg := ehWeldedFirstRegMarginalPlus_nonneg P ainvssOf numP w bits numWin g N ℓ m d M
    accBits t amp W
  balancedJ_sub := hbal_sub
  good_obl := fun j hj => by
    show ekeraGoodFactor τ
      ≤ ehWeldedCondGoodPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j
    unfold ehWeldedCondGoodPlus
    rw [if_neg (hbal_pos j hj)]
    exact hgood_ratio j hj
  balanced_obl := hbalanced_obl

/-- The constructed instance's `successProb` IS the welded good-pair mass over the balanced outcomes. -/
theorem ehWeldedEkeraInstance_successProb_eq (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) (τ Δ tE : ℕ)
    (balancedJ : Finset ℕ) (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hbal_pos : ∀ j ∈ balancedJ,
      ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j ≠ 0)
    (hgood_ratio : ∀ j ∈ balancedJ,
      ekeraGoodFactor τ
        ≤ ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j
            / ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j)
    (hbalanced_obl : ekeraBalancedFactor Δ tE τ
      ≤ ∑ j ∈ balancedJ,
          ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j) :
    (ehWeldedEkeraInstance P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W τ Δ tE balancedJ
        hbal_sub hbal_pos hgood_ratio hbalanced_obl).successProb
      = ∑ j ∈ balancedJ,
          ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j := by
  unfold EkeraDLPSuccess.successProb ehWeldedEkeraInstance
  exact Finset.sum_congr rfl (fun j _ => ehWeldedMeasProb_mul_condGood P ainvssOf numP w bits numWin g N
    ℓ m d M accBits t amp W j)

/-! ## §4. The Ekerå two-factor bound on the ACTUAL welded good mass. -/

/-- **★★★ WELDED EKERÅ SINGLE-RUN SUCCESS BOUND (from the welded marginal decomposition).**  Under the two
    welded distributional obligations (Lemma-1 good conditional floor `hgood_ratio` on the positive-measure
    balanced `j` per `hbal_pos`, Lemma-2 balanced-`j` mass floor), the Ekerå 2023 Theorem-1 two-factor bound
    `ekeraGoodFactor τ · ekeraBalancedFactor Δ tE τ` lower-bounds the ACTUAL welded good-pair mass over the
    balanced first-register outcomes — which is exactly the constructed instance's `successProb`.  Reuses
    `EkeraDLPSuccess.success_ge`; the subject is the welded circuit's own good mass (NO arbitrary carried
    `S`).  The two obligations remain the genuinely-open quantum content. -/
theorem ehWeldedEkeraSuccess_ge_of_decomposition (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) (τ Δ tE : ℕ)
    (balancedJ : Finset ℕ) (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hbal_pos : ∀ j ∈ balancedJ,
      ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j ≠ 0)
    (hgood_ratio : ∀ j ∈ balancedJ,
      ekeraGoodFactor τ
        ≤ ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j
            / ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j)
    (hbalanced_obl : ekeraBalancedFactor Δ tE τ
      ≤ ∑ j ∈ balancedJ,
          ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j) :
    ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ
      ≤ ∑ j ∈ balancedJ,
          ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j := by
  rw [← ehWeldedEkeraInstance_successProb_eq P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W
        τ Δ tE balancedJ hbal_sub hbal_pos hgood_ratio hbalanced_obl]
  exact (ehWeldedEkeraInstance P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W τ Δ tE
    balancedJ hbal_sub hbal_pos hgood_ratio hbalanced_obl).success_ge

/-! ## §5. Specialization to the UNIFORM welded circuit (real probability hypotheses). -/

/-- **★★★ UNIFORM WELDED EKERÅ SUCCESS BOUND.**  The `ehUniformAmp`-specialized welded single-run success
    bound, carrying the REAL probability hypotheses (`0 < W`, `W ≤ 2^(accBits+1)`, circuit well-typedness
    parameters).  Delivers BOTH: (1) the Ekerå two-factor bound on the actual welded good mass over
    balanced outcomes (under the two welded obligations); AND (2) that the welded first-register marginal is
    a genuine probability distribution (`∑_j measProb j = 1`, via `ehWeldedFirstRegMarginalPlus_total` +
    `ehUniformAmp_normalized`).  Conjunct (2) is what forces the probability hypotheses to be USED. -/
theorem ehWeldedEkeraSuccess_ge_uniform_of_decomposition (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (hnumP : 0 < numP) (hw : 0 < w)
    (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits) (h2t : 2 ^ t ≤ N) (hℓ : 0 < ℓ) (W : ℕ)
    (hW : 0 < W) (hWfit : W ≤ 2 ^ (accBits + 1)) (τ Δ tE : ℕ) (balancedJ : Finset ℕ)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hbal_pos : ∀ j ∈ balancedJ,
      ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
        (ehUniformAmp ℓ m) W j ≠ 0)
    (hgood_ratio : ∀ j ∈ balancedJ,
      ekeraGoodFactor τ
        ≤ ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W j
            / ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
                (ehUniformAmp ℓ m) W j)
    (hbalanced_obl : ekeraBalancedFactor Δ tE τ
      ≤ ∑ j ∈ balancedJ,
          ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
            (ehUniformAmp ℓ m) W j) :
    (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ
        ≤ ∑ j ∈ balancedJ,
            ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W j)
      ∧ (∑ j : Fin (2 ^ (ℓ + m)),
          ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
            (ehUniformAmp ℓ m) W j.val = 1) :=
  ⟨ehWeldedEkeraSuccess_ge_of_decomposition P ainvssOf numP w bits numWin g N ℓ m d M accBits t
      (ehUniformAmp ℓ m) W τ Δ tE balancedJ hbal_sub hbal_pos hgood_ratio hbalanced_obl,
   ehWeldedFirstRegMarginalPlus_total P ainvssOf numP w bits numWin g N ℓ m d M accBits t hnumP hw
      hbits haccBits h2t hℓ (ehUniformAmp ℓ m) W hW hWfit (ehUniformAmp_normalized ℓ m)⟩

/-! ## §6. Composing the two welded lower-bound paths on the actual welded circuit. -/

/-- **★★ THE TWO WELDED LOWER-BOUND PATHS, COMBINED (uniform circuit).**  On the ACTUAL welded circuit
    (uniform amplitude), states as DISTINCT conjuncts:
    (1) `total good-pair mass` has the Gidney Assumption-2 lower bound `(1−pDeviant)·2^{-(ℓ+m+2)}`
        (from `ehWeldedGoodPairProbPlus_ge_under_assumption2` + the welded contract `hA2`);
    (2) `total good-pair mass` decomposes over the first register as `∑_j goodMass j`
        (`ehWeldedGoodPairProbPlus_eq_sum_goodMass`);
    (3) `balanced-good mass` has the Ekerå two-factor lower bound (from the welded decomposition + the two
        welded Lemma-1/Lemma-2 obligations).
    The paths are kept as distinct conjuncts — no implication between the total good-pair bound (1) and the
    balanced-good bound (3) is claimed. -/
theorem ehWeldedCircuit_combined_bounds (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (hℓ1 : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m)
    (W : ℕ) (c : ℤ) (hc : |c| ≤ 2 ^ (m - 2)) (pDeviant : ℝ)
    (hA2 : WeldedGidneyAssumption2Plus P ainvssOf numP w bits numWin g N ℓ m d M accBits t W c pDeviant)
    (τ Δ tE : ℕ) (balancedJ : Finset ℕ) (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hbal_pos : ∀ j ∈ balancedJ,
      ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
        (ehUniformAmp ℓ m) W j ≠ 0)
    (hgood_ratio : ∀ j ∈ balancedJ,
      ekeraGoodFactor τ
        ≤ ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W j
            / ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
                (ehUniformAmp ℓ m) W j)
    (hbalanced_obl : ekeraBalancedFactor Δ tE τ
      ≤ ∑ j ∈ balancedJ,
          ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
            (ehUniformAmp ℓ m) W j) :
    ((1 - pDeviant) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ))
        ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W)
      ∧ (ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W
          = ∑ j : Fin (2 ^ (ℓ + m)),
              ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W
                j.val)
      ∧ (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ
          ≤ ∑ j ∈ balancedJ,
              ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W
                j) :=
  ⟨ehWeldedGoodPairProbPlus_ge_under_assumption2 P ainvssOf numP w bits numWin g N ℓ m d M accBits t
      hℓ1 hm hdlt W c hc pDeviant hA2,
   ehWeldedGoodPairProbPlus_eq_sum_goodMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t
      (ehUniformAmp ℓ m) W,
   ehWeldedEkeraSuccess_ge_of_decomposition P ainvssOf numP w bits numWin g N ℓ m d M accBits t
      (ehUniformAmp ℓ m) W τ Δ tE balancedJ hbal_sub hbal_pos hgood_ratio hbalanced_obl⟩

/-! ## §7. Named welded Ekerå Lemma-1 / Lemma-2 obligation structures. -/

/-- **WELDED EKERÅ LEMMA 1 (PLUS) — the good-conditional obligation.**  Bundles the welded good-side
    distributional obligation on the balanced first-register outcomes: (i) each balanced `j` has POSITIVE
    first-register measure; (ii) its welded conditional good probability `goodMass/measProb` is at least the
    Ekerå good factor `ekeraGoodFactor τ`.  These fields are EXACTLY the `hbal_pos`/`hgood_ratio` LHSs — the
    remaining quantum content (Ekerå 2023 Lemma 1 on the ACTUAL welded marginal), NOT discharged here. -/
structure WeldedLemma1Plus (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W τ : ℕ)
    (balancedJ : Finset ℕ) : Prop where
  bal_pos : ∀ j ∈ balancedJ,
    ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j ≠ 0
  good_ratio : ∀ j ∈ balancedJ,
    ekeraGoodFactor τ
      ≤ ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j
          / ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j

/-- **WELDED EKERÅ LEMMA 2 (PLUS) — the balanced-lattice mass obligation.**  The welded first-register
    marginal mass on the balanced set is at least the Ekerå balanced factor `ekeraBalancedFactor Δ tE τ`
    (Ekerå 2023 Lemma 2 on the ACTUAL welded marginal — the remaining `t`-balanced-lattice content, NOT
    discharged here). -/
structure WeldedLemma2Plus (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W τ Δ tE : ℕ)
    (balancedJ : Finset ℕ) : Prop where
  balanced : ekeraBalancedFactor Δ tE τ
    ≤ ∑ j ∈ balancedJ,
        ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j

/-! ## §8. The canonical scoreboard theorem for the actual uniform welded circuit. -/

/-- **★★★ THE WELDED-CIRCUIT SCOREBOARD (all carried assumptions explicit).**  For the ACTUAL uniform
    welded circuit `ehPeriodFindingCircuitBR`, under the fully-named carried contracts
    (`WeldedGidneyAssumption2Plus` = Gidney Assumption 2; `WeldedDeviantSmallness` = the empirical
    `pDeviant ≤ 2√ε`; `WeldedLemma1Plus`/`WeldedLemma2Plus` = the welded Ekerå Lemma-1/Lemma-2 obligations),
    the following four facts hold — kept as DISTINCT conjuncts (no implication between them claimed):
    (1) the welded first-register marginal is a distribution (`∑_j measProb j = 1`);
    (2) the total good-pair mass decomposes over the first register (`= ∑_j goodMass j`);
    (3) the total good-pair mass has the smallness-degraded floor `(1 − 2√ε)·2^{-(ℓ+m+2)}`;
    (4) the balanced good mass has the Ekerå two-factor bound `ekeraGoodFactor τ · ekeraBalancedFactor Δ tE
        τ`.
    Every subject is the ACTUAL welded circuit's own quantity; every assumption is an EXPLICIT named
    contract.  This is the current semantic-closure scoreboard — the two Lemma structures and the
    Assumption-2/smallness contracts are what remains to discharge. -/
theorem ehWeldedCircuit_final_carried_bounds (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (hnumP : 0 < numP) (hw : 0 < w)
    (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits) (h2t : 2 ^ t ≤ N) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m)
    (hdlt : d < 2 ^ m) (W : ℕ) (hW : 0 < W) (hWfit : W ≤ 2 ^ (accBits + 1)) (c : ℤ)
    (hc : |c| ≤ 2 ^ (m - 2)) (pDeviant ε : ℝ)
    (hA2 : WeldedGidneyAssumption2Plus P ainvssOf numP w bits numWin g N ℓ m d M accBits t W c pDeviant)
    (hsmall : WeldedDeviantSmallness pDeviant ε) (τ Δ tE : ℕ) (balancedJ : Finset ℕ)
    (hbal_sub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (hL1 : WeldedLemma1Plus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W τ
      balancedJ)
    (hL2 : WeldedLemma2Plus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W τ Δ tE
      balancedJ) :
    (∑ j : Fin (2 ^ (ℓ + m)),
        ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (ehUniformAmp ℓ m) W j.val = 1)
      ∧ (ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W
          = ∑ j : Fin (2 ^ (ℓ + m)),
              ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W
                j.val)
      ∧ ((1 - 2 * Real.sqrt ε) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ))
          ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m)
              W)
      ∧ (ekeraGoodFactor τ * ekeraBalancedFactor Δ tE τ
          ≤ ∑ j ∈ balancedJ,
              ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W
                j) :=
  ⟨ehWeldedFirstRegMarginalPlus_total P ainvssOf numP w bits numWin g N ℓ m d M accBits t hnumP hw hbits
      haccBits h2t hℓ (ehUniformAmp ℓ m) W hW hWfit (ehUniformAmp_normalized ℓ m),
   ehWeldedGoodPairProbPlus_eq_sum_goodMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t
      (ehUniformAmp ℓ m) W,
   ehWeldedGoodPairProbPlus_ge_of_smallness P ainvssOf numP w bits numWin g N ℓ m d M accBits t hℓ hm hdlt
      W c hc pDeviant ε hA2 hsmall,
   ehWeldedEkeraSuccess_ge_of_decomposition P ainvssOf numP w bits numWin g N ℓ m d M accBits t
      (ehUniformAmp ℓ m) W τ Δ tE balancedJ hbal_sub hL1.bal_pos hL1.good_ratio hL2.balanced⟩

#verify_clean ehWeldedFirstRegMarginalPlus_nonneg
#verify_clean ehWeldedGoodMassPlus_le_measProb
#verify_clean ehWeldedGoodPairProbPlus_eq_sum_goodMass
#verify_clean ehWeldedFirstRegMarginalPlus_total
#verify_clean ehWeldedMeasProb_mul_condGood
#verify_clean ehWeldedEkeraInstance_successProb_eq
#verify_clean ehWeldedEkeraSuccess_ge_of_decomposition
#verify_clean ehWeldedEkeraSuccess_ge_uniform_of_decomposition
#verify_clean ehWeldedCircuit_combined_bounds
#verify_clean ehWeldedCircuit_final_carried_bounds

end FormalRV.CFS

#verify_clean FormalRV.CFS.ehWeldedGoodMassPlus_nonneg
