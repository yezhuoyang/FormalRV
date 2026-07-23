/-
  FormalRV.Shor.CFS.EHDirectPlusBornFloor — the DIRECT-PLUS integer-model good-outcome floor (`≥ 1/8`), on
  the RIGHT convention (Gidney25 main.tex:832,835: `h = g^{N−1} = g^d`, target `g^x·h^y = g^{x+d·y}`).

  This is the plus-convention analogue of the sibling `EkeraEndToEnd.ehShor_per_run_ge_eighth` (MINUS), built
  DIRECTLY on the plus expression (NO minus→plus amplitude bridge, NO `Classical.choose` mismatch, NO
  cross-convention limbo).  It closes the EXPRESSION / integer-model half of the direct-plus Born floor,
  reusing the already-proven plus Lemma 7 and the good-pair count.

  ## What is PROVED here (kernel-clean)

  * `ehProbPlus ℓ m d j k := ehPlusLemma7Expr ℓ m d (bmod(2^m·k − d·j))` — the direct-plus EH measurement
    expression at outcome `(j,k)` (the paper's centered-phase sum over `ehEPlus`/`ehBePlus`).
  * `ehProbPlus_ge_of_good` — for a plus-good pair (`EHGoodPairPlus`), `ehProbPlus ≥ 2^{-(ℓ+m+2)}` — a DIRECT
    instantiation of `EHWeldedGoodPair.ehPlusLemma7Expr_lower` (= `EHPlusConvention.ekera_lemma7_unconditional_plus`).
  * `ehPlusIntegerModelGoodProb_ge_eighth` — `1/8 ≤ ∑_{j plus-good} ehProbPlus j (kPairPlus j)`, via the
    good-outcome count `2^{ℓ+m-1} ≤ …card` (`count_good_pairs_lower_bound_general` + the PROVEN
    `EHIdealBornFloorBridge.ehCfsGoodOutcomesPlus_eq`) — mirroring the sibling's counting argument, on the plus
    convention.

  ## What REMAINS (the CIRCUIT half — named, deep)

  Connecting this integer model to the two-register QFT Born marginal of the DIRECT-PLUS circuit
  (`groupFibreSumPlus` over `ehCfsTarget`) — i.e. `groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap` and
  `ehCircuitMeasProbPlus = ehProbPlus` (the phase-centering / no-wrap reindex, mirroring `EHNoWrapReindex` +
  `EkeraHastadCircuit` for the plus target) — is a ~250-line build (the genuine analytic remainder, `Gap: the
  QFT-marginal-to-integer-model reindex`).  It is NOT done here; the integer-model floor is the achievable,
  self-contained piece on the correct convention.  No `sorry`/`admit`/`native_decide`/axioms.
-/
import FormalRV.Shor.CFS.EHIdealBornFloorBridge

namespace FormalRV.CFS

open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes)
open FormalRV.Shor.EkeraHastad.EkeraCombinatorics (count_good_pairs_lower_bound_general)
open scoped BigOperators Classical

/-! ## §1. The direct-plus EH measurement expression and its per-good-pair floor. -/

/-- **The direct-plus EH measurement probability** at outcome `(j,k)`: the plus Lemma-7 expression at the
    balanced residue `bmod(2^m·k − d·j)` (matching the `EHGoodPairPlus` predicate). -/
noncomputable def ehProbPlus (ℓ m d j k : ℕ) : ℝ :=
  ehPlusLemma7Expr ℓ m d (Int.bmod ((2 : ℤ) ^ m * (k : ℤ) - (d : ℤ) * (j : ℤ)) (2 ^ (ℓ + m)))

/-- **★ Per-good-pair floor** (direct-plus): for a `EHGoodPairPlus`-good pair, `ehProbPlus ≥ 2^{-(ℓ+m+2)}` —
    a DIRECT instantiation of the proven plus Lemma 7 (`ehPlusLemma7Expr_lower`), NO minus→plus reflection. -/
theorem ehProbPlus_ge_of_good (ℓ m d j k : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m)
    (hgood : EHGoodPairPlus ℓ m d j k) :
    (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) ≤ ehProbPlus ℓ m d j k :=
  ehPlusLemma7Expr_lower ℓ m d hℓ hm hdlt _ hgood

/-! ## §2. A chosen plus-good partner + the aggregate `≥ 1/8` integer-model floor. -/

/-- A chosen `EHGoodPairPlus`-good partner `k` for each plus-good outcome `j`.  (For the INTEGER model this is
    harmless — `ehProbPlus ≥ floor` at ANY good partner; there is no amplitude-alignment issue here.) -/
noncomputable def kPairPlus (ℓ m d j : ℕ) : ℕ :=
  if h : ∃ k : ℕ, k < 2 ^ ℓ ∧ EHGoodPairPlus ℓ m d j k then h.choose else 0

theorem kPairPlus_good (ℓ m d j : ℕ) (hj : j ∈ ehCfsGoodOutcomesPlus ℓ m d) :
    EHGoodPairPlus ℓ m d j (kPairPlus ℓ m d j) := by
  have hex : ∃ k : ℕ, k < 2 ^ ℓ ∧ EHGoodPairPlus ℓ m d j k := (Finset.mem_filter.mp hj).2
  unfold kPairPlus; rw [dif_pos hex]; exact hex.choose_spec.2

/-- The direct-plus integer-model good-outcome probability: `∑` over plus-good outcomes `j` of `ehProbPlus`
    at a chosen good partner. -/
noncomputable def ehPlusIntegerModelGoodProb (ℓ m d : ℕ) : ℝ :=
  ∑ j ∈ ehCfsGoodOutcomesPlus ℓ m d, ehProbPlus ℓ m d j (kPairPlus ℓ m d j)

/-- **★★★ DIRECT-PLUS INTEGER-MODEL GOOD-OUTCOME FLOOR (`≥ 1/8`).**  The plus-convention analogue of the
    sibling `ehShor_per_run_ge_eighth`, built DIRECTLY (no minus→plus bridge): the good-outcome count
    `2^{ℓ+m-1} ≤ …card` (`count_good_pairs_lower_bound_general` + the PROVEN `ehCfsGoodOutcomesPlus_eq`) times
    the per-pair floor `2^{-(ℓ+m+2)}` (`ehProbPlus_ge_of_good`) gives `2^{-3} = 1/8`.  On the RIGHT convention;
    NO `Classical.choose` amplitude issue (integer model). -/
theorem ehPlusIntegerModelGoodProb_ge_eighth (ℓ m d : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d)
    (hdlt : d < 2 ^ m) :
    (1 / 8 : ℝ) ≤ ehPlusIntegerModelGoodProb ℓ m d := by
  have hcount : 2 ^ (ℓ + m - 1) ≤ (ehCfsGoodOutcomesPlus ℓ m d).card := by
    rw [ehCfsGoodOutcomesPlus_eq]
    exact count_good_pairs_lower_bound_general d m ℓ hm hd0 hdlt
  have hterm : ∀ j ∈ ehCfsGoodOutcomesPlus ℓ m d,
      (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) ≤ ehProbPlus ℓ m d j (kPairPlus ℓ m d j) := fun j hj =>
    ehProbPlus_ge_of_good ℓ m d j (kPairPlus ℓ m d j) hℓ hm hdlt (kPairPlus_good ℓ m d j hj)
  have hnum : (1 / 8 : ℝ) = (2 : ℝ) ^ (ℓ + m - 1) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) (ℓ + m - 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show ((ℓ + m - 1 : ℕ) : ℤ) + (-(↑ℓ + ↑m + 2 : ℤ)) = -3 by omega]
    norm_num
  calc (1 / 8 : ℝ)
      = (2 : ℝ) ^ (ℓ + m - 1) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) := hnum
    _ ≤ ((ehCfsGoodOutcomesPlus ℓ m d).card : ℝ) * (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast hcount
    _ = ∑ _j ∈ ehCfsGoodOutcomesPlus ℓ m d, (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ehPlusIntegerModelGoodProb ℓ m d := Finset.sum_le_sum hterm

#verify_clean ehProbPlus_ge_of_good
#verify_clean kPairPlus_good
#verify_clean ehPlusIntegerModelGoodProb_ge_eighth

end FormalRV.CFS
