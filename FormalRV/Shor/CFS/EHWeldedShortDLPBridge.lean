/-
  FormalRV.Shor.CFS.EHWeldedShortDLPBridge — first REAL progress toward the welded Ekerå Lemma-1
  (`WeldedLemma1Plus.good_ratio`): connect the ACTUAL welded per-`(j,k)` Born marginal to the PROVEN
  `ShortDLPPeakLaw` two-register Dirichlet peak floor.

  `ShortDLPPeakLaw.short_dlp_prob_bound_of_phase_bounds` proves, purely from two per-register phase-
  discrepancy bounds, that the ideal two-register product measurement distribution
  `short_dlp_measurement_dist` is `≥ 2^{-(nx+ny+2)}` (`nx = ℓ+m`, `ny = ℓ`).  The genuinely-open content is
  the RESIDUE-TO-PHASE / masked→ideal identification of the welded coherent-fibre marginal with that ideal
  product distribution — we expose it as the EXPLICIT premise `hbridge`, and under it derive:
    • `ehWeldedPairMarginal_ge_of_phase_bridge` — the per-`(j,k)` welded marginal inherits the peak floor;
    • `ehWeldedGoodRatio_ge_peak_of_bridge` — the welded CONDITIONAL good probability `goodMass j / measProb
      j` is `≥ 2^{-(nx+ny+2)}` (a good `k₀` supplies the numerator, `measProb j ≤ 1` the denominator).

  ⚠ FLOOR MISMATCH (documented, honest): this yields the peak floor `2^{-(nx+ny+2)}`, which is the
  per-good-pair PROBABILITY, NOT the Ekerå good FRACTION `ekeraGoodFactor τ` that `WeldedLemma1Plus.good_ratio`
  demands.  `ekeraGoodFactor τ` (a trigamma good-pair fraction) is generally LARGER than the exponentially
  small peak floor, so this floor does NOT by itself discharge `good_ratio` — it is the exact weaker bound
  the available peak-law provides.  No `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.EHWeldedEkeraDecomposition
import FormalRV.Shor.CFS.ShortDLPPeakLaw

namespace FormalRV.CFS

open FormalRV.Framework
open scoped BigOperators

/-! ## §1. The welded per-`(j,k)` marginal inherits the short-DLP peak floor (phase bridge). -/

/-- **★★ WELDED PER-`(j,k)` MARGINAL ≥ SHORT-DLP PEAK FLOOR (under the phase bridge).**  Under the EXPLICIT
    identification `hbridge` — the ACTUAL welded per-`(j,k)` Born marginal equals the ideal two-register
    short-DLP product distribution `short_dlp_measurement_dist` at phase numerators `x_reg`/`y_reg` (the
    masked→ideal residue-to-phase content of 1702.00249 Lemma 7 on the welded circuit) — plus the two
    per-register phase-discrepancy bounds, the welded per-`(j,k)` marginal inherits the PROVEN peak floor
    `2^{-(nx+ny+2)}` (`nx=ℓ+m`, `ny=ℓ`), via `ShortDLPPeakLaw.short_dlp_prob_bound_of_phase_bounds` (two
    1-register Dirichlet peak bounds).  `hbridge` is the honest remaining gap; the floor is genuine.
    ⚠ `x_reg`/`y_reg` are left as free parameters and are NOT instantiated by an outcome-dependent choice
    here — per `EKERA_OBLIGATIONS_NARROWING.md`, an outcome-dependent phase choice is circular / non-
    normalized; a faithful discharge must tie them to the CANONICAL EH phases. -/
theorem ehWeldedPairMarginal_ge_of_phase_bridge (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) (j k : ℕ)
    (x_reg y_reg : ℕ → ℕ → ℝ) (hℓm : 1 ≤ (ℓ + m) + ℓ)
    (hbridge : ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
        (gidney25Dim accBits w bits numWin numP) (ℓ + m) ℓ
        (ehWeldedUniformState P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W) j k
      = short_dlp_measurement_dist (ℓ + m) ℓ x_reg y_reg j k)
    (phase_bounds :
        |qpe_phase_discrepancy (ℓ + m) j (x_reg j k / 2 ^ (ℓ + m))| ≤ 1 / 2 ∧
        |qpe_phase_discrepancy ℓ k (y_reg j k / 2 ^ ℓ)| ≤ 1 / 2) :
    ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
        (gidney25Dim accBits w bits numWin numP) (ℓ + m) ℓ
        (ehWeldedUniformState P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W) j k
      ≥ (2 : ℝ) ^ (-((ℓ + m) + ℓ + 2 : ℤ)) := by
  rw [hbridge]
  exact short_dlp_prob_bound_of_phase_bounds (ℓ + m) ℓ x_reg y_reg j k hℓm phase_bounds

/-! ## §2. First real instance toward `WeldedLemma1Plus.good_ratio` (the peak floor on the conditional). -/

/-- The first-register marginal at any `j` is `≤ 1` (a single term of the total-mass-1 distribution over
    nonnegative marginals). -/
theorem ehWeldedFirstRegMarginalPlus_le_one (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (hnumP : 0 < numP) (hw : 0 < w)
    (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits) (h2t : 2 ^ t ≤ N) (hℓ : 0 < ℓ) (W : ℕ)
    (hW : 0 < W) (hWfit : W ≤ 2 ^ (accBits + 1)) (j : Fin (2 ^ (ℓ + m))) :
    ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W
        j.val ≤ 1 := by
  have htot := ehWeldedFirstRegMarginalPlus_total P ainvssOf numP w bits numWin g N ℓ m d M accBits t
    hnumP hw hbits haccBits h2t hℓ (ehUniformAmp ℓ m) W hW hWfit (ehUniformAmp_normalized ℓ m)
  calc ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (ehUniformAmp ℓ m) W j.val
      ≤ ∑ j' : Fin (2 ^ (ℓ + m)),
          ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
            (ehUniformAmp ℓ m) W j'.val :=
        Finset.single_le_sum
          (fun j' _ => ehWeldedFirstRegMarginalPlus_nonneg P ainvssOf numP w bits numWin g N ℓ m d M
            accBits t (ehUniformAmp ℓ m) W j'.val) (Finset.mem_univ j)
    _ = 1 := htot

/-- The good-pair mass at `j` dominates the single per-`(j,k₀)` marginal at any GOOD `k₀`. -/
theorem ehWeldedGoodMassPlus_ge_single (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) (j : ℕ) (k₀ : Fin (2 ^ ℓ))
    (hk₀ : EHGoodPairPlus ℓ m d j k₀.val) :
    ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
        (gidney25Dim accBits w bits numWin numP) (ℓ + m) ℓ
        (ehWeldedUniformState P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W) j k₀.val
      ≤ ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W j := by
  unfold ehWeldedGoodMassPlus
  have h := Finset.single_le_sum
    (f := fun k : Fin (2 ^ ℓ) => if EHGoodPairPlus ℓ m d j k.val then
      ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
        (gidney25Dim accBits w bits numWin numP) (ℓ + m) ℓ
        (ehWeldedUniformState P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W) j k.val else 0)
    (fun k _ => by
      dsimp only; split_ifs with h'
      exacts [ehTwoRegMarginalProb_nonneg _ _ _ _ _ _ _, le_refl 0])
    (Finset.mem_univ k₀)
  simp only [] at h
  rwa [if_pos hk₀] at h

/-- **⚠ PEAK-FLOOR HELPER ONLY — does NOT discharge `WeldedLemma1Plus.good_ratio`.**  Under the phase
    bridge for a GOOD outcome `(j,k₀)` (balanced `j` with `measProb j ≠ 0`), the welded conditional good
    probability `goodMass j / measProb j` is at least the PROVEN short-DLP peak floor `2^{-(nx+ny+2)}`.
    Proof: a good `k₀` gives `goodMass j ≥ marginal(j,k₀) ≥ 2^{-(nx+ny+2)}` (the phase bridge), and
    `measProb j ≤ 1`, so
    `goodMass/measProb ≥ 2^{-(nx+ny+2)}`.
    ⚠⚠ THIS DOES NOT DISCHARGE `WeldedLemma1Plus.good_ratio`.  It is the peak-PROBABILITY floor, strictly
    WEAKER than the Ekerå good-FRACTION `ekeraGoodFactor τ` that `good_ratio` demands (`ekeraGoodFactor τ` is
    a trigamma good-pair fraction, generally LARGER than this exponentially-small peak).  Matching
    `ekeraGoodFactor τ` must go through the Ekerå Lemma-1 / trigamma good-fraction analysis, NOT
    `short_dlp_prob_bound_of_phase_bounds`.  A helper only — kept for the eventual per-pair peak input, not a
    milestone.  (The `x_reg`/`y_reg` phases are NOT instantiated here: per `EKERA_OBLIGATIONS_NARROWING.md`,
    outcome-dependent phase choices are circular unless tied to the canonical EH phases.) -/
theorem ehWeldedGoodRatio_ge_peak_of_bridge (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (hnumP : 0 < numP) (hw : 0 < w)
    (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits) (h2t : 2 ^ t ≤ N) (hℓ : 0 < ℓ) (W : ℕ)
    (hW : 0 < W) (hWfit : W ≤ 2 ^ (accBits + 1)) (j : Fin (2 ^ (ℓ + m))) (k₀ : Fin (2 ^ ℓ))
    (hmeas_pos : 0 < ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
        (ehUniformAmp ℓ m) W j.val)
    (hk₀ : EHGoodPairPlus ℓ m d j.val k₀.val) (x_reg y_reg : ℕ → ℕ → ℝ) (hℓm : 1 ≤ (ℓ + m) + ℓ)
    (hbridge : ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
        (gidney25Dim accBits w bits numWin numP) (ℓ + m) ℓ
        (ehWeldedUniformState P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W)
        j.val k₀.val
      = short_dlp_measurement_dist (ℓ + m) ℓ x_reg y_reg j.val k₀.val)
    (phase_bounds :
        |qpe_phase_discrepancy (ℓ + m) j.val (x_reg j.val k₀.val / 2 ^ (ℓ + m))| ≤ 1 / 2 ∧
        |qpe_phase_discrepancy ℓ k₀.val (y_reg j.val k₀.val / 2 ^ ℓ)| ≤ 1 / 2) :
    (2 : ℝ) ^ (-((ℓ + m) + ℓ + 2 : ℤ))
      ≤ ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W j.val
          / ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
              (ehUniformAmp ℓ m) W j.val := by
  have hpeak := ehWeldedPairMarginal_ge_of_phase_bridge P ainvssOf numP w bits numWin g N ℓ m d M accBits t
    (ehUniformAmp ℓ m) W j.val k₀.val x_reg y_reg hℓm hbridge phase_bounds
  have hgood := ehWeldedGoodMassPlus_ge_single P ainvssOf numP w bits numWin g N ℓ m d M accBits t
    (ehUniformAmp ℓ m) W j.val k₀ hk₀
  have hmeas_le := ehWeldedFirstRegMarginalPlus_le_one P ainvssOf numP w bits numWin g N ℓ m d M accBits t
    hnumP hw hbits haccBits h2t hℓ W hW hWfit j
  rw [le_div_iff₀ hmeas_pos]
  calc (2 : ℝ) ^ (-((ℓ + m) + ℓ + 2 : ℤ))
        * ehWeldedFirstRegMarginalPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
            (ehUniformAmp ℓ m) W j.val
      ≤ (2 : ℝ) ^ (-((ℓ + m) + ℓ + 2 : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left hmeas_le (by positivity)
    _ = (2 : ℝ) ^ (-((ℓ + m) + ℓ + 2 : ℤ)) := mul_one _
    _ ≤ ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
          (gidney25Dim accBits w bits numWin numP) (ℓ + m) ℓ
          (ehWeldedUniformState P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W)
          j.val k₀.val := hpeak
    _ ≤ ehWeldedGoodMassPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W
          j.val := hgood

#verify_clean ehWeldedPairMarginal_ge_of_phase_bridge
#verify_clean ehWeldedFirstRegMarginalPlus_le_one
#verify_clean ehWeldedGoodMassPlus_ge_single
#verify_clean ehWeldedGoodRatio_ge_peak_of_bridge

end FormalRV.CFS
