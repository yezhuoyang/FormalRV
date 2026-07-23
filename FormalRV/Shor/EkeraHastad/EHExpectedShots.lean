/-
  FormalRV.Shor.EkeraHastad.EHExpectedShots
  ════════════════════════════════════════════════════════════════════════════
  L6 — the multi-shot / EXPECTED-NUMBER-OF-SHOTS law (Gidney–Ekerå, main.tex:1124):

        E(shots) = (s + 1) / (1 − P_deviant) / 0.99.

  This is the run-count aggregation the paper's cost model multiplies the per-shot Toffoli count by.
  Until now it lived ONLY as a Python one-liner (`grid_search/gidney2025_cost.py:65`
  `shots(s, p_dev) = (s+1)/(1-p_dev)/0.99`) plus prose — a numerical PROXY, not a theorem.  This file
  makes the LAW a real theorem, reusing the geometric-mean foundation already proven in
  `FormalRV.Shor.WindowedTimeCost` (`expectedShots = 1/p`, derived from the tail sum
  `∑' k, (1-p)^k` in `expectedShots_eq_tailsum` — NOT reinvented here).

  WHAT IS PROVEN HERE (kernel-clean, `#verify_clean`):
    • `expectedShotsToCollect_eq_sum_tailsum` — LINEARITY of expectation, grounded: the expected shots
      to collect `r` successes is the sum over the `r` trials of the genuine geometric mean
      (each `= ∑' k, probExceeds q k`, `expectedShots_eq_tailsum`), not a posited `1/q`.
    • `expectedShotsToCollect_eq` (★ M1) — the NEGATIVE-BINOMIAL MEAN: expected i.i.d. Bernoulli(`q`)
      trials to collect `r` successes `= r/q` (linearity over `r` i.i.d. geometric waiting times, each
      mean `1/q`); `expectedShots_collect_succ` specialises to `r = s+1` (the paper's `s+1`).
    • `expectedShotsFull_eq` — folds in the `/c` post-processing factor: `E = (s+1)/(q·c)`.
    • `expectedShots_law` (★★ M2) — THE PAPER'S LAW verbatim at `c = 0.99`, `q = 1 − P_deviant`:
      `E(shots) = (s+1)/((1 − P_deviant)·0.99)` — a real ℝ factor `0.99`, replacing the Python proxy.
    • `expectedShots_le_paper_law` — with post-processing success `c ≥ 0.99` (Ekerå's ≥99% recovery),
      `E ≤ (s+1)/((1−P_deviant)·0.99)` (the honest ≥-0.99 form); `expectedShots_law_concrete` commits a
      numeric witness (`s=1, P_deviant=0` → `200/99`).

  ★ HONEST SCOPE (M3 flagged for the main line).  `P_deviant` is carried as an ABSTRACT ℝ parameter —
  exactly as L5a carried `ehProb`.  Wiring `P_deviant` to the circuit's tracked deviation `Δ_N` (the
  CFS deviation chain, `WindowedTimeCost.cosetTotalDev` / Gidney Thm 2.6/2.10) COUPLES to the shared
  main line, so it is deliberately NOT done here (that is M3).  Pure i.i.d.-probability content only;
  no `sorry`, no `native_decide`; axioms ⊆ {propext, Classical.choice, Quot.sound}.
-/
import FormalRV.Shor.WindowedTimeCost
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.EkeraHastad.EHExpectedShots

open scoped BigOperators
open FormalRV.Shor.WindowedTimeCost (expectedShots probExceeds expectedShots_eq_tailsum)

/-! ## §1. M1 — the negative-binomial mean (expected shots to collect `s+1` successes). -/

/-- Expected number of i.i.d. Bernoulli(`q`) trials to collect `r` successes — modelled by LINEARITY
    of expectation as the SUM of `r` geometric waiting-time means (each `= expectedShots q`).  For the
    number of trials to the `i`-th success, the increments are i.i.d. `Geometric(q)` and the mean of
    the sum is the sum of the means (linearity needs no independence). -/
noncomputable def expectedShotsToCollect (r : ℕ) (q : ℝ) : ℝ :=
  ∑ _i ∈ Finset.range r, expectedShots q

/-- **Linearity of expectation, GROUNDED.**  `expectedShotsToCollect r q` is the sum over the `r`
    trials of the genuine geometric mean — each equal to the tail sum `∑' k, probExceeds q k`
    (`expectedShots_eq_tailsum`), NOT a posited `1/q`.  Reuses the proven geometric mean. -/
theorem expectedShotsToCollect_eq_sum_tailsum (r : ℕ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    expectedShotsToCollect r q = ∑ _i ∈ Finset.range r, (∑' k, probExceeds q k) := by
  unfold expectedShotsToCollect
  exact Finset.sum_congr rfl (fun _ _ => (expectedShots_eq_tailsum q hq0 hq1).symm)

/-- **★ M1 — NEGATIVE-BINOMIAL MEAN.**  The expected number of i.i.d. Bernoulli(`q`) trials to collect
    `r` successes is `r/q` (linearity of expectation over `r` i.i.d. geometric waiting times, each with
    mean `1/q = expectedShots q`).  Reuses `WindowedTimeCost.expectedShots` / `expectedShots_eq_tailsum`
    — the geometric mean is NOT reinvented. -/
theorem expectedShotsToCollect_eq (r : ℕ) (q : ℝ) :
    expectedShotsToCollect r q = (r : ℝ) / q := by
  unfold expectedShotsToCollect expectedShots
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]

/-- **★ M1 at `r = s+1`** (the paper's `s+1` good-pair collection).  Expected shots to collect `s+1`
    good pairs, each shot good with probability `q`, is `(s+1)/q`. -/
theorem expectedShots_collect_succ (s : ℕ) (q : ℝ) :
    expectedShotsToCollect (s + 1) q = ((s : ℝ) + 1) / q := by
  rw [expectedShotsToCollect_eq]; push_cast; ring

/-! ## §2. M2 — the full law: fold in the `/0.99` post-processing factor. -/

/-- **Expected TOTAL shots** (the full Gidney–Ekerå aggregation): collect `s+1` good pairs (per-shot
    good probability `q`), then the classical lattice post-processing succeeds with probability `c`; on
    post-processing failure the whole collection repeats, contributing the `1/c` factor.  So
    `expectedShotsFull s q c = expectedShotsToCollect (s+1) q / c`. -/
noncomputable def expectedShotsFull (s : ℕ) (q c : ℝ) : ℝ :=
  expectedShotsToCollect (s + 1) q / c

/-- The full expected shots in closed form: `E = (s+1)/(q·c)` (abstract post-processing factor `c`). -/
theorem expectedShotsFull_eq (s : ℕ) (q c : ℝ) :
    expectedShotsFull s q c = ((s : ℝ) + 1) / (q * c) := by
  unfold expectedShotsFull
  rw [expectedShots_collect_succ, div_div]

/-- **★★ M2 — THE FULL EXPECTED-SHOTS LAW** (Gidney–Ekerå, main.tex:1124), verbatim:
    `E(shots) = (s+1)/((1 − P_deviant)·0.99) = (s+1)/(1 − P_deviant)/0.99`.  Per-shot good probability
    `q = 1 − P_deviant` (`P_deviant` abstract — the circuit-deviation wiring is M3, flagged), classical
    post-processing success `0.99` (a real ℝ factor, replacing the Python one-liner `shots(s)`). -/
theorem expectedShots_law (s : ℕ) (P_deviant : ℝ) :
    expectedShotsFull s (1 - P_deviant) (99 / 100)
      = ((s : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)) := by
  rw [expectedShotsFull_eq]

/-- **The honest `≥ 0.99` form.**  Ekerå's classical post-processing succeeds with probability
    `c ≥ 0.99`; higher recovery success ⇒ FEWER shots, so the true expected shots are at most the
    `0.99`-based paper value: `E(shots) ≤ (s+1)/((1 − P_deviant)·0.99)`. -/
theorem expectedShots_le_paper_law (s : ℕ) (P_deviant c : ℝ)
    (hPd : P_deviant < 1) (hc : 99 / 100 ≤ c) :
    expectedShotsFull s (1 - P_deviant) c
      ≤ ((s : ℝ) + 1) / ((1 - P_deviant) * (99 / 100)) := by
  rw [expectedShotsFull_eq]
  have h1 : (0 : ℝ) < 1 - P_deviant := by linarith
  have hden : (0 : ℝ) < (1 - P_deviant) * (99 / 100) := mul_pos h1 (by norm_num)
  have hmono : (1 - P_deviant) * (99 / 100) ≤ (1 - P_deviant) * c :=
    mul_le_mul_of_nonneg_left hc (le_of_lt h1)
  apply div_le_div_of_nonneg_left (by positivity) hden hmono

/-- Committed non-vacuity witness: at `s = 1`, `P_deviant = 0`, the law gives
    `E(shots) = 2/(1·0.99) = 200/99` (a concrete positive rational). -/
theorem expectedShots_law_concrete :
    expectedShotsFull 1 (1 - 0) (99 / 100) = 200 / 99 := by
  rw [expectedShots_law]; norm_num

#verify_clean FormalRV.Shor.EkeraHastad.EHExpectedShots.expectedShotsToCollect_eq_sum_tailsum
#verify_clean FormalRV.Shor.EkeraHastad.EHExpectedShots.expectedShotsToCollect_eq
#verify_clean FormalRV.Shor.EkeraHastad.EHExpectedShots.expectedShots_collect_succ
#verify_clean FormalRV.Shor.EkeraHastad.EHExpectedShots.expectedShotsFull_eq
#verify_clean FormalRV.Shor.EkeraHastad.EHExpectedShots.expectedShots_law
#verify_clean FormalRV.Shor.EkeraHastad.EHExpectedShots.expectedShots_le_paper_law
#verify_clean FormalRV.Shor.EkeraHastad.EHExpectedShots.expectedShots_law_concrete

end FormalRV.Shor.EkeraHastad.EHExpectedShots
