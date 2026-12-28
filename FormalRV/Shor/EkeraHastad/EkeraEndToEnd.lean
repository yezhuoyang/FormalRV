import FormalRV.Shor.CFS.EkeraLemma7
import FormalRV.Shor.EkeraHastad.EkeraCombinatorics
import FormalRV.Shor.EkeraHastad.EkeraHastad
import FormalRV.Verifier.ProofGate

/-!
# Ekerå–Håstad integer-label probability and its analytic bound

This module defines the integer-label Ekerå–Håstad probability formula `ehProb` and proves its
analytic bound: `ehProb_ge_of_good` bounds each good outcome, `goodOutcomes` and `kPair`
(`kPair_good`) pick the good pairs, and `ehShor_per_run_ge_eighth` shows that the good pairs carry
total probability at least `1/8`. The
nonzero-event proof builds on it. This module claims no connection to a parsed modular-arithmetic
program.
-/

namespace FormalRV.Shor.EkeraHastad.EkeraEndToEnd

open scoped BigOperators
open Classical
open FormalRV.CFS.EkeraLemma7
open FormalRV.Shor.EkeraHastad.EkeraHastad (cresid EHGoodPair)
open FormalRV.Shor.EkeraHastad.EkeraCombinatorics (count_good_pairs_lower_bound_general)

/-- The established integer-fibre probability formula from the original EH analysis.
Identifying it with a modular oracle requires a separate group-label collision argument. -/
noncomputable def ehProb (ℓ m d j k : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ (2 * (2 * ℓ + m)))
    * ∑ e ∈ ehE ℓ m, Complex.normSq (∑ b ∈ ehBe ℓ m d e,
        Complex.exp (((2 * Real.pi / (2 : ℝ) ^ (ℓ + m)) * ((b : ℝ) - (2 : ℝ) ^ (ℓ - 1))
          * ((cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m)) : ℤ) : ℝ) : ℝ) * Complex.I))

/-- A good pair has `ehProb ≥ 2^{-(m+ℓ+2)}` — Lemma 7 (`ekera_lemma7_unconditional`) at the residue
    `c = {dj+2^m k}`, whose good-pair bound `|c| ≤ 2^{m-2}` is exactly `EHGoodPair`. -/
theorem ehProb_ge_of_good (ℓ m d j k : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m)
    (hgood : EHGoodPair m ℓ d j k) :
    (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) ≤ ehProb ℓ m d j k := by
  unfold ehProb
  exact ekera_lemma7_unconditional ℓ m d hℓ hm hdlt
    (cresid ((d : ℤ) * j + 2 ^ m * k) (2 ^ (ℓ + m))) hgood

/-- The set of first-register outcomes `j` admitting a good pair (the count lemma's filter). -/
noncomputable def goodOutcomes (ℓ m d : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (ℓ + m))).filter (fun j => ∃ k : ℕ, k < 2 ^ ℓ ∧ EHGoodPair m ℓ d j k)

/-- A chosen good partner `k` for each good outcome `j`. -/
noncomputable def kPair (ℓ m d j : ℕ) : ℕ :=
  if h : ∃ k : ℕ, k < 2 ^ ℓ ∧ EHGoodPair m ℓ d j k then h.choose else 0

theorem kPair_good (ℓ m d j : ℕ) (hj : j ∈ goodOutcomes ℓ m d) :
    EHGoodPair m ℓ d j (kPair ℓ m d j) := by
  have hex : ∃ k : ℕ, k < 2 ^ ℓ ∧ EHGoodPair m ℓ d j k := (Finset.mem_filter.mp hj).2
  unfold kPair; rw [dite_eq_left hex]; exact hex.choose_spec.2

/-- **The EH single-run success floor `≥ 1/8`, on the paper's probability formula. **  The
    probability of observing some good pair in one run is `∑_{good j} ehProb(j, k_j) ≥ 1/8`:
    each good-`j` term is `≥ 2^{-(m+ℓ+2)}` (`ehProb_ge_of_good`), and there are `≥ 2^{ℓ+m-1}` good
    `j` (`count_good_pairs_lower_bound_general`), so the sum is
    `≥ 2^{ℓ+m-1}·2^{-(m+ℓ+2)} = 2^{-3} = 1/8`. -/
theorem ehShor_per_run_ge_eighth (ℓ m d : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d)
    (hdlt : d < 2 ^ m) :
    (1 / 8 : ℝ) ≤ ∑ j ∈ goodOutcomes ℓ m d, ehProb ℓ m d j (kPair ℓ m d j) := by
  have hcount : 2 ^ (ℓ + m - 1) ≤ (goodOutcomes ℓ m d).card :=
    count_good_pairs_lower_bound_general d m ℓ hm hd0 hdlt
  have hterm : ∀ j ∈ goodOutcomes ℓ m d,
      (2 : ℝ) ^ (-(ℓ + m + 2 : ℤ)) ≤ ehProb ℓ m d j (kPair ℓ m d j) :=
    fun j hj => ehProb_ge_of_good ℓ m d j (kPair ℓ m d j) hℓ hm hdlt (kPair_good ℓ m d j hj)
  have hnum : (1 / 8 : ℝ) = (2 : ℝ) ^ (ℓ + m - 1) * (2 : ℝ) ^ (-(↑ℓ + ↑m + 2 : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) (ℓ + m - 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show ((ℓ + m - 1 : ℕ) : ℤ) + (-(↑ℓ + ↑m + 2 : ℤ)) = -3 by omega]
    norm_num
  calc (1 / 8 : ℝ)
      = (2 : ℝ) ^ (ℓ + m - 1) * (2 : ℝ) ^ (-(↑ℓ + ↑m + 2 : ℤ)) := hnum
    _ ≤ ((goodOutcomes ℓ m d).card : ℝ) * (2 : ℝ) ^ (-(↑ℓ + ↑m + 2 : ℤ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hcount
    _ = ∑ _j ∈ goodOutcomes ℓ m d, (2 : ℝ) ^ (-(↑ℓ + ↑m + 2 : ℤ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ goodOutcomes ℓ m d, ehProb ℓ m d j (kPair ℓ m d j) := Finset.sum_le_sum hterm


#verify_clean ehProb_ge_of_good
#verify_clean ehShor_per_run_ge_eighth

end FormalRV.Shor.EkeraHastad.EkeraEndToEnd

