/-
  FormalRV.Audit.Gidney2025.RealModexpFoldWeldWrap
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- B1 (the WRAP identity) + the UNCONDITIONAL
  wrapping-regime value-correctness bound, replacing the FALSE no-wrap weld.

  ## The problem (B1)

  `RealModexpFoldWeld.circuitFold_within_deltaN` only holds in the NO-WRAP regime
  (`hnowrap : (s0 + Sum contribution) < trunc`), which is FALSE for real runs -- the
  runway accumulator wraps mod `trunc = N >> t`.  The FIX (paper-faithful, main.tex
  eq:deviated-sum / App. A loop4): the per-STEP-mod-trunc accumulator
  `apprAccM` (TruncatedDeviation.lean) has an UNCONDITIONAL deviation bound
  `modDev_apprAccM` -- NO no-wrap hypothesis.

  ## THE B1 WRAP IDENTITY (this file, PROVEN UNCONDITIONALLY)

  The circuit's fold value `foldValue s0 c W trunc = (s0 + Sum_{j<W} c j) % trunc`
  is a SINGLE FINAL `% trunc` of the total sum (RealModexpFoldWeld.circuitFold_eq_single_mod).
  The paper's accumulator `apprAccM s t N W` reduces mod `trunc = N>>t` at EACH step
  (`apprAccM_eq_foldl_range`).  These two folds AGREE:

      * `foldValue_zero_eq_apprAccM` (GENERIC):
          foldValue 0 (fun i => (s i % N) / 2^t) W (N/2^t) = apprAccM s t N W.
        The single-final-mod = per-step-mod identity (via `foldl_mod_modeq` +
        `apprAccM_lt`).  NO wrap hypothesis -- BOTH sides are `< trunc` and congruent
        mod `trunc`, so they are equal EVEN WHEN the untruncated sum wraps.

      * `foldValue_reduced_eq_apprAccM` (the `cReduced` instance): for a PRE-REDUCED
        table `c` with `c i < trunc` (exactly `cReduced_lt`), lifting `s i := c i * 2^t`
        gives `(s i % N) / 2^t = c i` (`lift_div_eq`), so
          foldValue 0 c W (N/2^t) = apprAccM (fun i => c i * 2^t) t N W.
        The addend truncation is BAKED INTO the table `c`; the circuit's per-step
        `% trunc` reband of these entries IS the paper's per-step `% (N>>t)` accumulate.

  The `* 2^t` scaling: `apprAccM ... * 2^t` is the shifted-back accumulator that
  `modDev_apprAccM` compares to the exact `exactAccN`.

  ## THE UNCONDITIONAL COMPOSE

  `circuitReducedFold_within_deltaN_uncond`: with NO no-wrap hypothesis, the WRAPPED
  `% trunc` accumulate of the reduced table (`foldValue 0 c W trunc`), shifted back by
  `2^t`, is within `Delta_N = W * 2^t` (`modDev N`) of the exact per-step-mod-`N`
  accumulate `exactAccN (fun i => c i * 2^t) N W`.  This is `modDev_apprAccM` transported
  onto the circuit fold via B1 -- an INEQUALITY, honest, and NON-VACUOUS in the genuine
  WRAP regime (`Sum c >= trunc`).

  Honest residual (NOT closed here): reaching `g^e mod N` from `exactAccN` requires the
  separate `mod L` vs per-step-`mod N` bridge (Assumption-1 / mod-L wraparound; cf.
  `Gidney25DeviationBridge.exactAccN_paperAddend_wrap`) -- `exactAccN` is `crtRawSum mod N`,
  and `g^e mod N = crtRawSum mod L mod N`.  This file closes the WRAP arrow of the value
  chain (B1 + Delta_N), NOT the mod-L reconstruction.

  ## Reuse (per the REUSE & MODULARITY gate)
  REUSES, does NOT re-derive:
    * `foldValue` (RealModexpFoldWeld) -- the circuit single-final-mod fold value.
    * `apprAccM` / `exactAccN` / `apprAccM_lt` / `modDev_apprAccM` (TruncatedDeviation) --
      the paper's per-step-mod accumulator + its UNCONDITIONAL Delta_N bound.
    * `apprAccM_eq_foldl_range` / `foldl_mod_modeq` / `list_map_range_sum`
      (Gidney25DeviationBridge / Gidney25ModexpExact) -- the foldl form + per-step-mod =
      single-final-mod congruence.
  NEW facts are stated GENERIC (any summand `s` / reduced table `c`, any `t N W`) so any
  loop fold reuses them.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only comments.
-/
import FormalRV.Audit.Gidney2025.Modexp.Fold.RealModexpFoldWeld
import FormalRV.Shor.CFS.Gidney25DeviationBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpFoldWeldWrap

open scoped BigOperators
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealModexpFoldWeld

/-! ## 1. Lifting a pre-reduced entry through `>> t`. -/

/-- **Lift: a pre-reduced entry `c < N>>t` survives the `* 2^t`, `mod N`, `>> t` round-trip.**
    `(c * 2^t % N) / 2^t = c` when `c < N / 2^t` (and `2^t <= N`).  This is why setting the
    paper summand `s i := c i * 2^t` for a PRE-REDUCED table `c` (each `c i < trunc = N>>t`,
    exactly `cReduced_lt`) makes `apprAccM`'s per-step `(s i % N)/2^t` reproduce `c i`. -/
theorem lift_div_eq (t N c : ℕ) (h2tN : 2 ^ t ≤ N) (hc : c < N / 2 ^ t) :
    (c * 2 ^ t % N) / 2 ^ t = c := by
  have h2t : 0 < 2 ^ t := Nat.two_pow_pos t
  have hlt : c * 2 ^ t < N := by
    calc c * 2 ^ t < (N / 2 ^ t) * 2 ^ t := (Nat.mul_lt_mul_right h2t).2 hc
      _ ≤ N := Nat.div_mul_le_self N (2 ^ t)
  rw [Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ h2t]

/-! ## 2. THE B1 WRAP IDENTITY: single-final-mod `foldValue` = per-step-mod `apprAccM`. -/

/-- **★★ B1 (THE WRAP IDENTITY), generic ★★.**  The circuit's SINGLE-FINAL-`% trunc` fold
    value equals the paper's PER-STEP-`% trunc` accumulator `apprAccM` (`trunc = N>>t`):

        foldValue 0 (fun i => (s i % N) / 2^t) W (N / 2^t) = apprAccM s t N W.

    UNCONDITIONAL -- NO no-wrap hypothesis.  Both sides are `< trunc` (`apprAccM_lt`) and
    congruent mod `trunc` (`foldl_mod_modeq` on the per-step-mod foldl form of `apprAccM`,
    `apprAccM_eq_foldl_range`), so they are EQUAL even when the untruncated sum
    `Sum (s i % N)/2^t` exceeds `trunc` (the genuine WRAP regime).  This is the honest content
    of "the circuit `% trunc` reband IS the paper `% (N>>t)` accumulate": the per-step wrap the
    old no-wrap weld could not model is exactly `apprAccM`'s per-step mod, and it lands the same
    value as the circuit's collapsed single-final mod. -/
theorem foldValue_zero_eq_apprAccM (s : ℕ → ℕ) (t N W : ℕ) (hM : 0 < N / 2 ^ t) :
    foldValue 0 (fun i => (s i % N) / 2 ^ t) W (N / 2 ^ t) = apprAccM s t N W := by
  rw [apprAccM_eq_foldl_range]
  unfold foldValue
  -- per-step-mod foldl is congruent mod trunc to the plain sum of contributions
  have hcong := foldl_mod_modeq (N / 2 ^ t) (fun i => (s i % N) / 2 ^ t) (List.range W) 0
  -- the foldl stays below trunc (it IS apprAccM in foldl form)
  have hlt : (List.range W).foldl
      (fun acc i => (acc + (s i % N) / 2 ^ t) % (N / 2 ^ t)) 0 < N / 2 ^ t := by
    have := apprAccM_lt s t N hM W
    rw [apprAccM_eq_foldl_range] at this
    exact this
  have hsum := list_map_range_sum W (fun i => (s i % N) / 2 ^ t)
  rw [Nat.zero_add] at hcong ⊢
  rw [hsum] at hcong
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hcong
  omega

/-- **★★ B1 for the PRE-REDUCED table `c` (the `cReduced` instance) ★★.**  For any table `c`
    with every entry `c i < trunc = N>>t` (exactly `RealModexpReducedTable.cReduced_lt`), the
    circuit's single-final-mod fold of the reduced entries equals the paper accumulator on the
    lifted summand `s i := c i * 2^t`:

        foldValue 0 c W (N / 2^t) = apprAccM (fun i => c i * 2^t) t N W.

    The addend truncation is BAKED INTO `c`; `lift_div_eq` shows `apprAccM`'s internal
    `(c i * 2^t % N)/2^t` recovers `c i`, so `apprAccM` accumulates exactly the `cReduced`
    entries per-step-mod `trunc`.  UNCONDITIONAL (no no-wrap). -/
theorem foldValue_reduced_eq_apprAccM (c : ℕ → ℕ) (t N W : ℕ) (h2tN : 2 ^ t ≤ N)
    (hM : 0 < N / 2 ^ t) (hc : ∀ i, c i < N / 2 ^ t) :
    foldValue 0 c W (N / 2 ^ t) = apprAccM (fun i => c i * 2 ^ t) t N W := by
  have hs := foldValue_zero_eq_apprAccM (fun i => c i * 2 ^ t) t N W hM
  have hfun : (fun i => ((c i * 2 ^ t) % N) / 2 ^ t) = c := by
    funext i; exact lift_div_eq t N (c i) h2tN (hc i)
  rw [hfun] at hs
  exact hs

/-! ## 3. THE UNCONDITIONAL WRAP-REGIME DEVIATION BOUND. -/

/-- **★★★ UNCONDITIONAL WRAPPING-REGIME VALUE-CORRECTNESS (Delta_N) ★★★.**  With NO no-wrap
    hypothesis, the WRAPPED `% trunc` accumulate of the pre-reduced table `c` (`foldValue 0 c W
    trunc`, `trunc = N>>t`), shifted back by `2^t`, deviates from the EXACT per-step-mod-`N`
    accumulate `exactAccN (fun i => c i * 2^t) N W` by at most `Delta_N = W * 2^t`:

        modDev N (exactAccN (fun i => c i * 2^t) N W) (foldValue 0 c W (N/2^t) * 2^t) <= W * 2^t.

    This is `modDev_apprAccM` (eq:deviated-sum, UNCONDITIONAL) transported onto the CIRCUIT fold
    via the B1 identity `foldValue_reduced_eq_apprAccM`.  It REPLACES the false no-wrap weld:
    the bound is an INEQUALITY that holds in the GENUINE WRAP regime (`Sum c >= trunc`), NOT only
    when the sum stays below `trunc`.  The only side conditions are the honest analytic ones
    (`0 < N`, `2^t <= N`, `c i < trunc` = `cReduced_lt`).

    Honest residual: `exactAccN` is `crtRawSum mod N` (per-step mod N); reaching `g^e mod N`
    needs the separate mod-L reconstruction bridge -- NOT part of this WRAP arrow. -/
theorem circuitReducedFold_within_deltaN_uncond (c : ℕ → ℕ) (t N W : ℕ)
    (hN : 0 < N) (h2tN : 2 ^ t ≤ N) (hc : ∀ i, c i < N / 2 ^ t) :
    modDev N (exactAccN (fun i => c i * 2 ^ t) N W)
      (foldValue 0 c W (N / 2 ^ t) * 2 ^ t) ≤ W * 2 ^ t := by
  have hM : 0 < N / 2 ^ t := Nat.div_pos h2tN (Nat.two_pow_pos t)
  rw [foldValue_reduced_eq_apprAccM c t N W h2tN hM hc]
  exact modDev_apprAccM (fun i => c i * 2 ^ t) N t hN h2tN W

/-! ## 4. NON-VACUITY in the GENUINE WRAP regime (`Sum c >= trunc`).

    The case the old no-wrap weld could NOT cover: `N = 8`, `t = 0` (`trunc = 8`), constant
    reduced table `c i = 3 < 8`, `W = 5` steps.  The untruncated sum is `3*5 = 15 >= 8 = trunc`
    (GENUINE WRAP), yet:
      * `foldValue 0 c 5 8 = 15 % 8 = 7`  (the circuit banded value),
      * `foldValue != 15`  (the wrap ACTUALLY bit -- `hnowrap` FAILS: `15 >= 8`),
      * the Delta_N bound holds on the SAME object.
    NON-DEGENERATE: nonzero banded residue `7`, sum strictly exceeds `trunc`, bound bites. -/

/-- The wrap-witness reduced table entries `c i = 3 < trunc = 8` (the `hc` side-condition). -/
theorem wrapWit_hc : ∀ i : ℕ, (fun _ : ℕ => (3 : ℕ)) i < 8 / 2 ^ 0 := by
  intro i; show (3 : ℕ) < 8 / 2 ^ 0; decide

/-- **★ NON-VACUITY (GENUINE WRAP regime, the case the no-wrap weld cannot reach).**  With
    `N = 8`, `t = 0`, `c i = 3`, `W = 5`: the untruncated sum `15 >= 8 = trunc` (WRAP), the
    circuit fold value is the banded `7 != 15`, and the UNCONDITIONAL Delta_N bound holds on the
    literal `foldValue`.  Confirms `circuitReducedFold_within_deltaN_uncond` is non-vacuous
    exactly where the old `hnowrap` fails.  Kernel-checked. -/
theorem foldWeldWrap_nonvacuity :
    (8 : ℕ) ≤ (Finset.range 5).sum (fun _ : ℕ => (3 : ℕ))
    ∧ foldValue 0 (fun _ => 3) 5 8 = 7
    ∧ foldValue 0 (fun _ => 3) 5 8 ≠ (Finset.range 5).sum (fun _ : ℕ => (3 : ℕ))
    ∧ modDev 8 (exactAccN (fun _ => 3 * 2 ^ 0) 8 5)
        (foldValue 0 (fun _ => 3) 5 8 * 2 ^ 0) ≤ 5 * 2 ^ 0 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact circuitReducedFold_within_deltaN_uncond (fun _ => 3) 0 8 5 (by decide) (by decide) wrapWit_hc

/-! ## Verifier gate: all headlines sorry-free and axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean lift_div_eq
#verify_clean foldValue_zero_eq_apprAccM
#verify_clean foldValue_reduced_eq_apprAccM
#verify_clean circuitReducedFold_within_deltaN_uncond
#verify_clean wrapWit_hc
#verify_clean foldWeldWrap_nonvacuity

end FormalRV.Audit.Gidney2025.RealModexpFoldWeldWrap
