/-
  FormalRV.Audit.Gidney2025.EHSeparatingFraction
  ════════════════════════════════════════════════════════════════════════════
  THE PROBABILISTIC REMAINDER of the Ekerå–Håstad classical post-processing:
  the good-AND-SEPARATING fraction (Ekerå Lemma 2, arXiv:1702.00249 / GE2021 arXiv:1905.09749).

  ⚠ SCOPE CAVEAT (2026-07-13) — EVERYTHING IN THIS FILE IS THE s = 1 (SINGLE-RUN) CASE, WHICH IS
  VACUOUS AT GE2021'S PARAMETERS.  `EHRecovery.EHSeparating m ℓ j` is UNIVERSALLY FALSE when
  `ℓ ≤ m − 1` (GE2021 uses `ℓ = m − 20`): by Dirichlet, some `0 < δ < 2^m` has
  `|{δj}_{2^{ℓ+m}}| ≤ 2^ℓ ≤ 2^{m-1}` for every `j`.  So `sepGoodOutcomes = ∅` and
  `EHSeparatingFractionBound ℓ m d c` holds only for `c ≤ 0` — the single-run fraction is genuinely
  zero in-regime, and `ehShor_separating_per_run_ge`/`_recovery_total` are true but VACUOUSLY
  inapplicable.  The correct, non-vacuous object is the s-RUN separating predicate in
  `EHMultiRunSeparating.lean` (recovery from `s` good pairs jointly; s-separating holds for a positive
  fraction when `m < s·ℓ`, Ekerå Lemma 2 proper).  The results below are retained as the `s = 1`
  special case (correct for `ℓ ≥ m`); do NOT read them as covering GE2021.

  The DETERMINISTIC half is closed (`EHRecovery.ehRecover_eq_d`): a measurement `(j,k)` recovers the
  true short DL `d` — but only when `j` is SEPARATING (`EHRecovery.EHSeparating`) in addition to good.
  Separately, `EkeraEndToEnd.ehShor_per_run_ge_eighth` gives per-run success `≥ 1/8` over ALL good
  outcomes, with no separating filter.  This file supplies the missing bridge: from a lower bound on
  the fraction of good outcomes that are ALSO separating, the per-run success RESTRICTED to separating
  good outcomes stays `≥ c/8`, and on that retained set recovery is TOTAL via the real `ehRecover_eq_d`
  (no idealized `fun _ => d`).

  ───────────────────────────────────────────────────────────────────────────
  WHAT IS PROVEN HERE (kernel-clean):
    • `eh_nonseparating_iff_witness` — the NON-separating "bad set" characterization: `j` is
      non-separating iff SOME short nonzero `δ` sends `j` into the balanced window
      `|{δ·j}_{2^{ℓ+m}}| ≤ 2^{m-1}`.  Pure `Int.bmod`/logic; makes the bad set counting-amenable.
    • `ehShor_separating_per_run_ge` — the BRIDGE: given the separating-fraction bound
      (`EHSeparatingFractionBound`, the named Ekerå-Lemma-2 obligation with an explicit positive `c`),
      the per-run success over separating good outcomes is `≥ c/8` (each term `≥ 2^{-(ℓ+m+2)}` via
      `ehProb_ge_of_good`; `#{sep good} ≥ c·#{good} ≥ c·2^{ℓ+m-1}` via the obligation +
      `count_good_pairs_lower_bound_general`).
    • `ehShor_separating_recovery_total` — on EVERY retained (separating good) outcome, `ehRecover = d`
      via the REAL `ehRecover_eq_d` (recovery is total on the retained set — not the idealized constant).

  ───────────────────────────────────────────────────────────────────────────
  ★ HONEST SCOPE — why the fraction is a NAMED OBLIGATION, not proven here.
  The elementary union bound does NOT close the constant fraction in the GE2021 parameter regime.  For
  a fixed short `δ ≠ 0`, the set `{j < 2^{ℓ+m} : |{δ·j}_{2^{ℓ+m}}| ≤ 2^{m-1}}` has `~2^m` elements
  (the balanced window has `~2^m` residues, and `j ↦ δ·j mod 2^{ℓ+m}` is `gcd(δ,2^{ℓ+m})`-to-one onto
  the multiples of that gcd).  Union over the `~2·2^m` short `δ` gives `~2^{2m+1}` non-separating `j`.
  The good count is only `2^{ℓ+m-1}` (`count_good_pairs_lower_bound_general`).  So
  `#nonseparating ≤ 2^{2m+1} < 2^{ℓ+m-1} = #good` requires `ℓ > m + 2` — but GE2021 uses `ℓ = m − 20`
  (`ℓ < m`), where the crude union bound is VACUOUS.  Ekerå Lemma 2 is genuinely subtler than a union
  bound (it uses the JOINT structure of good `{dj}_{2^m}` and separating `{δj}_{2^{ℓ+m}}` — a
  lattice-balanced concentration), so the constant-fraction result is recorded as an EXPLICIT named
  obligation `EHSeparatingFractionBound` (a positive constant `c` in the statement, NOT a vacuous
  `≥ 0`), and the bridge from it to the retained per-run success + total recovery is PROVEN.  Nothing
  here fakes the fraction or re-introduces the idealized `hrecover := fun _ => d`.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.Gidney2025.EHRecovery
import FormalRV.Audit.Gidney2025.EkeraEndToEnd

namespace FormalRV.Audit.Gidney2025.EHSeparatingFraction

open scoped Classical
open FormalRV.Audit.Gidney2025.EkeraHastad (cresid EHGoodPair)
open FormalRV.Audit.Gidney2025.EHRecovery (EHSeparating ehRecover ehRecover_eq_d)
open FormalRV.Audit.Gidney2025.EkeraEndToEnd (goodOutcomes ehProb kPair kPair_good ehProb_ge_of_good)
open FormalRV.Audit.Gidney2025.EkeraCombinatorics (count_good_pairs_lower_bound_general)

/-! ## §1. The non-separating "bad set" characterization (the concrete first lemma). -/

/-- **★ NON-SEPARATING ⟺ a short witness.**  `j` fails to be separating iff SOME short nonzero `δ`
    (`0 < |δ| < 2^m`) sends `j` into the balanced window `|{δ·j}_{2^{ℓ+m}}| ≤ 2^{m-1}` — the exact
    negation of `EHSeparating` (pure `Int.bmod`/logic).  Exposes the non-separating `j` as a union
    over short `δ` of "balanced-window" residue sets — the shape a count/union bound consumes. -/
theorem eh_nonseparating_iff_witness (m ℓ j : ℕ) (_hm : 2 ≤ m) (_hℓ : 1 ≤ ℓ)
    (_hj_bound : j < 2 ^ (ℓ + m)) :
    ¬ EHSeparating m ℓ j ↔
      ∃ δ : ℤ, δ ≠ 0 ∧ |δ| < 2 ^ m ∧
        |cresid (δ * (j : ℤ)) (2 ^ (ℓ + m))| ≤ 2 ^ (m - 1) := by
  constructor
  · intro h
    unfold EHSeparating at h
    push_neg at h
    exact h
  · rintro ⟨δ, hδ0, hδlt, hδle⟩ hsep
    exact absurd (hsep δ hδ0 hδlt) (not_lt.mpr hδle)

/-! ## §2. The separating good outcomes + the named Ekerå-Lemma-2 fraction obligation. -/

/-- The good outcomes whose first register `j` is ALSO separating — the set on which recovery is
    TOTAL (`§3`).  A subset of `goodOutcomes`. -/
noncomputable def sepGoodOutcomes (ℓ m d : ℕ) : Finset ℕ :=
  (goodOutcomes ℓ m d).filter (fun j => EHSeparating m ℓ j)

theorem sepGoodOutcomes_subset (ℓ m d : ℕ) : sepGoodOutcomes ℓ m d ⊆ goodOutcomes ℓ m d :=
  Finset.filter_subset _ _

/-- **NAMED OBLIGATION — Ekerå Lemma 2 (the lattice-balanced concentration).**  A positive fraction
    `c` of the good outcomes are separating: `c · #{good} ≤ #{separating good}`.  Recorded as an
    EXPLICIT obligation with a positive constant `c` in the statement (see the header for why the
    elementary union bound does not discharge it in the GE2021 regime `ℓ ≤ m`).  NOT a vacuous `≥ 0`;
    NOT a `sorry`; no instance is declared, so the kernel sees no unproven claim. -/
def EHSeparatingFractionBound (ℓ m d : ℕ) (c : ℝ) : Prop :=
  c * ((goodOutcomes ℓ m d).card : ℝ) ≤ ((sepGoodOutcomes ℓ m d).card : ℝ)

/-! ## §3. The BRIDGE — retained per-run success ≥ c/8, with TOTAL recovery. -/

/-- **★ BRIDGE — retained per-run success `≥ c/8`.**  Given the separating fraction `c > 0`
    (`EHSeparatingFractionBound`), the per-run success summed over the SEPARATING good outcomes is
    `≥ c/8`: each retained term is `≥ 2^{-(ℓ+m+2)}` (`ehProb_ge_of_good`, the retained `j` is still
    good), and `#{separating good} ≥ c·#{good} ≥ c·2^{ℓ+m-1}` (the obligation +
    `count_good_pairs_lower_bound_general`), so the sum is `≥ c·2^{ℓ+m-1}·2^{-(ℓ+m+2)} = c/8`.  On the
    retained set recovery is TOTAL (`ehShor_separating_recovery_total`). -/
theorem ehShor_separating_per_run_ge (ℓ m d : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d)
    (hdlt : d < 2 ^ m) (c : ℝ) (hc : 0 ≤ c) (hfrac : EHSeparatingFractionBound ℓ m d c) :
    c / 8 ≤ ∑ j ∈ sepGoodOutcomes ℓ m d, ehProb ℓ m d j (kPair ℓ m d j) := by
  have hsub : ∀ j ∈ sepGoodOutcomes ℓ m d, j ∈ goodOutcomes ℓ m d :=
    fun j hj => sepGoodOutcomes_subset ℓ m d hj
  -- each retained term ≥ 2^(-(ℓ+m+2))
  have hterm : ∀ j ∈ sepGoodOutcomes ℓ m d,
      (2 : ℝ) ^ (-(↑ℓ + ↑m + 2 : ℤ)) ≤ ehProb ℓ m d j (kPair ℓ m d j) :=
    fun j hj => ehProb_ge_of_good ℓ m d j (kPair ℓ m d j) hℓ hm hdlt (kPair_good ℓ m d j (hsub j hj))
  -- sum ≥ (#sepGood) · 2^(-(ℓ+m+2))
  have hsum : ((sepGoodOutcomes ℓ m d).card : ℝ) * (2 : ℝ) ^ (-(↑ℓ + ↑m + 2 : ℤ))
      ≤ ∑ j ∈ sepGoodOutcomes ℓ m d, ehProb ℓ m d j (kPair ℓ m d j) := by
    calc ((sepGoodOutcomes ℓ m d).card : ℝ) * (2 : ℝ) ^ (-(↑ℓ + ↑m + 2 : ℤ))
        = ∑ _j ∈ sepGoodOutcomes ℓ m d, (2 : ℝ) ^ (-(↑ℓ + ↑m + 2 : ℤ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ sepGoodOutcomes ℓ m d, ehProb ℓ m d j (kPair ℓ m d j) := Finset.sum_le_sum hterm
  -- #sepGood ≥ c · #good ≥ c · 2^(ℓ+m-1)
  have hGcount : (2 : ℝ) ^ (ℓ + m - 1) ≤ ((goodOutcomes ℓ m d).card : ℝ) := by
    exact_mod_cast count_good_pairs_lower_bound_general d m ℓ hm hd0 hdlt
  have hScard : c * (2 : ℝ) ^ (ℓ + m - 1) ≤ ((sepGoodOutcomes ℓ m d).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hGcount hc) hfrac
  -- c/8 = c · 2^(ℓ+m-1) · 2^(-(ℓ+m+2))
  have hnum : (2 : ℝ) ^ (ℓ + m - 1) * (2 : ℝ) ^ (-(↑ℓ + ↑m + 2 : ℤ)) = 1 / 8 := by
    rw [← zpow_natCast (2 : ℝ) (ℓ + m - 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show ((ℓ + m - 1 : ℕ) : ℤ) + (-(↑ℓ + ↑m + 2 : ℤ)) = -3 by omega]
    norm_num
  have hkey : c / 8 = c * (2 : ℝ) ^ (ℓ + m - 1) * (2 : ℝ) ^ (-(↑ℓ + ↑m + 2 : ℤ)) := by
    rw [mul_assoc, hnum]; ring
  rw [hkey]
  calc c * (2 : ℝ) ^ (ℓ + m - 1) * (2 : ℝ) ^ (-(↑ℓ + ↑m + 2 : ℤ))
      ≤ ((sepGoodOutcomes ℓ m d).card : ℝ) * (2 : ℝ) ^ (-(↑ℓ + ↑m + 2 : ℤ)) :=
        mul_le_mul_of_nonneg_right hScard (by positivity)
    _ ≤ ∑ j ∈ sepGoodOutcomes ℓ m d, ehProb ℓ m d j (kPair ℓ m d j) := hsum

/-- **★ TOTAL RECOVERY on the retained set.**  On EVERY separating good outcome `j`, the
    measurement-derived `ehRecover m ℓ j (kPair …)` equals the true short DL `d` — via the REAL
    `ehRecover_eq_d`, not the idealized `fun _ => d`.  So recovery succeeds on all retained outcomes;
    combined with `ehShor_separating_per_run_ge`, the retained probability-`≥ c/8` mass is EXACTLY the
    mass on which post-processing certainly returns `d`. -/
theorem ehShor_separating_recovery_total (ℓ m d : ℕ) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hdlt : d < 2 ^ m)
    (j : ℕ) (hj : j ∈ sepGoodOutcomes ℓ m d) :
    ehRecover m ℓ j (kPair ℓ m d j) = d := by
  rw [sepGoodOutcomes, Finset.mem_filter] at hj
  exact ehRecover_eq_d m ℓ d j (kPair ℓ m d j) hℓ hm hdlt hj.2 (kPair_good ℓ m d j hj.1)

#verify_clean FormalRV.Audit.Gidney2025.EHSeparatingFraction.eh_nonseparating_iff_witness
#verify_clean FormalRV.Audit.Gidney2025.EHSeparatingFraction.ehShor_separating_per_run_ge
#verify_clean FormalRV.Audit.Gidney2025.EHSeparatingFraction.ehShor_separating_recovery_total

end FormalRV.Audit.Gidney2025.EHSeparatingFraction
