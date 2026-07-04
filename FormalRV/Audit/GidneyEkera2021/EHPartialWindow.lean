/-
  FormalRV.Audit.GidneyEkera2021.EHPartialWindow — VARIABLE-WIDTH (partial final) exponent windows.
  ═══════════════════════════════════════════════════════════════════════════════════════════════

  THE concrete GE2021 width gap.  The exact-window success capstone (`EHTwoBaseFoldSuccess`) requires
  `wE ∣ (ℓ+m)` and `wE ∣ ℓ`, so the exponent registers tile into full `wE`-bit windows.  But GE2021
  scans `gexp ∈ {4,5,6}` (main.tex l.1082), and for real parameters `wE ∤ (ℓ+m)` / `wE ∤ ℓ`, so the
  LAST exponent window is PARTIAL.  Register PADDING (round out to `nE1·wE > ℓ+m` full windows) was
  correctly REJECTED — it widens the coherent QFT and moves the QPE good outcomes off the low-bit
  `goodPairControls` set (see `EHTwoBaseFoldSuccess` round-48 finding).  So the last window must have
  width `min wE remaining`, keeping the exponent register at EXACTLY its bit-length.

  This file lands the ARITHMETIC CORE: a VARIABLE-WIDTH windowed digit expansion and the multiplicative
  windowed-exponentiation identity over a width SCHEDULE `w : ℕ → ℕ` (generalizing
  `WindowedArith.windowed_expansion` / `windowed_exp` from a fixed width `wE` to `[wE, …, wE, wE_last]`),
  plus the partial-window width schedule and the fact that it keeps the register at exactly `L` bits.

  Kernel-clean: no `sorry`/`native_decide`/new axioms.
-/
import FormalRV.Arithmetic.Windowed.WindowedArith
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHPartialWindow

open scoped BigOperators

/-- The prefix sum of the window widths: the bit-offset of window `j` under the width schedule `w`. -/
def prefixW (w : ℕ → ℕ) (j : ℕ) : ℕ := ∑ k ∈ Finset.range j, w k

theorem prefixW_succ (w : ℕ → ℕ) (j : ℕ) : prefixW w (j + 1) = prefixW w j + w j := by
  unfold prefixW; rw [Finset.sum_range_succ]

theorem prefixW_mono (w : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) : prefixW w m ≤ prefixW w n := by
  unfold prefixW
  apply Finset.sum_le_sum_of_subset
  intro k hk
  exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) h)

/-- The `j`-th VARIABLE-width window: the base-`2^(w j)` digit of `x` at bit-offset `prefixW w j`. -/
def windowV (w : ℕ → ℕ) (x j : ℕ) : ℕ := (x / 2 ^ prefixW w j) % 2 ^ w j

/-- A window lying fully below `P` is unaffected by taking `x mod 2^P` (masking the high bits). -/
theorem windowV_mod (w : ℕ → ℕ) (x P j : ℕ) (hle : prefixW w j + w j ≤ P) :
    windowV w (x % 2 ^ P) j = windowV w x j := by
  unfold windowV
  have hsplit : (2 : ℕ) ^ P = 2 ^ prefixW w j * 2 ^ (P - prefixW w j) := by
    rw [← pow_add]; congr 1; omega
  have h1 : x % 2 ^ P / 2 ^ prefixW w j = x / 2 ^ prefixW w j % 2 ^ (P - prefixW w j) := by
    rw [hsplit]; exact Nat.mod_mul_right_div_self x (2 ^ prefixW w j) (2 ^ (P - prefixW w j))
  rw [h1, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]

/-- **★★ The VARIABLE-WIDTH windowed digit expansion.**  Any `x < 2^(prefixW w n)` is the sum of its `n`
    windows of widths `w 0, …, w (n-1)`, each weighted by `2^(bit-offset)`.  Generalizes
    `WindowedArith.windowed_expansion` from a FIXED width to a width SCHEDULE — the register width is
    `prefixW w n = ∑ w k`, so a partial final window (`w (n-1) < wE`) keeps the register at EXACTLY the
    exponent bit-length (no padding).  Peel-high induction + `windowV_mod`. -/
theorem windowedExpansionV (w : ℕ → ℕ) :
    ∀ (n x : ℕ), x < 2 ^ prefixW w n →
      x = ∑ j ∈ Finset.range n, windowV w x j * 2 ^ prefixW w j
  | 0, x, hx => by
      simp only [prefixW, Finset.range_zero, Finset.sum_empty, pow_zero, Nat.lt_one_iff] at hx ⊢
      exact hx
  | n + 1, x, hx => by
    rw [prefixW_succ] at hx
    have hB : x % 2 ^ prefixW w n < 2 ^ prefixW w n := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hih := windowedExpansionV w n (x % 2 ^ prefixW w n) hB
    have hlow : ∀ j ∈ Finset.range n,
        windowV w (x % 2 ^ prefixW w n) j * 2 ^ prefixW w j = windowV w x j * 2 ^ prefixW w j := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [windowV_mod w x (prefixW w n) j (by rw [← prefixW_succ]; exact prefixW_mono w hj)]
    have htop : windowV w x n = x / 2 ^ prefixW w n := by
      unfold windowV
      exact Nat.mod_eq_of_lt (by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm (w n) (prefixW w n)]
        exact hx)
    have key : x % 2 ^ prefixW w n = ∑ j ∈ Finset.range n, windowV w x j * 2 ^ prefixW w j := by
      rw [hih]; exact Finset.sum_congr rfl hlow
    rw [Finset.sum_range_succ, ← key, htop]
    exact (Nat.mod_add_div' x (2 ^ prefixW w n)).symm

/-- **★★ The VARIABLE-WIDTH windowed exponentiation identity.**  `g^x` factors over the variable-width
    windows of `x`: each window contributes the partial multiplicand `g^(windowV·2^offset)`.  The
    multiplicative analogue of `windowedExpansionV`, generalizing `WindowedArith.windowed_exp` to a
    partial final window. -/
theorem windowedExpV (w : ℕ → ℕ) (n g x : ℕ) (hx : x < 2 ^ prefixW w n) :
    g ^ x = ∏ j ∈ Finset.range n, g ^ (windowV w x j * 2 ^ prefixW w j) := by
  conv_lhs => rw [windowedExpansionV w n x hx]
  symm
  exact Finset.prod_pow_eq_pow_sum _ _ _

/-- The MODULAR variable-width windowed exponentiation: multiplying the per-window partial multiplicands
    (each reduced mod `N`) computes `g^x mod N` under the width schedule — the partial-window analogue of
    `WindowedArith.windowed_exp_modProduct`. -/
theorem windowedExpV_modProduct (w : ℕ → ℕ) (n g N x : ℕ) (hx : x < 2 ^ prefixW w n) :
    (∏ j ∈ Finset.range n, g ^ (windowV w x j * 2 ^ prefixW w j) % N) % N = g ^ x % N := by
  rw [← Finset.prod_nat_mod, ← windowedExpV w n g x hx]

/-! ### The concrete partial-window width schedule. -/

/-- The partial-window width schedule: `nfull` full windows of width `wE`, then the remaining windows of
    width `wlast` (the last one has `wlast = min wE remaining`).  For a register of `L = nfull·wE + wlast`
    bits with `wlast ≤ wE`, this is `[wE, …, wE, wlast]`. -/
def partialWidths (wE nfull wlast : ℕ) : ℕ → ℕ := fun j => if j < nfull then wE else wlast

/-- **★ The partial-window schedule keeps the register at EXACTLY `nfull·wE + wlast` bits** (one partial
    final window), NOT padded to `(nfull+1)·wE`.  This is precisely why partial windows avoid the invalid
    register padding: `prefixW (partialWidths wE nfull wlast) (nfull+1) = nfull·wE + wlast = L`. -/
theorem prefixW_partialWidths (wE nfull wlast : ℕ) :
    prefixW (partialWidths wE nfull wlast) (nfull + 1) = nfull * wE + wlast := by
  unfold prefixW partialWidths
  rw [Finset.sum_range_succ, if_neg (lt_irrefl nfull)]
  congr 1
  rw [Finset.sum_congr rfl (fun j hj => if_pos (Finset.mem_range.mp hj)), Finset.sum_const,
      Finset.card_range, smul_eq_mul]

/-! ### Documentation — how the two-base residue and the one-pass reduced in-place theorem generalize.

    (1) TWO-BASE RESIDUE.  `EHTwoBaseFold.mulResidue_mixedSchedule_eq_twoBaseTarget` proves, for a FIXED
    width `wE`, that the mixed-schedule multiplicative residue over the concatenated exponent
    `x·(2^wE)^nE2 + y` equals `ehModexpGroupTarget g y_inv N x y = (g^x·y_inv^y) % N`, via
    `Finset.prod_range_add` (split at `nE2`) + `WindowedArith.windowed_exp` per base.  The VARIABLE-WIDTH
    generalization replaces `window wE`/`windowed_exp` by `windowV w`/`windowedExpV` above and the fixed
    schedule by two width sub-schedules `w₁` (for `x`, last window `min wE ((ℓ+m) mod wE)`) and `w₂` (for
    `y`, last window `min wE (ℓ mod wE)`) concatenated; `windowedExpV` on each base gives `g^x` and
    `y_inv^y`, and the product mod `N` is `ehModexpGroupTarget` verbatim — the ARITHMETIC is unchanged, only
    the digit widths vary.  `windowedExpV_modProduct` is the per-base modular core.

    (2) ONE-PASS REDUCED IN-PLACE.  `EHWindowInPlaceReduced.ehWindowInPlaceReduced` and its per-pass
    theorems are stated at a FIXED window width `wE` (the QROM lookup address is `wE` bits, `numWin·wM = bits`).
    Generalizing to partial windows requires: (a) the k-th pass reads a `w k`-bit lookup address (variable
    address width, so the lookup table has `2^(w k)` rows on pass `k`), (b) the per-pass residue step uses
    `windowV w e k` in place of `window wE e k`, (c) the register-width alignment (`liftedTwoRegQFT` /
    `goodPairControls`) uses the EXACT total `prefixW w₁ nE1 = ℓ+m` and `prefixW w₂ nE2 = ℓ` (this file's
    `prefixW_partialWidths`), NOT `nE1·wE`/`nE2·wE`.  Point (c) is what makes partial windows the correct
    fix rather than padding: the coherent QFT stays at width `ℓ+m` / `ℓ`, so the exact-window ≥1/8−error
    capstone's `groupFibre_width_bridge` applies at the true register widths. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.windowedExpansionV
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.windowedExpV
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.windowedExpV_modProduct
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.prefixW_partialWidths

end FormalRV.Audit.GidneyEkera2021.EHPartialWindow
