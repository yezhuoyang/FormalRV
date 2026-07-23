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
import FormalRV.Arithmetic.Windowed.WindowedExpStep
import FormalRV.Arithmetic.Windowed.WindowedExpWellTyped
import FormalRV.Arithmetic.Windowed.WindowedExpInPlaceQ
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EkeraHastadFaithfulOracleWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHPartialWindow

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)
-- Round 62: broadened to mirror `WindowedExpInPlaceQ`'s environment so the variable-width step
-- port re-uses the exact copy/lookup/decode/adder API (bare `Gate.applyNat`, `copyWindowAt`, …).
open FormalRV.Shor.WindowedCircuit
open FormalRV.BQAlgo
open FormalRV.Framework
open FormalRV.Shor.WindowedArith (window window_lt)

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

/-! ### Deliverable A (round 58) — the TRUE partial-window schedule, with NO zero-width dummy window.
    `partialWidths … (nfull+1)` above always consumes a final slot; if `L % wE = 0` that slot is zero-width
    (a dummy circuit pass).  `widthsOf`/`numWindows` fix this: the partial last window exists ONLY when
    `L % wE ≠ 0`, every consumed width is positive and `≤ wE`, and the exact-window case is recovered. -/

/-- The width of the (partial) final window: `L % wE` (present only when nonzero). -/
def lastWidth (L wE : ℕ) : ℕ := L % wE

/-- The number of FULL `wE`-windows. -/
def numFull (L wE : ℕ) : ℕ := L / wE

/-- The number of consumed windows: `L / wE` full windows, plus one partial iff `L % wE ≠ 0`. -/
def numWindows (L wE : ℕ) : ℕ := L / wE + (if L % wE = 0 then 0 else 1)

/-- The window-width schedule: full windows `wE` for `j < L / wE`, then the partial `L % wE`.  Consumed only
    up to `numWindows L wE`, so the trailing `L % wE` slot is used iff it is nonzero. -/
def widthsOf (L wE : ℕ) : ℕ → ℕ := fun j => if j < L / wE then wE else L % wE

/-- **★★ The true schedule keeps the register at EXACTLY `L` bits** (no padding, no dummy window). -/
theorem prefixW_widthsOf (L wE : ℕ) (_hwE : 0 < wE) :
    prefixW (widthsOf L wE) (numWindows L wE) = L := by
  unfold prefixW widthsOf numWindows
  by_cases h : L % wE = 0
  · rw [if_pos h, Nat.add_zero,
        Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_range.mp hk)),
        Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  · rw [if_neg h, Finset.sum_range_succ, if_neg (lt_irrefl _),
        Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_range.mp hk)),
        Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
    exact Nat.div_add_mod L wE

/-- **★ Every consumed window width is positive and `≤ wE`** — so no zero-width circuit pass. -/
theorem widthsOf_pos_le (L wE : ℕ) (hwE : 0 < wE) (k : ℕ) (hk : k < numWindows L wE) :
    0 < widthsOf L wE k ∧ widthsOf L wE k ≤ wE := by
  unfold widthsOf
  by_cases hkf : k < L / wE
  · rw [if_pos hkf]; exact ⟨hwE, le_refl _⟩
  · rw [if_neg hkf]
    have hmod : L % wE ≠ 0 := by
      by_contra hc
      unfold numWindows at hk; rw [if_pos hc, Nat.add_zero] at hk; omega
    exact ⟨Nat.pos_of_ne_zero hmod, le_of_lt (Nat.mod_lt L hwE)⟩

/-- **★ Exact-window recovery**: when `wE ∣ L`, there is no partial window (`numWindows = L / wE`, all widths `wE`). -/
theorem widthsOf_exact (L wE : ℕ) (_hwE : 0 < wE) (hdvd : wE ∣ L) :
    numWindows L wE = L / wE ∧ ∀ k, k < L / wE → widthsOf L wE k = wE := by
  have h : L % wE = 0 := by obtain ⟨c, rfl⟩ := hdvd; exact Nat.mul_mod_right wE c
  refine ⟨by unfold numWindows; rw [if_pos h, Nat.add_zero], fun k hk => ?_⟩
  unfold widthsOf; rw [if_pos hk]

/-! ### Deliverable B (round 58) — the VARIABLE-WIDTH two-base residue THEOREM.  The mixed schedule over the
    concatenated two-register exponent `x·2^LY + y` (low `y`-windows then high `x`-windows, each of possibly
    different width) computes the EH group target `(g^x·y_inv^y) % N` — the partial-window analogue of
    `EHTwoBaseFold.mulResidue_mixedSchedule_eq_twoBaseTarget`, now a THEOREM (not documentation). -/

/-- The concatenated width schedule: the `y`-register widths `wY` on the low `nY` windows, then the
    `x`-register widths `wX` on the high windows. -/
def concatWidths (wY wX : ℕ → ℕ) (nY : ℕ) : ℕ → ℕ := fun k => if k < nY then wY k else wX (k - nY)

theorem prefixW_concat_low (wY wX : ℕ → ℕ) (nY k : ℕ) (hk : k ≤ nY) :
    prefixW (concatWidths wY wX nY) k = prefixW wY k := by
  unfold prefixW concatWidths
  exact Finset.sum_congr rfl (fun i hi => by rw [Finset.mem_range] at hi; rw [if_pos (by omega)])

theorem prefixW_concat_high (wY wX : ℕ → ℕ) (nY j : ℕ) :
    prefixW (concatWidths wY wX nY) (nY + j) = prefixW wY nY + prefixW wX j := by
  unfold prefixW concatWidths
  rw [Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl (fun i hi => by rw [Finset.mem_range] at hi; rw [if_pos hi])
  · exact Finset.sum_congr rfl (fun i _ => by
      rw [if_neg (by omega), show nY + i - nY = i from by omega])

/-- The LOW windows of the concatenated exponent `x·2^LY + y` (below `nY`) are the windows of `y`. -/
theorem windowV_concat_low (wY wX : ℕ → ℕ) (nY x y k : ℕ) (hkY : k < nY)
    (hy : y < 2 ^ prefixW wY nY) :
    windowV (concatWidths wY wX nY) (x * 2 ^ prefixW wY nY + y) k = windowV wY y k := by
  have hle : prefixW wY k + wY k ≤ prefixW wY nY := by rw [← prefixW_succ]; exact prefixW_mono wY hkY
  have hmod : (x * 2 ^ prefixW wY nY + y) % 2 ^ prefixW wY nY = y := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  have key : windowV wY (x * 2 ^ prefixW wY nY + y) k = windowV wY y k := by
    rw [← windowV_mod wY (x * 2 ^ prefixW wY nY + y) (prefixW wY nY) k hle, hmod]
  unfold windowV at key ⊢
  rw [prefixW_concat_low wY wX nY k (by omega),
      show concatWidths wY wX nY k = wY k from by unfold concatWidths; rw [if_pos hkY]]
  exact key

/-- The HIGH windows of the concatenated exponent `x·2^LY + y` (at `nY+j`) are the windows of `x`. -/
theorem windowV_concat_high (wY wX : ℕ → ℕ) (nY x y j : ℕ) (hy : y < 2 ^ prefixW wY nY) :
    windowV (concatWidths wY wX nY) (x * 2 ^ prefixW wY nY + y) (nY + j) = windowV wX x j := by
  have hdiv : (x * 2 ^ prefixW wY nY + y) / 2 ^ (prefixW wY nY + prefixW wX j) = x / 2 ^ prefixW wX j := by
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    congr 1
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hy, Nat.zero_add]
  unfold windowV
  rw [prefixW_concat_high wY wX nY j,
      show concatWidths wY wX nY (nY + j) = wX j from by
        unfold concatWidths; rw [if_neg (by omega), show nY + j - nY = j from by omega],
      hdiv]

/-- The variable-width mixed base schedule: `y_inv` on the low `nY` windows, `g` on the high windows, each
    weighted by `2^(bit-offset)` — the offset is `prefixW wC k` for the low part and `prefixW wC k − prefixW
    wC nY` (= the `x`-register offset) for the high part. -/
def mixedScheduleV (g y_inv : ℕ) (wC : ℕ → ℕ) (nY : ℕ) : ℕ → ℕ :=
  fun k => if k < nY then y_inv ^ (2 ^ prefixW wC k) else g ^ (2 ^ (prefixW wC k - prefixW wC nY))

/-- The variable-width multiplicative per-window residue recurrence (mod `N`). -/
def mulResidueV (wC scheduleV : ℕ → ℕ) (N e : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (mulResidueV wC scheduleV N e k * (scheduleV k) ^ windowV wC e k) % N

theorem mulResidueV_eq_prod_mod (wC scheduleV : ℕ → ℕ) (N e t : ℕ) :
    mulResidueV wC scheduleV N e t % N
      = (∏ k ∈ Finset.range t, (scheduleV k) ^ windowV wC e k) % N := by
  induction t with
  | zero => simp [mulResidueV]
  | succ t ih =>
    show (mulResidueV wC scheduleV N e t * (scheduleV t) ^ windowV wC e t % N) % N = _
    rw [Nat.mod_mod, Finset.prod_range_succ, Nat.mul_mod, ih, ← Nat.mul_mod]

/-- **★★★ Round 58 HEADLINE (reviewer Deliverable B) — the VARIABLE-WIDTH mixed-schedule residue IS the EH
    two-base group target.**  For width schedules `wY` (for `y`, `LY = prefixW wY nY` bits) and `wX` (for `x`),
    the mixed-schedule multiplicative residue over the concatenated exponent `x·2^LY + y` equals
    `ehModexpGroupTarget g y_inv N x y = (g^x·y_inv^y) % N` — proved for ANY window widths (in particular the
    exact `LX = ℓ+m`, `LY = ℓ` totals with partial final windows).  `Finset.prod_range_add` split at `nY` +
    `windowedExpV` per base + the `windowV_concat_low`/`_high` register-window lemmas. -/
theorem mulResidueV_mixedSchedule_eq_twoBaseTarget (wY wX : ℕ → ℕ) (nX nY g y_inv N x y : ℕ)
    (hN : 0 < N) (hnX : 0 < nX) (hy : y < 2 ^ prefixW wY nY) (hx : x < 2 ^ prefixW wX nX) :
    mulResidueV (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) N
        (x * 2 ^ prefixW wY nY + y) (nY + nX)
      = ehModexpGroupTarget g y_inv N x y := by
  have hlt : mulResidueV (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) N
      (x * 2 ^ prefixW wY nY + y) (nY + nX) < N := by
    obtain ⟨m, hm⟩ : ∃ m, nY + nX = m + 1 := ⟨nY + nX - 1, by omega⟩
    rw [hm]; exact Nat.mod_lt _ hN
  have hprod : (∏ k ∈ Finset.range (nY + nX),
        (mixedScheduleV g y_inv (concatWidths wY wX nY) nY k)
          ^ windowV (concatWidths wY wX nY) (x * 2 ^ prefixW wY nY + y) k)
      = y_inv ^ y * g ^ x := by
    rw [Finset.prod_range_add]
    congr 1
    · rw [windowedExpV wY nY y_inv y hy]
      refine Finset.prod_congr rfl (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      simp only [mixedScheduleV, if_pos hk]
      rw [windowV_concat_low wY wX nY x y k hk hy, ← pow_mul, prefixW_concat_low wY wX nY k (by omega)]
      congr 1; ring
    · rw [windowedExpV wX nX g x hx]
      refine Finset.prod_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      simp only [mixedScheduleV, if_neg (by omega : ¬ nY + j < nY)]
      rw [windowV_concat_high wY wX nY x y j hy, ← pow_mul, prefixW_concat_high wY wX nY j,
          prefixW_concat_low wY wX nY nY (le_refl _),
          show prefixW wY nY + prefixW wX j - prefixW wY nY = prefixW wX j from by omega]
      congr 1; ring
  rw [← Nat.mod_eq_of_lt hlt, mulResidueV_eq_prod_mod, hprod, ehModexpGroupTarget, Nat.mul_comm]

/-! ### Deliverable A (round 59) — the variable-width mixed INVERSE schedule and its self-inverse pairing
    (both forward and inverse schedules are needed by the reduced in-place multiply). -/

/-- `a^E · b^E ≡ 1 (mod N)` whenever `a·b ≡ 1` — the base-pairing at ANY exponent offset `E` (generalizes
    `EHWindowInPlaceFold.schedule_pow_inv_pairing` from `(2^wE)^k` to an arbitrary `E`). -/
theorem pow_inv_pairing_gen (a b N E : ℕ) (h : a * b % N = 1) : a ^ E * b ^ E % N = 1 := by
  have hN1 : N ≠ 1 := by rintro rfl; simp [Nat.mod_one] at h
  rw [← mul_pow, Nat.pow_mod, h, one_pow, Nat.one_mod_eq_one.mpr hN1]

/-- The variable-width mixed INVERSE schedule (the per-pass inverse of `mixedScheduleV`). -/
def mixedInvScheduleV (ginv y_inv_inv : ℕ) (wC : ℕ → ℕ) (nY : ℕ) : ℕ → ℕ :=
  fun k => if k < nY then y_inv_inv ^ (2 ^ prefixW wC k) else ginv ^ (2 ^ (prefixW wC k - prefixW wC nY))

/-- **★ Deliverable A — the variable-width mixed schedule is SELF-INVERSE mod `N` at every window** (from the
    two base pairings `g·ginv ≡ 1` and `y_inv·y_inv_inv ≡ 1`), at ANY window offset `2^(prefixW wC k)` — the
    pairing the reduced in-place multiply's forward/inverse pass needs. -/
theorem mixedScheduleV_pairing (g ginv y_inv y_inv_inv : ℕ) (wC : ℕ → ℕ) (nY N : ℕ)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1) (k : ℕ) :
    mixedScheduleV g y_inv wC nY k * mixedInvScheduleV ginv y_inv_inv wC nY k % N = 1 := by
  simp only [mixedScheduleV, mixedInvScheduleV]
  by_cases hk : k < nY
  · rw [if_pos hk, if_pos hk]; exact pow_inv_pairing_gen y_inv y_inv_inv N (2 ^ prefixW wC k) hyi
  · rw [if_neg hk, if_neg hk]
    exact pow_inv_pairing_gen g ginv N (2 ^ (prefixW wC k - prefixW wC nY)) hgg

/-! ### Deliverable B/C (round 59) — CROSSING INTO THE SYNTACTIC GATE: the variable-OFFSET exponent-window copy
    places the variable-width digit `windowV w e k` into the lookup address, on a FIXED footprint. -/

/-- Bit `i` (`i < w k`) of the variable window `windowV w e k` is bit `prefixW w k + i` of `e`. -/
theorem windowV_testBit (w : ℕ → ℕ) (e k i : ℕ) (hi : i < w k) :
    (windowV w e k).testBit i = e.testBit (prefixW w k + i) := by
  unfold windowV
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow,
      Nat.add_comm i (prefixW w k)]

/-- **★★★ Round 59 — the SYNTACTIC variable-OFFSET exponent-window copy places `windowV w e k` into the lookup
    address.**  `copyWindowAt (w k) (eBase + prefixW w k) 0 wM` is the FIXED-footprint copy that reads the
    `k`-th window's `w k` bits from the exponent register at OFFSET `prefixW w k` (as LOCAL window `0`, so the
    data layout does NOT shift per pass) into address bits `[wM, wM + w k)`.  On any clean-address branch that
    encodes `e` at `eBase`, address bit `wM + i` becomes exactly `(windowV w e k).testBit i` — a `Gate.applyNat`
    theorem (crosses into the circuit layer) reducing the variable-OFFSET lookup-address digit to the
    variable-width arithmetic `windowV`.  Reuses `copyWindowAt_copies` + `copyWindowAt_ctrl_ne`; the unused
    address bits `[wM + w k, …)` are never written, so the footprint is stable across passes. -/
theorem copyWindowAtV_places_windowV (w : ℕ → ℕ) (k wM eBase e : ℕ) (f : Nat → Bool)
    (hsrc : 2 * (wM + w k) ≤ eBase + prefixW w k)
    (hclean : ∀ i, i < w k → f (ulookup_address_idx (wM + i)) = false)
    (henc : ∀ i, i < w k → f (eBase + prefixW w k + i) = e.testBit (prefixW w k + i))
    (i : ℕ) (hi : i < w k) :
    FormalRV.BQAlgo.Gate.applyNat (copyWindowAt (w k) (eBase + prefixW w k) 0 wM) f
        (ulookup_address_idx (wM + i))
      = (windowV w e k).testBit i := by
  rw [copyWindowAt_copies (w k) (eBase + prefixW w k) 0 wM f
        (copyWindowAt_ctrl_ne (w k) (eBase + prefixW w k) 0 wM hsrc) hclean i hi,
      Nat.zero_mul, Nat.add_zero, henc i hi, windowV_testBit w e k i hi]

/-- `windowV w e k < 2^(w k)` (the lookup-address digit fits its `w k`-bit slot). -/
theorem windowV_lt (w : ℕ → ℕ) (e k : ℕ) : windowV w e k < 2 ^ w k :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- **★★ Round 60 Deliverable 0 — the UNUSED high address bits stay clean.**  The variable-offset exponent copy
    `copyWindowAt (w k) (eBase + prefixW w k) 0 wM` writes ONLY address bits `[wM, wM + w k)`; any higher address
    bit `ulookup_address_idx r` with `wM + w k ≤ r` is untouched (stays `false` if it was) — required for a FIXED
    `wEmax + wM`-bit lookup (the unused `[wM + w k, wM + wEmax)` bits do not corrupt the address). -/
theorem copyWindowAtV_clean_high (w : ℕ → ℕ) (k wM eBase : ℕ) (f : Nat → Bool) (r : ℕ)
    (hr : wM + w k ≤ r) (hf : f (ulookup_address_idx r) = false) :
    FormalRV.BQAlgo.Gate.applyNat (copyWindowAt (w k) (eBase + prefixW w k) 0 wM) f
        (ulookup_address_idx r) = false := by
  rw [copyWindowAt_frame (w k) (eBase + prefixW w k) 0 wM f (ulookup_address_idx r)
        (fun i hi => ulookup_address_idx_ne r (wM + i) (by omega)), hf]

/-! ### Round 60 Deliverable B — the variable-width reduced lookup table (robust to unused high address bits). -/

/-- The variable-width reduced-mod table: at concatenated address `addr = v + 2^wM·ek`, row `j` provides
    `(g_k^(ek mod 2^wk) · (2^wM)^j · v) mod N` — the exponent digit is masked to its `wk`-bit slot (`% 2^wk`), so
    unused HIGH address bits (`≥ wM + wk`) do NOT change the row.  The variable-width analogue of `expTableModN`. -/
def expTableModNV (g_k N wM wk j addr : ℕ) : ℕ :=
  (g_k ^ ((addr / 2 ^ wM) % 2 ^ wk) * (2 ^ wM) ^ j * (addr % 2 ^ wM)) % N

/-- **★ Round 60 Deliverable B — the table row at a concatenated address.** -/
theorem expTableModNV_row (g_k N wM wk j v ek : ℕ) (hv : v < 2 ^ wM) :
    expTableModNV g_k N wM wk j (v + 2 ^ wM * ek) = (g_k ^ (ek % 2 ^ wk) * (2 ^ wM) ^ j * v) % N := by
  unfold expTableModNV
  rw [show (v + 2 ^ wM * ek) / 2 ^ wM = ek from by
        rw [Nat.mul_comm, Nat.add_mul_div_right v ek (Nat.two_pow_pos wM), Nat.div_eq_of_lt hv,
            Nat.zero_add],
      show (v + 2 ^ wM * ek) % 2 ^ wM = v from by
        rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]

/-- **★★ Round 60 Deliverable B — the table row at the ACTUAL variable-width digit** `windowV w e k`: the
    exponent address `windowV w e k` (`< 2^(w k)`) yields exactly `(g_k^(windowV w e k) · (2^wM)^j · v) mod N`,
    the variable-width multiplicand the reduced in-place pass adds. -/
theorem expTableModNV_row_windowV (g_k N wM j v : ℕ) (w : ℕ → ℕ) (e k : ℕ) (hv : v < 2 ^ wM) :
    expTableModNV g_k N wM (w k) j (v + 2 ^ wM * windowV w e k)
      = (g_k ^ windowV w e k * (2 ^ wM) ^ j * v) % N := by
  rw [expTableModNV_row g_k N wM (w k) j v (windowV w e k) hv, Nat.mod_eq_of_lt (windowV_lt w e k)]

/-! ### Round 60 Deliverable A — the SYNTACTIC variable-offset exponent-window step, on a STABLE footprint. -/

/-- **★★ Round 60 Deliverable A — the variable-offset exponent-window step.**  Same 5-gate shape as
    `WindowedExpStep.expWindowStepOf`, but: the exponent window is copied as `copyWindowAt wk (eBase + eOff) 0 wM`
    (width `wk`, source offset `eOff`, LOCAL window `0` — NO per-pass layout shift); the lookup uses the FIXED
    width `wEmax + wM` (address workspace stable across passes, unused high bits clean); `q_start`/`yBase`/`eBase`
    are passed in (NOT recomputed as `1 + 2·(wk+wM)`), so the data footprint does not move. -/
def expWindowStepOfAt (A : FormalRV.BQAlgo.Adder) (wEmax wk wM : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase eOff j : Nat) : FormalRV.Framework.Gate :=
  FormalRV.Framework.Gate.seq (FormalRV.Framework.Gate.seq (FormalRV.Framework.Gate.seq
    (FormalRV.Framework.Gate.seq
      (copyWindowAt wM yBase j 0)
      (copyWindowAt wk (eBase + eOff) 0 wM))
    (lookupAddAtOf A (wEmax + wM) bits T bits q_start))
    (copyWindowAt wk (eBase + eOff) 0 wM))
    (copyWindowAt wM yBase j 0)

/-- **★★ Round 60/61 Deliverable A/0 — the variable-offset step is WELL-TYPED** on `dim` qubits (given the
    standard copy wire bounds and the lookup-add well-typedness).  A real theorem about the new syntactic `Gate`.
    The contract now carries `hwk : wk ≤ wEmax` (round 61): the `wk` copied exponent-address bits `[wM, wM + wk)`
    lie inside the FIXED lookup address region `[0, wEmax + wM)`, so the copy never writes beyond the lookup. -/
theorem expWindowStepOfAt_wellTyped (A : FormalRV.BQAlgo.Adder) (wEmax wk wM : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase eOff j dim : Nat) (h0 : 0 < dim) (hwk : wk ≤ wEmax)
    (hMulSrc : ∀ i, i < wM → yBase + j * wM + i < dim)
    (hMulAddr : ∀ i, i < wM → 1 + 2 * (0 + i) < yBase)
    (hExpSrc : ∀ i, i < wk → (eBase + eOff) + 0 * wk + i < dim)
    (hExpAddr : ∀ i, i < wk → 1 + 2 * (wM + i) < eBase + eOff)
    (hLa : FormalRV.BQAlgo.Gate.WellTyped dim (lookupAddAtOf A (wEmax + wM) bits T bits q_start)) :
    FormalRV.BQAlgo.Gate.WellTyped dim
      (expWindowStepOfAt A wEmax wk wM T bits q_start yBase eBase eOff j) := by
  -- the exponent-address bits [wM, wM+wk) fit inside the fixed lookup region [0, wEmax+wM):
  have _hregion : ∀ i, i < wk → wM + i < wEmax + wM := fun i hi => by omega
  have hMul := copyWindowAt_wellTyped wM yBase j 0 dim h0 hMulSrc hMulAddr
  have hExp := copyWindowAt_wellTyped wk (eBase + eOff) 0 wM dim h0 hExpSrc hExpAddr
  exact ⟨⟨⟨⟨hMul, hExp⟩, hLa⟩, hExp⟩, hMul⟩

/-- **★ Round 61 — `copyWindowAt` depends only on `srcBase + j·w`.**  Window `j` from `srcBase` is window `0`
    from `srcBase + j·w` — the reindex that lets the variable-offset step meet the fixed-offset step. -/
theorem copyWindowAt_reindex (w srcBase j aOff : Nat) :
    copyWindowAt w srcBase j aOff = copyWindowAt w (srcBase + j * w) 0 aOff := by
  unfold copyWindowAt
  congr 1
  funext g i
  congr 3
  omega

/-- **★★ Round 61 — the variable-offset step GENERALIZES the fixed-offset step.**  At exact widths
    (`wEmax = wk = wE`, `eOff = k·wE`), `expWindowStepOfAt` is DEFINITIONALLY `WindowedExpStep.expWindowStepOf`
    (the exp window is copied from the same wires).  So the new step's action reduces to the proven one. -/
theorem expWindowStepOfAt_exact_eq (A : FormalRV.BQAlgo.Adder) (wE wM : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase k j : Nat) :
    expWindowStepOfAt A wE wE wM T bits q_start yBase eBase (k * wE) j
      = expWindowStepOf A wE wM T bits q_start yBase eBase k j := by
  unfold expWindowStepOfAt expWindowStepOf
  rw [copyWindowAt_reindex wE eBase k wM]

/-- **★★★ Round 61 — the STEP BRANCH-SUM `Gate.applyNat (expWindowStepOfAt …)`.**  Applying the variable-offset
    step (at exact widths) to an `ExpStepInv` branch state advances the accumulator by the lookup ROW selected by
    the `j`-th multiplicand window and the exponent window — the `Gate.applyNat`-level branch-sum, obtained by
    reducing to the proven `expStepInvT_step` via `expWindowStepOfAt_exact_eq`.  (The genuinely variable-width
    `wk < wE` case is the remaining `~450`-line re-derivation of `expStepInvRow_step`, see doc (2) below.) -/
theorem expWindowStepOfAt_exact_branch_step (A : FormalRV.BQAlgo.Adder)
    (wE wM bits c numWin numExpWin y e k : Nat) (T : Nat → Nat) (hwM : 0 < wM) (hk : k < numExpWin)
    (j : Nat) (hj : j < numWin)
    (hrow : T (window wM y j + 2 ^ wM * window wE e k) = c * (2 ^ wM) ^ j * window wM y j)
    (s : Nat) (g : Nat → Bool) (hg : ExpStepInv A wE wM bits numWin numExpWin y e s g) :
    ExpStepInv A wE wM bits numWin numExpWin y e (s + c * (2 ^ wM) ^ j * window wM y j)
      (FormalRV.BQAlgo.Gate.applyNat
        (expWindowStepOfAt A wE wE wM T bits (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + A.span bits)
          (1 + 2 * (wE + wM) + A.span bits + numWin * wM) (k * wE) j) g) := by
  rw [expWindowStepOfAt_exact_eq A wE wM T bits (1 + 2 * (wE + wM)) (1 + 2 * (wE + wM) + A.span bits)
        (1 + 2 * (wE + wM) + A.span bits + numWin * wM) k j]
  exact expStepInvT_step A wE wM bits c numWin numExpWin y e k T hwM hk j hj hrow s g hg

/-! ### Round 62 (reviewer Deliverable A) — the GENUINELY VARIABLE-WIDTH (`w k < wEmax`) step branch-sum.

    The exact-width bridge above reduces to the proven fixed-width `expStepInvRow_step`; it does NOT cover
    the concrete partial final window `w k < wEmax`.  That case needs its own step invariant, because the
    old `ExpStepInv` bakes in a fixed exponent width (`numExpWin·wE` register, `window wE e k` reads).  We
    introduce the minimal variable-width analogues — `expMulInputOfV` / `ExpStepInvV` — over a FIXED
    `wEmax + wM`-bit lookup workspace and a free `Le`-bit exponent register, then re-derive the seven-gate
    step (`WindowedExpInPlaceQ.expStepInvRow_step`'s proof, with `copyWindowAt (w k) (eBase + prefixW w k) 0
    wM` in place of `copyWindowAt wE eBase k wM`, the exponent digit `windowV w e k`, and the extra
    `[wM + w k, wM + wEmax)` clean-address zone) using the verified round-59/60 inputs. -/

/-- **The offset `encodeReg` read.**  Bit `off + i` of a register at `base` (width `Le`) holding `e` is
    `e.testBit (off + i)`, provided the read stays inside the register (`off + i < Le`).  The variable-offset
    analogue of `encodeReg_window_bit` (which is tied to a fixed window layout). -/
theorem encodeReg_offset_bit (base Le e off i : Nat) (hfit : off + i < Le) :
    encodeReg base Le e (base + off + i) = e.testBit (off + i) := by
  unfold encodeReg
  rw [if_pos ⟨by omega, by omega⟩, show base + off + i - base = off + i from by omega]

/-- **The variable-width exponent-pass input store.**  Control set; `y` encoded in the y-register
    (`numWin·wM` bits) at `yBase = 1+2(wEmax+wM)+A.span bits`; the exponent `e` encoded in the `Le`-bit
    register at `eBase = yBase + numWin·wM`.  Mirrors `WindowedExpStep.expMulInputOf`, but the address
    workspace is the FIXED `wEmax+wM` and the exponent register has a FREE width `Le` (`= prefixW w numExpWin`
    at instantiation) so a partial final window keeps it at exactly its bit-length. -/
def expMulInputOfV (A : FormalRV.BQAlgo.Adder) (wEmax wM bits numWin Le y e : Nat) : Nat → Bool := fun p =>
  if p = ulookup_ctrl_idx then true
  else if p < 1 + 2 * (wEmax + wM) + A.span bits + numWin * wM then
    encodeReg (1 + 2 * (wEmax + wM) + A.span bits) (numWin * wM) y p
  else encodeReg (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM) Le e p

theorem expMulInputOfV_ctrl (A : FormalRV.BQAlgo.Adder) (wEmax wM bits numWin Le y e : Nat) :
    expMulInputOfV A wEmax wM bits numWin Le y e ulookup_ctrl_idx = true := by
  unfold expMulInputOfV; rw [if_pos rfl]

theorem expMulInputOfV_low (A : FormalRV.BQAlgo.Adder) (wEmax wM bits numWin Le y e p : Nat)
    (hp0 : p ≠ ulookup_ctrl_idx) (hpy : p < 1 + 2 * (wEmax + wM) + A.span bits) :
    expMulInputOfV A wEmax wM bits numWin Le y e p = false := by
  unfold expMulInputOfV encodeReg
  rw [if_neg hp0, if_pos (by omega), if_neg (by omega)]

theorem expMulInputOfV_y (A : FormalRV.BQAlgo.Adder) (wEmax wM bits numWin Le y e p : Nat)
    (hp0 : p ≠ ulookup_ctrl_idx)
    (hp : p < 1 + 2 * (wEmax + wM) + A.span bits + numWin * wM) :
    expMulInputOfV A wEmax wM bits numWin Le y e p
      = encodeReg (1 + 2 * (wEmax + wM) + A.span bits) (numWin * wM) y p := by
  unfold expMulInputOfV; rw [if_neg hp0, if_pos hp]

theorem expMulInputOfV_e (A : FormalRV.BQAlgo.Adder) (wEmax wM bits numWin Le y e p : Nat)
    (hp : 1 + 2 * (wEmax + wM) + A.span bits + numWin * wM ≤ p) :
    expMulInputOfV A wEmax wM bits numWin Le y e p
      = encodeReg (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM) Le e p := by
  unfold expMulInputOfV; rw [if_neg (by unfold ulookup_ctrl_idx; omega), if_neg (by omega)]

/-- **The variable-width pass invariant** (the `ExpStepInv` analogue over the fixed `wEmax+wM` workspace and
    the free `Le`-bit exponent register): frame off the adder block, addend clean, ancillas clean, augend
    decodes to the partial sum `s % 2^bits`. -/
def ExpStepInvV (A : FormalRV.BQAlgo.Adder) (wEmax wM bits numWin Le y e s : Nat)
    (g : Nat → Bool) : Prop :=
  (∀ p, ¬ inBlock (1 + 2 * (wEmax + wM)) (A.span bits) p →
      g p = expMulInputOfV A wEmax wM bits numWin Le y e p)
  ∧ (∀ i, i < bits → g (A.addendIdx (1 + 2 * (wEmax + wM)) i) = false)
  ∧ A.ancClean g bits (1 + 2 * (wEmax + wM))
  ∧ decodeReg (A.augendIdx (1 + 2 * (wEmax + wM))) bits g = s % 2 ^ bits

/-- **Variable-width invariant initialization** (partial sum `0`), mirror of `expStepInv_init`. -/
theorem expStepInvV_init (A : FormalRV.BQAlgo.Adder) (wEmax wM bits numWin Le y e : Nat)
    (hclean : A.ancClean (expMulInputOfV A wEmax wM bits numWin Le y e) bits (1 + 2 * (wEmax + wM))) :
    ExpStepInvV A wEmax wM bits numWin Le y e 0
      (expMulInputOfV A wEmax wM bits numWin Le y e) := by
  refine ⟨fun p _ => rfl, ?_, hclean, ?_⟩
  · intro i hi
    have hblk := A.addendIdx_inBlock bits (1 + 2 * (wEmax + wM)) i hi
    unfold inBlock at hblk
    exact expMulInputOfV_low A wEmax wM bits numWin Le y e _
      (by unfold ulookup_ctrl_idx; omega) (by omega)
  · rw [decodeReg_eq_zero _ bits _ (fun i hi => by
        have hblk := A.augendIdx_inBlock bits (1 + 2 * (wEmax + wM)) i hi
        unfold inBlock at hblk
        exact expMulInputOfV_low A wEmax wM bits numWin Le y e _
          (by unfold ulookup_ctrl_idx; omega) (by omega)),
      Nat.zero_mod]

/-- **★★★ Round 62 HEADLINE (reviewer Deliverable A) — the GENUINELY VARIABLE-WIDTH step branch-sum.**
    For ANY window width `w k ≤ wEmax` (in particular a PARTIAL final window `w k < wEmax`), applying the
    variable-offset step `Gate.applyNat (expWindowStepOfAt A wEmax (w k) wM T bits q_start yBase eBase
    (prefixW w k) j)` to an `ExpStepInvV` branch state advances the accumulator by the table ROW at the
    concatenated address `window wM y j + 2^wM · windowV w e k` — the `k`-th exponent window read at OFFSET
    `prefixW w k` (as local window `0`, on the fixed `wEmax + wM`-bit workspace).  This is the real
    `expStepInvRow_step` re-derivation: seven gates (mul copy ; exp copy ; QROM read ; adder ; QROM read ;
    exp uncopy ; mul uncopy) with the variable copy `copyWindowAt (w k) (eBase + prefixW w k) 0 wM`, the
    variable digit `windowV w e k`, and the extra `[wM + w k, wM + wEmax)` clean-address zone, fed by the
    round-59/60 inputs (`copyWindowAtV_places_windowV`, `copyWindowAtV_clean_high`, `windowV_testBit`). -/
theorem expWindowStepOfAt_branch_step (A : FormalRV.BQAlgo.Adder) (w : Nat → Nat)
    (wEmax wM bits r numWin Le y e k : Nat) (T : Nat → Nat)
    (hwM : 0 < wM) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (j : Nat) (hj : j < numWin)
    (hrow : T (window wM y j + 2 ^ wM * windowV w e k) = r)
    (s : Nat) (g : Nat → Bool)
    (hg : ExpStepInvV A wEmax wM bits numWin Le y e s g) :
    ExpStepInvV A wEmax wM bits numWin Le y e (s + r)
      (Gate.applyNat
        (expWindowStepOfAt A wEmax (w k) wM T bits (1 + 2 * (wEmax + wM))
          (1 + 2 * (wEmax + wM) + A.span bits)
          (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM) (prefixW w k) j) g) := by
  obtain ⟨hF, hD, hC, hV⟩ := hg
  simp only [expWindowStepOfAt, lookupAddAtOf, Gate.applyNat_seq]
  set g1 : Nat → Bool :=
    Gate.applyNat (copyWindowAt wM (1 + 2 * (wEmax + wM) + A.span bits) j 0) g with hg1def
  set g2 : Nat → Bool :=
    Gate.applyNat (copyWindowAt (w k)
      (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM + prefixW w k) 0 wM) g1 with hg2def
  set g3 : Nat → Bool :=
    Gate.applyNat (lookupReadAt (wEmax + wM) (A.addendIdx (1 + 2 * (wEmax + wM))) bits T) g2
    with hg3def
  set g4 : Nat → Bool :=
    Gate.applyNat (A.circuit bits (1 + 2 * (wEmax + wM))) g3 with hg4def
  set g5 : Nat → Bool :=
    Gate.applyNat (lookupReadAt (wEmax + wM) (A.addendIdx (1 + 2 * (wEmax + wM))) bits T) g4
    with hg5def
  set g6 : Nat → Bool :=
    Gate.applyNat (copyWindowAt (w k)
      (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM + prefixW w k) 0 wM) g5 with hg6def
  set g7 : Nat → Bool :=
    Gate.applyNat (copyWindowAt wM (1 + 2 * (wEmax + wM) + A.span bits) j 0) g6 with hg7def
  -- ── Standing zone facts ────────────────────────────────────────────────
  have hctrlM : ∀ i k', i < wM → k' < wM →
      (1 + 2 * (wEmax + wM) + A.span bits) + j * wM + i ≠ ulookup_address_idx (0 + k') :=
    copyWindowAt_ctrl_ne wM (1 + 2 * (wEmax + wM) + A.span bits) j 0 (by omega)
  have hctrlE : ∀ i k', i < w k → k' < w k →
      (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM + prefixW w k) + 0 * (w k) + i
        ≠ ulookup_address_idx (wM + k') :=
    copyWindowAt_ctrl_ne (w k)
      (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM + prefixW w k) 0 wM (by omega)
  have hpos_high : ∀ l, l < bits →
      2 * (wEmax + wM) < A.addendIdx (1 + 2 * (wEmax + wM)) l := by
    intro l hl
    have hblk := A.addendIdx_inBlock bits (1 + 2 * (wEmax + wM)) l hl
    unfold inBlock at hblk
    omega
  have hpos_inj : ∀ l m, l < bits → m < bits →
      A.addendIdx (1 + 2 * (wEmax + wM)) l = A.addendIdx (1 + 2 * (wEmax + wM)) m → l = m :=
    fun l m _ _ h => A.addendIdx_inj (1 + 2 * (wEmax + wM)) l m h
  have hctrl_ne_pos : ∀ l, l < bits →
      ulookup_ctrl_idx ≠ A.addendIdx (1 + 2 * (wEmax + wM)) l := by
    intro l hl
    have := hpos_high l hl
    unfold ulookup_ctrl_idx
    omega
  have haddr_ne_pos : ∀ i, i < wEmax + wM → ∀ l, l < bits →
      ulookup_address_idx i ≠ A.addendIdx (1 + 2 * (wEmax + wM)) l := by
    intro i hi l hl
    have := hpos_high l hl
    unfold ulookup_address_idx
    omega
  have hand_ne_pos : ∀ i, i < wEmax + wM → ∀ l, l < bits →
      ulookup_and_idx i ≠ A.addendIdx (1 + 2 * (wEmax + wM)) l := by
    intro i hi l hl
    have := hpos_high l hl
    unfold ulookup_and_idx
    omega
  have hctrl_out : ¬ inBlock (1 + 2 * (wEmax + wM)) (A.span bits) ulookup_ctrl_idx := by
    unfold inBlock ulookup_ctrl_idx
    omega
  have haddr_out : ∀ i, i < wEmax + wM →
      ¬ inBlock (1 + 2 * (wEmax + wM)) (A.span bits) (ulookup_address_idx i) := by
    intro i hi
    unfold inBlock ulookup_address_idx
    omega
  have hand_out : ∀ i, i < wEmax + wM →
      ¬ inBlock (1 + 2 * (wEmax + wM)) (A.span bits) (ulookup_and_idx i) := by
    intro i hi
    unfold inBlock ulookup_and_idx
    omega
  have hy_out : ∀ i, i < wM →
      ¬ inBlock (1 + 2 * (wEmax + wM)) (A.span bits)
        ((1 + 2 * (wEmax + wM) + A.span bits) + j * wM + i) := by
    intro i hi
    unfold inBlock
    omega
  have he_out : ∀ i, i < w k →
      ¬ inBlock (1 + 2 * (wEmax + wM)) (A.span bits)
        (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM + prefixW w k + i) := by
    intro i hi
    unfold inBlock
    omega
  have hy_ne_pos : ∀ i, i < wM → ∀ l, l < bits →
      (1 + 2 * (wEmax + wM) + A.span bits) + j * wM + i
        ≠ A.addendIdx (1 + 2 * (wEmax + wM)) l := by
    intro i hi l hl
    have hblk := A.addendIdx_inBlock bits (1 + 2 * (wEmax + wM)) l hl
    unfold inBlock at hblk
    omega
  have he_ne_pos : ∀ i, i < w k → ∀ l, l < bits →
      (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM + prefixW w k + i)
        ≠ A.addendIdx (1 + 2 * (wEmax + wM)) l := by
    intro i hi l hl
    have hblk := A.addendIdx_inBlock bits (1 + 2 * (wEmax + wM)) l hl
    unfold inBlock at hblk
    omega
  have haug_ne_addr : ∀ l, l < bits → ∀ i, i < wEmax + wM →
      A.augendIdx (1 + 2 * (wEmax + wM)) l ≠ ulookup_address_idx i := by
    intro l hl i hi
    have hblk := A.augendIdx_inBlock bits (1 + 2 * (wEmax + wM)) l hl
    unfold inBlock at hblk
    unfold ulookup_address_idx
    omega
  have hadd_ne_addr : ∀ l, l < bits → ∀ i, i < wEmax + wM →
      A.addendIdx (1 + 2 * (wEmax + wM)) l ≠ ulookup_address_idx i := by
    intro l hl i hi
    have := hpos_high l hl
    unfold ulookup_address_idx
    omega
  -- ── g (pre-step) register values, from the frame conjunct ─────────────
  have hg_addr_clean : ∀ i, i < wEmax + wM → g (ulookup_address_idx i) = false := by
    intro i hi
    rw [hF _ (haddr_out i hi)]
    exact expMulInputOfV_low A wEmax wM bits numWin Le y e _
      (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
      (by unfold ulookup_address_idx; omega)
  have hg_y : ∀ i, i < wM →
      g ((1 + 2 * (wEmax + wM) + A.span bits) + j * wM + i)
        = encodeReg (1 + 2 * (wEmax + wM) + A.span bits) (numWin * wM) y
            ((1 + 2 * (wEmax + wM) + A.span bits) + j * wM + i) := by
    intro i hi
    rw [hF _ (hy_out i hi)]
    refine expMulInputOfV_y A wEmax wM bits numWin Le y e _
      (by unfold ulookup_ctrl_idx; omega) ?_
    have h3 : j * wM + i < (j + 1) * wM := by
      have h4 : (j + 1) * wM = j * wM + wM := by ring
      omega
    have h2 : (j + 1) * wM ≤ numWin * wM := Nat.mul_le_mul_right wM (by omega)
    omega
  have hg_e_read : ∀ i, i < w k →
      g (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM + prefixW w k + i)
        = e.testBit (prefixW w k + i) := by
    intro i hi
    rw [hF _ (he_out i hi),
        expMulInputOfV_e A wEmax wM bits numWin Le y e _ (by omega),
        encodeReg_offset_bit (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM) Le e
          (prefixW w k) i (by omega)]
  -- ── g₁ = copy mul-window ───────────────────────────────────────────────
  have hg1_frame : ∀ p, (∀ i, i < wM → p ≠ ulookup_address_idx i) → g1 p = g p := by
    intro p hp
    rw [hg1def]
    exact copyWindowAt_frame wM (1 + 2 * (wEmax + wM) + A.span bits) j 0 g p
      (fun i hi => by rw [Nat.zero_add]; exact hp i hi)
  have hg1_addr_lo : ∀ i, i < wM →
      g1 (ulookup_address_idx i) = (window wM y j).testBit i := by
    intro i hi
    have h := copyWindowAt_copies wM (1 + 2 * (wEmax + wM) + A.span bits) j 0 g hctrlM
      (fun i' hi' => by rw [Nat.zero_add]; exact hg_addr_clean i' (by omega)) i hi
    rw [Nat.zero_add] at h
    rw [hg1def, h, hg_y i hi,
        encodeReg_window_bit (1 + 2 * (wEmax + wM) + A.span bits) wM numWin y j i hi hj]
  have hg1_addr_hi : ∀ i, i < wEmax →
      g1 (ulookup_address_idx (wM + i)) = false := by
    intro i hi
    rw [hg1_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    exact hg_addr_clean (wM + i) (by omega)
  have hg1_ctrl : g1 ulookup_ctrl_idx = true := by
    rw [hg1_frame _ (fun i hi => by unfold ulookup_ctrl_idx ulookup_address_idx; omega),
        hF _ hctrl_out]
    exact expMulInputOfV_ctrl A wEmax wM bits numWin Le y e
  have hg1_and : ∀ i, i < wEmax + wM → g1 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg1_frame _ (fun i' hi' => by unfold ulookup_and_idx ulookup_address_idx; omega),
        hF _ (hand_out i hi)]
    exact expMulInputOfV_low A wEmax wM bits numWin Le y e _
      (by unfold ulookup_ctrl_idx ulookup_and_idx; omega)
      (by unfold ulookup_and_idx; omega)
  have hg1_addend : ∀ l, l < bits →
      g1 (A.addendIdx (1 + 2 * (wEmax + wM)) l) = false := by
    intro l hl
    rw [hg1_frame _ (fun i hi => hadd_ne_addr l hl i (by omega))]
    exact hD l hl
  have hg1_aug : ∀ l, l < bits →
      g1 (A.augendIdx (1 + 2 * (wEmax + wM)) l)
        = g (A.augendIdx (1 + 2 * (wEmax + wM)) l) :=
    fun l hl => hg1_frame _ (fun i hi => haug_ne_addr l hl i (by omega))
  have hg1_e : ∀ i, i < w k →
      g1 (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM + prefixW w k + i)
        = g (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM + prefixW w k + i) :=
    fun i hi => hg1_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)
  -- ── g₂ = copy exp-window (variable width `w k`, offset `prefixW w k`) ───
  have hg2_frame : ∀ p, (∀ i, i < w k → p ≠ ulookup_address_idx (wM + i)) →
      g2 p = g1 p := by
    intro p hp
    rw [hg2def]
    exact copyWindowAt_frame (w k)
      (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM + prefixW w k) 0 wM g1 p hp
  have hg2_addr_hi : ∀ i, i < w k →
      g2 (ulookup_address_idx (wM + i)) = (windowV w e k).testBit i := by
    intro i hi
    rw [hg2def]
    exact copyWindowAtV_places_windowV w k wM
      (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM) e g1
      (by omega)
      (fun i' hi' => hg1_addr_hi i' (by omega))
      (fun i' hi' => (hg1_e i' hi').trans (hg_e_read i' hi'))
      i hi
  have hg2_addr_lo : ∀ i, i < wM →
      g2 (ulookup_address_idx i) = (window wM y j).testBit i := by
    intro i hi
    rw [hg2_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    exact hg1_addr_lo i hi
  have hg2_addr : ∀ i, i < wEmax + wM →
      g2 (ulookup_address_idx i)
        = (window wM y j + 2 ^ wM * windowV w e k).testBit i := by
    intro i hi
    rw [concat_testBit wM (window wM y j) (windowV w e k) i (window_lt wM y j)]
    by_cases hilo : i < wM
    · rw [if_pos hilo]
      exact hg2_addr_lo i hilo
    · rw [if_neg hilo]
      by_cases hik : i - wM < w k
      · have h := hg2_addr_hi (i - wM) hik
        rwa [show wM + (i - wM) = i from by omega] at h
      · have hg1cl : g1 (ulookup_address_idx i) = false := by
          have h := hg1_addr_hi (i - wM) (by omega)
          rwa [show wM + (i - wM) = i from by omega] at h
        rw [hg2def,
            copyWindowAtV_clean_high w k wM
              (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM) g1 i (by omega) hg1cl]
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (windowV_lt w e k)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  have hg2_ctrl : g2 ulookup_ctrl_idx = true := by
    rw [hg2_frame _ (fun i hi => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact hg1_ctrl
  have hg2_and : ∀ i, i < wEmax + wM → g2 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg2_frame _ (fun i' hi' => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact hg1_and i hi
  have hg2_addend : ∀ l, l < bits →
      g2 (A.addendIdx (1 + 2 * (wEmax + wM)) l) = false := by
    intro l hl
    rw [hg2_frame _ (fun i hi => hadd_ne_addr l hl (wM + i) (by omega))]
    exact hg1_addend l hl
  have hg2_aug : ∀ l, l < bits →
      g2 (A.augendIdx (1 + 2 * (wEmax + wM)) l)
        = g (A.augendIdx (1 + 2 * (wEmax + wM)) l) := by
    intro l hl
    rw [hg2_frame _ (fun i hi => haug_ne_addr l hl (wM + i) (by omega))]
    exact hg1_aug l hl
  -- ── g₃ = QROM read: table `T`'s row lands in the addend ───────────────
  have hwT : 0 < wEmax + wM := by omega
  have hvconcat : window wM y j + 2 ^ wM * windowV w e k < 2 ^ (wEmax + wM) :=
    concat_lt wEmax wM _ _ (window_lt wM y j)
      (lt_of_lt_of_le (windowV_lt w e k) (Nat.pow_le_pow_right (by norm_num) hwk))
  have hg3_addend : ∀ l, l < bits →
      g3 (A.addendIdx (1 + 2 * (wEmax + wM)) l) = r.testBit l := by
    intro l hl
    rw [hg3def,
        lookupReadAt_selects_word (wEmax + wM) bits T
          (A.addendIdx (1 + 2 * (wEmax + wM))) g2
          (window wM y j + 2 ^ wM * windowV w e k)
          hwT hvconcat hg2_ctrl hg2_addr hg2_and hpos_high hpos_inj l hl,
        hg2_addend l hl, Bool.false_xor, hrow]
  have hg3_frame : ∀ p, (∀ l, l < bits → p ≠ A.addendIdx (1 + 2 * (wEmax + wM)) l) →
      g3 p = g2 p := by
    intro p hp
    rw [hg3def]
    exact lookupReadAt_frame (wEmax + wM) bits T
      (A.addendIdx (1 + 2 * (wEmax + wM))) g2 hpos_high p hp
  have hg3_ctrl : g3 ulookup_ctrl_idx = true := by
    rw [hg3_frame _ hctrl_ne_pos]
    exact hg2_ctrl
  have hg3_addr : ∀ i, i < wEmax + wM →
      g3 (ulookup_address_idx i)
        = (window wM y j + 2 ^ wM * windowV w e k).testBit i := by
    intro i hi
    rw [hg3_frame _ (haddr_ne_pos i hi)]
    exact hg2_addr i hi
  have hg3_and : ∀ i, i < wEmax + wM → g3 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg3_frame _ (hand_ne_pos i hi)]
    exact hg2_and i hi
  have hg3_aug : ∀ l, l < bits →
      g3 (A.augendIdx (1 + 2 * (wEmax + wM)) l)
        = g (A.augendIdx (1 + 2 * (wEmax + wM)) l) := by
    intro l hl
    rw [hg3_frame _ (fun m _ => A.augend_addend_disjoint (1 + 2 * (wEmax + wM)) l m)]
    exact hg2_aug l hl
  have hg3_clean : A.ancClean g3 bits (1 + 2 * (wEmax + wM)) := by
    refine A.ancClean_ext bits (1 + 2 * (wEmax + wM)) g g3 ?_ hC
    intro p hin hoff
    rw [hg3_frame p (fun l hl => (hoff l hl).2),
        hg2_frame p (fun i hi => by
          unfold inBlock at hin
          unfold ulookup_address_idx
          omega),
        hg1_frame p (fun i hi => by
          unfold inBlock at hin
          unfold ulookup_address_idx
          omega)]
  -- ── g₄ = the adder ─────────────────────────────────────────────────────
  have hg4_dec : decodeReg (A.augendIdx (1 + 2 * (wEmax + wM))) bits g4
      = (s + r) % 2 ^ bits := by
    rw [hg4def, A.sumCorrect bits (1 + 2 * (wEmax + wM)) g3 hg3_clean,
        decodeReg_ext (A.augendIdx (1 + 2 * (wEmax + wM))) bits g3 g hg3_aug, hV,
        decodeReg_eq_mod_of_testBit (A.addendIdx (1 + 2 * (wEmax + wM))) bits
          r g3 hg3_addend,
        ← Nat.add_mod]
  have hg4_addend : ∀ l, l < bits →
      g4 (A.addendIdx (1 + 2 * (wEmax + wM)) l) = r.testBit l := by
    intro l hl
    rw [hg4def, A.addendRestored bits (1 + 2 * (wEmax + wM)) g3 hg3_clean l hl]
    exact hg3_addend l hl
  have hg4_clean : A.ancClean g4 bits (1 + 2 * (wEmax + wM)) :=
    A.ancRestored bits (1 + 2 * (wEmax + wM)) g3 hg3_clean
  have hg4_frame : ∀ p, ¬ inBlock (1 + 2 * (wEmax + wM)) (A.span bits) p →
      g4 p = g3 p := by
    intro p hp
    rw [hg4def]
    exact A.frame bits (1 + 2 * (wEmax + wM)) g3 p hp
  have hg4_ctrl : g4 ulookup_ctrl_idx = true := by
    rw [hg4_frame _ hctrl_out]
    exact hg3_ctrl
  have hg4_addr : ∀ i, i < wEmax + wM →
      g4 (ulookup_address_idx i)
        = (window wM y j + 2 ^ wM * windowV w e k).testBit i := by
    intro i hi
    rw [hg4_frame _ (haddr_out i hi)]
    exact hg3_addr i hi
  have hg4_and : ∀ i, i < wEmax + wM → g4 (ulookup_and_idx i) = false := by
    intro i hi
    rw [hg4_frame _ (hand_out i hi)]
    exact hg3_and i hi
  -- ── g₅ = QROM read again: the addend register is cleared ──────────────
  have hg5_addend : ∀ l, l < bits →
      g5 (A.addendIdx (1 + 2 * (wEmax + wM)) l) = false := by
    intro l hl
    rw [hg5def,
        lookupReadAt_selects_word (wEmax + wM) bits T
          (A.addendIdx (1 + 2 * (wEmax + wM))) g4
          (window wM y j + 2 ^ wM * windowV w e k)
          hwT hvconcat hg4_ctrl hg4_addr hg4_and hpos_high hpos_inj l hl,
        hg4_addend l hl, hrow, Bool.xor_self]
  have hg5_frame : ∀ p, (∀ l, l < bits → p ≠ A.addendIdx (1 + 2 * (wEmax + wM)) l) →
      g5 p = g4 p := by
    intro p hp
    rw [hg5def]
    exact lookupReadAt_frame (wEmax + wM) bits T
      (A.addendIdx (1 + 2 * (wEmax + wM))) g4 hpos_high p hp
  have hg5_clean : A.ancClean g5 bits (1 + 2 * (wEmax + wM)) := by
    refine A.ancClean_ext bits (1 + 2 * (wEmax + wM)) g4 g5 ?_ hg4_clean
    intro p _ hoff
    exact (hg5_frame p (fun l hl => (hoff l hl).2)).symm
  have hg5_aug : ∀ l, l < bits →
      g5 (A.augendIdx (1 + 2 * (wEmax + wM)) l)
        = g4 (A.augendIdx (1 + 2 * (wEmax + wM)) l) :=
    fun l hl => hg5_frame _
      (fun m _ => A.augend_addend_disjoint (1 + 2 * (wEmax + wM)) l m)
  have hg5_addr : ∀ i, i < wEmax + wM →
      g5 (ulookup_address_idx i)
        = (window wM y j + 2 ^ wM * windowV w e k).testBit i := by
    intro i hi
    rw [hg5_frame _ (haddr_ne_pos i hi)]
    exact hg4_addr i hi
  have hg5_e_read : ∀ i, i < w k →
      g5 (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM + prefixW w k + i)
        = e.testBit (prefixW w k + i) := by
    intro i hi
    rw [hg5_frame _ (he_ne_pos i hi), hg4_frame _ (he_out i hi),
        hg3_frame _ (he_ne_pos i hi),
        hg2_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega),
        hg1_e i hi]
    exact hg_e_read i hi
  have hg5_y : ∀ i, i < wM →
      g5 ((1 + 2 * (wEmax + wM) + A.span bits) + j * wM + i)
        = encodeReg (1 + 2 * (wEmax + wM) + A.span bits) (numWin * wM) y
            ((1 + 2 * (wEmax + wM) + A.span bits) + j * wM + i) := by
    intro i hi
    rw [hg5_frame _ (hy_ne_pos i hi), hg4_frame _ (hy_out i hi),
        hg3_frame _ (hy_ne_pos i hi),
        hg2_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega),
        hg1_frame _ (fun i' hi' => by
          have h := hctrlM i i' hi hi'
          rwa [Nat.zero_add] at h)]
    exact hg_y i hi
  -- ── g₆ = uncopy exp-window ─────────────────────────────────────────────
  have hg6_frame : ∀ p, (∀ i, i < w k → p ≠ ulookup_address_idx (wM + i)) →
      g6 p = g5 p := by
    intro p hp
    rw [hg6def]
    exact copyWindowAt_frame (w k)
      (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM + prefixW w k) 0 wM g5 p hp
  have hg6_addr_hi : ∀ i, i < w k → g6 (ulookup_address_idx (wM + i)) = false := by
    intro i hi
    rw [hg6def,
        copyWindowAt_at_addr (w k)
          (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM + prefixW w k) 0 wM g5 hctrlE i hi,
        show (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM + prefixW w k) + 0 * (w k) + i
              = 1 + 2 * (wEmax + wM) + A.span bits + numWin * wM + prefixW w k + i from by omega,
        hg5_e_read i hi]
    have h := hg5_addr (wM + i) (by omega)
    rw [concat_testBit wM (window wM y j) (windowV w e k) (wM + i)
          (window_lt wM y j), if_neg (by omega),
        show wM + i - wM = i from by omega] at h
    rw [h, windowV_testBit w e k i hi, Bool.xor_self]
  have hg6_addr_lo : ∀ i, i < wM →
      g6 (ulookup_address_idx i) = (window wM y j).testBit i := by
    intro i hi
    rw [hg6_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    have h := hg5_addr i (by omega)
    rw [concat_testBit wM (window wM y j) (windowV w e k) i
          (window_lt wM y j), if_pos hi] at h
    exact h
  have hg6_y : ∀ i, i < wM →
      g6 ((1 + 2 * (wEmax + wM) + A.span bits) + j * wM + i)
        = encodeReg (1 + 2 * (wEmax + wM) + A.span bits) (numWin * wM) y
            ((1 + 2 * (wEmax + wM) + A.span bits) + j * wM + i) := by
    intro i hi
    rw [hg6_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega)]
    exact hg5_y i hi
  -- ── g₇ = uncopy mul-window ─────────────────────────────────────────────
  have hg7_frame : ∀ p, (∀ i, i < wM → p ≠ ulookup_address_idx i) → g7 p = g6 p := by
    intro p hp
    rw [hg7def]
    exact copyWindowAt_frame wM (1 + 2 * (wEmax + wM) + A.span bits) j 0 g6 p
      (fun i hi => by rw [Nat.zero_add]; exact hp i hi)
  have hg7_addr_lo : ∀ i, i < wM → g7 (ulookup_address_idx i) = false := by
    intro i hi
    have h := copyWindowAt_at_addr wM (1 + 2 * (wEmax + wM) + A.span bits) j 0 g6
      hctrlM i hi
    rw [Nat.zero_add] at h
    rw [hg7def, h, hg6_addr_lo i hi, hg6_y i hi,
        encodeReg_window_bit (1 + 2 * (wEmax + wM) + A.span bits) wM numWin y j i hi hj,
        Bool.xor_self]
  -- ── Reassemble the invariant for g₇ ───────────────────────────────────
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (F) frame off the block.
    intro p hp
    by_cases hplo : ∃ i, i < wM ∧ p = ulookup_address_idx i
    · obtain ⟨i, hi, rfl⟩ := hplo
      rw [hg7_addr_lo i hi]
      exact (expMulInputOfV_low A wEmax wM bits numWin Le y e _
        (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
        (by unfold ulookup_address_idx; omega)).symm
    · push_neg at hplo
      by_cases hphi : ∃ i, i < w k ∧ p = ulookup_address_idx (wM + i)
      · obtain ⟨i, hi, rfl⟩ := hphi
        rw [hg7_frame _ (fun i' hi' => by unfold ulookup_address_idx; omega),
            hg6_addr_hi i hi]
        exact (expMulInputOfV_low A wEmax wM bits numWin Le y e _
          (by unfold ulookup_ctrl_idx ulookup_address_idx; omega)
          (by unfold ulookup_address_idx; omega)).symm
      · push_neg at hphi
        have hp_ne_pos : ∀ l, l < bits →
            p ≠ A.addendIdx (1 + 2 * (wEmax + wM)) l :=
          fun l hl heq =>
            hp (heq ▸ A.addendIdx_inBlock bits (1 + 2 * (wEmax + wM)) l hl)
        rw [hg7_frame p hplo, hg6_frame p hphi, hg5_frame p hp_ne_pos,
            hg4_frame p hp, hg3_frame p hp_ne_pos, hg2_frame p hphi,
            hg1_frame p hplo]
        exact hF p hp
  · -- (D) the addend register is clean again.
    intro l hl
    rw [hg7_frame _ (fun i hi => hadd_ne_addr l hl i (by omega)),
        hg6_frame _ (fun i hi => hadd_ne_addr l hl (wM + i) (by omega))]
    exact hg5_addend l hl
  · -- (C) the ancilla block is clean again.
    refine A.ancClean_ext bits (1 + 2 * (wEmax + wM)) g5 g7 ?_ hg5_clean
    intro p hin _
    rw [hg7_frame p (fun i hi => by
          unfold inBlock at hin
          unfold ulookup_address_idx
          omega),
        hg6_frame p (fun i hi => by
          unfold inBlock at hin
          unfold ulookup_address_idx
          omega)]
  · -- (V) the augend register decodes to the new partial sum.
    rw [decodeReg_ext (A.augendIdx (1 + 2 * (wEmax + wM))) bits g7 g5
          (fun l hl => by
            rw [hg7_frame _ (fun i hi => haug_ne_addr l hl i (by omega)),
                hg6_frame _ (fun i hi => haug_ne_addr l hl (wM + i) (by omega))]),
        decodeReg_ext (A.augendIdx (1 + 2 * (wEmax + wM))) bits g5 g4 hg5_aug]
    exact hg4_dec

/-- **★ Round 62 (reviewer Deliverable B) — the CONCRETE variable-width reduced-row step.**  The
    corollary of `expWindowStepOfAt_branch_step` at the reduced table `expTableModNV g_k N wM (w k) j`:
    the accumulator advances by the exact reduced multiplicand `(g_k^(windowV w e k) · (2^wM)^j ·
    window wM y j) % N` (the variable-width digit `windowV w e k` selected from the FIXED-footprint
    lookup).  Row discharged by `expTableModNV_row_windowV`. -/
theorem expWindowStepOfAt_reducedRow_branch_step (A : FormalRV.BQAlgo.Adder) (w : Nat → Nat)
    (wEmax wM bits g_k N numWin Le y e k : Nat)
    (hwM : 0 < wM) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (j : Nat) (hj : j < numWin)
    (s : Nat) (g : Nat → Bool) (hg : ExpStepInvV A wEmax wM bits numWin Le y e s g) :
    ExpStepInvV A wEmax wM bits numWin Le y e
      (s + (g_k ^ windowV w e k * (2 ^ wM) ^ j * window wM y j) % N)
      (Gate.applyNat
        (expWindowStepOfAt A wEmax (w k) wM (expTableModNV g_k N wM (w k) j) bits
          (1 + 2 * (wEmax + wM)) (1 + 2 * (wEmax + wM) + A.span bits)
          (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM) (prefixW w k) j) g) :=
  expWindowStepOfAt_branch_step A w wEmax wM bits
    ((g_k ^ windowV w e k * (2 ^ wM) ^ j * window wM y j) % N) numWin Le y e k
    (expTableModNV g_k N wM (w k) j) hwM hwk hkfit j hj
    (expTableModNV_row_windowV g_k N wM j (window wM y j) w e k (window_lt wM y j)) s g hg

/-! ### Round 62 (reviewer Deliverables C/D) — the variable-offset MUL-window PASS and the reduced wrapper.
    Fold the variable-offset step over the mul-windows `j < numWin` (the exponent window `k`, hence `w k` /
    `prefixW w k`, is FIXED across the fold).  Mirrors `WindowedExpInPlaceQ.expWindowPassOf`. -/

/-- **The variable-offset multiply-add pass**: fold the variable-offset step over the mul-windows `j < numWin`
    with per-`j` table `Tfam j`, all on the stable `wEmax+wM` workspace at fixed exponent-window offset `eOff`. -/
def expWindowPassOfAt (A : FormalRV.BQAlgo.Adder) (wEmax wk wM : Nat) (Tfam : Nat → Nat → Nat)
    (bits q_start yBase eBase eOff numWin : Nat) : FormalRV.Framework.Gate :=
  (List.range numWin).foldl
    (fun G j => FormalRV.Framework.Gate.seq G
      (expWindowStepOfAt A wEmax wk wM (Tfam j) bits q_start yBase eBase eOff j)) FormalRV.Framework.Gate.I

/-- **★★ Round 62 Deliverable C — the variable-offset pass FOLD (generic branch-sum).**  From ANY
    `ExpStepInvV` state with partial sum `acc₀`, running the first `n ≤ numWin` mul-window steps advances the
    accumulator by the running sum of the ACTUAL touched row values `∑_{l<n} Tfam l (window wM y l + 2^wM ·
    windowV w e k)` — no row shape imposed (mod-`N` reduced families qualify).  Mirror of
    `WindowedExpInPlaceQ.expStepInvRow_fold_acc`, driven by `expWindowStepOfAt_branch_step`. -/
theorem expWindowStepOfAt_fold_acc (A : FormalRV.BQAlgo.Adder) (w : Nat → Nat)
    (wEmax wM bits numWin Le y e k acc₀ : Nat) (Tfam : Nat → Nat → Nat)
    (hwM : 0 < wM) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (g : Nat → Bool) (hg : ExpStepInvV A wEmax wM bits numWin Le y e acc₀ g) :
    ∀ n, n ≤ numWin →
      ExpStepInvV A wEmax wM bits numWin Le y e
        (acc₀ + ∑ l ∈ Finset.range n, Tfam l (window wM y l + 2 ^ wM * windowV w e k))
        (Gate.applyNat
          (expWindowPassOfAt A wEmax (w k) wM Tfam bits (1 + 2 * (wEmax + wM))
            (1 + 2 * (wEmax + wM) + A.span bits)
            (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM) (prefixW w k) n)
          g) := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [Finset.sum_range_zero, Nat.add_zero]
    show ExpStepInvV A wEmax wM bits numWin Le y e acc₀ (Gate.applyNat Gate.I g)
    rw [Gate.applyNat_I]
    exact hg
  | succ n ih =>
    intro hn
    have hsplit : expWindowPassOfAt A wEmax (w k) wM Tfam bits (1 + 2 * (wEmax + wM))
          (1 + 2 * (wEmax + wM) + A.span bits)
          (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM) (prefixW w k) (n + 1)
        = Gate.seq
            (expWindowPassOfAt A wEmax (w k) wM Tfam bits (1 + 2 * (wEmax + wM))
              (1 + 2 * (wEmax + wM) + A.span bits)
              (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM) (prefixW w k) n)
            (expWindowStepOfAt A wEmax (w k) wM (Tfam n) bits (1 + 2 * (wEmax + wM))
              (1 + 2 * (wEmax + wM) + A.span bits)
              (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM) (prefixW w k) n) := by
      unfold expWindowPassOfAt
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit, Gate.applyNat_seq, Finset.sum_range_succ, ← Nat.add_assoc]
    exact expWindowStepOfAt_branch_step A w wEmax wM bits
      (Tfam n (window wM y n + 2 ^ wM * windowV w e k))
      numWin Le y e k (Tfam n) hwM hwk hkfit n (by omega) rfl _ _ (ih (by omega))

/-- **★★ Round 62 Deliverable C — the pass DECODE branch-sum.**  The full variable-offset pass leaves the
    accumulator holding `(acc₀ + ∑_{l<numWin} Tfam l (window wM y l + 2^wM · windowV w e k)) mod 2^bits` — the
    `.2.2.2` (augend) component of the fold at `n = numWin`.  Mirror of `expWindowPassOf_correct_acc`. -/
theorem expWindowPassOfAt_decode_branch_sum_acc (A : FormalRV.BQAlgo.Adder) (w : Nat → Nat)
    (wEmax wM bits numWin Le y e k acc₀ : Nat) (Tfam : Nat → Nat → Nat)
    (hwM : 0 < wM) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (g : Nat → Bool) (hg : ExpStepInvV A wEmax wM bits numWin Le y e acc₀ g) :
    decodeAccOf A
        (Gate.applyNat
          (expWindowPassOfAt A wEmax (w k) wM Tfam bits (1 + 2 * (wEmax + wM))
            (1 + 2 * (wEmax + wM) + A.span bits)
            (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM) (prefixW w k) numWin)
          g)
        (1 + 2 * (wEmax + wM)) bits
      = (acc₀ + ∑ l ∈ Finset.range numWin,
          Tfam l (window wM y l + 2 ^ wM * windowV w e k)) % 2 ^ bits := by
  show decodeReg (A.augendIdx (1 + 2 * (wEmax + wM))) bits _ = _
  exact (expWindowStepOfAt_fold_acc A w wEmax wM bits numWin Le y e k acc₀ Tfam
    hwM hwk hkfit g hg numWin le_rfl).2.2.2

/-- **The variable-offset REDUCED multiply-add pass** (reviewer Deliverable D): the variable-offset pass with
    the reduced table `expTableModNV g_k N wM wk` — each mul-window adds the reduced multiplicand
    `(g_k^(exp digit)·(2^wM)^j·window wM y j) % N`.  `eOff` is the exponent-window offset (`prefixW w k`). -/
def ehWindowPassReducedAt (A : FormalRV.BQAlgo.Adder) (wEmax wk wM g_k N bits eOff numWin : Nat) :
    FormalRV.Framework.Gate :=
  expWindowPassOfAt A wEmax wk wM (expTableModNV g_k N wM wk) bits (1 + 2 * (wEmax + wM))
    (1 + 2 * (wEmax + wM) + A.span bits)
    (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM) eOff numWin

/-- **★ Round 62 Deliverable D — the reduced pass is WELL-TYPED**, reduced to per-step well-typedness (each
    `expWindowStepOfAt_wellTyped`) via the shared fold-well-typedness engine `wellTyped_foldl_seq_range`. -/
theorem ehWindowPassReducedAt_wellTyped (A : FormalRV.BQAlgo.Adder)
    (wEmax wk wM g_k N bits eOff numWin dim : Nat) (h0 : 0 < dim)
    (hstep : ∀ j, j < numWin → Gate.WellTyped dim
      (expWindowStepOfAt A wEmax wk wM (expTableModNV g_k N wM wk j) bits (1 + 2 * (wEmax + wM))
        (1 + 2 * (wEmax + wM) + A.span bits)
        (1 + 2 * (wEmax + wM) + A.span bits + numWin * wM) eOff j)) :
    Gate.WellTyped dim (ehWindowPassReducedAt A wEmax wk wM g_k N bits eOff numWin) := by
  unfold ehWindowPassReducedAt expWindowPassOfAt
  exact FormalRV.BQAlgo.WindowedModNShor.wellTyped_foldl_seq_range _ numWin dim h0 hstep

/-- **★★★ Round 62 Deliverable D — the reduced pass DECODE branch-sum.**  The reduced variable-offset pass
    leaves the accumulator at the running sum of the reduced per-mul-window constants
    `(acc₀ + ∑_{l<numWin} (g_k^(windowV w e k)·(2^wM)^l·window wM y l) % N) mod 2^bits` — the partial-window
    analogue of the coset running-sum `runningSum (cosetWindowConst (g_k^(windowV w e k)) N wM y) numWin`,
    over the FIXED `wEmax+wM` workspace with the variable exponent digit `windowV w e k`. -/
theorem ehWindowPassReducedAt_decode_branch_sum_acc (A : FormalRV.BQAlgo.Adder) (w : Nat → Nat)
    (wEmax wM bits g_k N numWin Le y e k acc₀ : Nat)
    (hwM : 0 < wM) (hwk : w k ≤ wEmax) (hkfit : prefixW w k + w k ≤ Le)
    (g : Nat → Bool) (hg : ExpStepInvV A wEmax wM bits numWin Le y e acc₀ g) :
    decodeAccOf A
        (Gate.applyNat (ehWindowPassReducedAt A wEmax (w k) wM g_k N bits (prefixW w k) numWin) g)
        (1 + 2 * (wEmax + wM)) bits
      = (acc₀ + ∑ l ∈ Finset.range numWin,
          (g_k ^ windowV w e k * (2 ^ wM) ^ l * window wM y l) % N) % 2 ^ bits := by
  unfold ehWindowPassReducedAt
  rw [expWindowPassOfAt_decode_branch_sum_acc A w wEmax wM bits numWin Le y e k acc₀
        (expTableModNV g_k N wM (w k)) hwM hwk hkfit g hg,
      Finset.sum_congr rfl (fun l _ =>
        expTableModNV_row_windowV g_k N wM l (window wM y l) w e k (window_lt wM y l))]

/-! ### Documentation — how the one-pass reduced in-place SYNTACTIC theorem must generalize.

    (1) TWO-BASE RESIDUE — DONE (above), `mulResidueV_mixedSchedule_eq_twoBaseTarget`: for the concatenated
    width schedule (`w₂` for `y`, `w₁` for `x`, e.g. `widthsOf (ℓ) wE` / `widthsOf (ℓ+m) wE` with partial final
    windows), the mixed-schedule variable-width residue over `x·2^LY + y` equals `ehModexpGroupTarget g y_inv N
    x y`.  The ARITHMETIC is unchanged from the fixed-width `EHTwoBaseFold` version — only the digit widths vary.

    (2) THE SYNTACTIC VARIABLE-OFFSET STEP + PASS — status (rounds 59–62), separated per the review:
      (2a) exact-width compatibility — CLOSED (round 61, `expWindowStepOfAt_exact_branch_step`): reduces to the
           proven fixed-width `WindowedExpInPlaceQ.expStepInvRow_step` at `wk = wEmax`, `eOff = k·wE`.
      (2b) genuine `wk < wEmax` STEP branch-sum — CLOSED (round 62, `expWindowStepOfAt_branch_step`): the real
           `expStepInvRow_step` re-derivation over the variable-width invariant `ExpStepInvV`, with the variable
           copy `copyWindowAt (w k) (eBase + prefixW w k) 0 wM`, the digit `windowV w e k`, and the extra
           `[wM + w k, wM + wEmax)` clean-address zone (fed by `copyWindowAtV_places_windowV` /
           `copyWindowAtV_clean_high` / `windowV_testBit`).  Concrete reduced row:
           `expWindowStepOfAt_reducedRow_branch_step` (adds `(g_k^(windowV w e k)·(2^wM)^j·window wM y j) % N`).
      (2c) PASS FOLD — CLOSED (round 62): `expWindowPassOfAt` + `expWindowStepOfAt_fold_acc` (generic branch-sum
           `∑_{l<n} Tfam l (window wM y l + 2^wM·windowV w e k)`) + `expWindowPassOfAt_decode_branch_sum_acc`
           (the `.2.2.2` augend readout).
      (2d) REDUCED WRAPPER — CLOSED (round 62): `ehWindowPassReducedAt` + `ehWindowPassReducedAt_wellTyped`
           (via the shared `wellTyped_foldl_seq_range` engine) + `ehWindowPassReducedAt_decode_branch_sum_acc`
           (running sum `∑_{l<numWin} (g_k^(windowV w e k)·(2^wM)^l·window wM y l) % N`, the partial-window
           analogue of the coset `runningSum (cosetWindowConst …)`).

    The register-width alignment uses `prefixW_widthsOf` totals `ℓ+m` / `ℓ` (NOT `nE1·wE`), keeping the coherent
    QFT at width `ℓ+m` / `ℓ` so the ≥1/8−error capstone's `groupFibre_width_bridge` applies at the TRUE register
    widths (this is why partial windows, not padding).

    REMAINING (downstream of this file, for later rounds): (i) the in-place forward/inverse REDUCED round
    (pass ; acc↔y swap ; inverse pass) over `ehWindowPassReducedAt` + `mixedScheduleV_pairing`; (ii) the
    `numExpWin`-fold over exponent windows `k` giving `g^e·y mod N`; (iii) the physical/QFT deviation weld to
    the ≥1/8−error EH capstone at the partial-window register widths. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.prefixW_widthsOf
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.widthsOf_pos_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.widthsOf_exact
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.mulResidueV_mixedSchedule_eq_twoBaseTarget
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.mixedScheduleV_pairing
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.copyWindowAtV_places_windowV
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.copyWindowAtV_clean_high
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.expTableModNV_row_windowV
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.expWindowStepOfAt_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.expWindowStepOfAt_exact_eq
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.expWindowStepOfAt_exact_branch_step
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.expStepInvV_init
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.expWindowStepOfAt_branch_step
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.expWindowStepOfAt_reducedRow_branch_step
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.expWindowStepOfAt_fold_acc
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.expWindowPassOfAt_decode_branch_sum_acc
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.ehWindowPassReducedAt_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.ehWindowPassReducedAt_decode_branch_sum_acc
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.windowedExpansionV
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.windowedExpV
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.windowedExpV_modProduct
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.prefixW_partialWidths

end FormalRV.Audit.GidneyEkera2021.EHPartialWindow
