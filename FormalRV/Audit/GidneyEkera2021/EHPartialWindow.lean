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
import FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHPartialWindow

open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)
open FormalRV.Shor.WindowedCircuit
  (copyWindowAt copyWindowAt_copies copyWindowAt_ctrl_ne copyWindowAt_frame ulookup_address_idx_ne
   copyWindowAt_wellTyped lookupAddAtOf expWindowStepOf ExpStepInv expStepInvT_step)
open FormalRV.BQAlgo (ulookup_address_idx)
open FormalRV.Shor.WindowedArith (window)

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

/-! ### Documentation — how the one-pass reduced in-place SYNTACTIC theorem must generalize.

    (1) TWO-BASE RESIDUE — DONE (above), `mulResidueV_mixedSchedule_eq_twoBaseTarget`: for the concatenated
    width schedule (`w₂` for `y`, `w₁` for `x`, e.g. `widthsOf (ℓ) wE` / `widthsOf (ℓ+m) wE` with partial final
    windows), the mixed-schedule variable-width residue over `x·2^LY + y` equals `ehModexpGroupTarget g y_inv N
    x y`.  The ARITHMETIC is unchanged from the fixed-width `EHTwoBaseFold` version — only the digit widths vary.

    (2) THE SYNTACTIC VARIABLE-OFFSET STEP — the `Gate` and its structure are DONE (rounds 59/60):
    `expWindowStepOfAt` (the fixed-footprint variable-offset 5-gate step) + `expWindowStepOfAt_wellTyped`;
    `copyWindowAtV_places_windowV` (the exp copy places `windowV w e k` into the lookup address, `Gate.applyNat`);
    `copyWindowAtV_clean_high` (unused high address bits stay clean); `expTableModNV`/`expTableModNV_row_windowV`
    (the variable-width reduced table + its row `(g_k^(windowV w e k)·(2^wM)^j·v) % N`, masking unused high bits).

    REMAINING (the one un-landed piece): the STEP BRANCH-SUM `Gate.applyNat (expWindowStepOfAt …)` ⟹ `ExpStepInv`
    accumulator shifted by the row value — this is the ~200-line `WindowedExpInPlaceQ.expStepInvRow_step`
    re-derivation with the variable copy substituted (the existing proof bakes in `copyWindowAt wE eBase k wM`;
    it is NOT a definitional reduction since `0·wE` is not defeq `0` for variable `wE`).  The address decode
    (`copyWindowAtV_places_windowV`), the clean frame, the table row, and the pairing (`mixedScheduleV_pairing`)
    above are its verified inputs; the register-width alignment then uses `prefixW_widthsOf` totals `ℓ+m` / `ℓ`
    (NOT `nE1·wE`), which keeps the coherent QFT at width `ℓ+m` / `ℓ` so the ≥1/8−error capstone's
    `groupFibre_width_bridge` applies at the true register widths (this is why partial windows, not padding). -/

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
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.windowedExpansionV
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.windowedExpV
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.windowedExpV_modProduct
#verify_clean FormalRV.Audit.GidneyEkera2021.EHPartialWindow.prefixW_partialWidths

end FormalRV.Audit.GidneyEkera2021.EHPartialWindow
