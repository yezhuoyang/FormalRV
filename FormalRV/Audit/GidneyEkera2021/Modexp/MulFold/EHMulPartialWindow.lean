/-
  FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow — Round 71 Deliverable B: the MULTIPLICATION partial-window
  arithmetic.  The second paper-mismatch axis after the exponent partial windows (R57–R70): GE2021 scans the
  multiplication-window width `gmul ∈ {4,5,6}`, so `numWin * wM = bits` (the `bits`-wide accumulator EXACTLY tiled
  by `numWin` windows of width `wM`) does NOT hold for all scanned `gmul` unless `wM ∣ bits`.

  This file provides the multiplicand analogue of the exponent variable-window facts (all reusing the GENERIC,
  width-schedule-agnostic `EHPartialWindow` core `widthsOf`/`numWindows`/`windowV`/`windowedExpansionV`/
  `prefixW_widthsOf` — the audit (SemanticLedger Round 71 Deliverable A) confirms the forward pass is already
  width-generic): the multiplication register is tiled by `mulWidths bits wMmax := widthsOf bits wMmax` into
  `mulNumWin bits wMmax := numWindows bits wMmax` windows summing to EXACTLY `bits` (NO `wMmax ∣ bits`), the
  window-range product identity `∏_j 2^(mulWidths j) = 2^bits` (the variable-width generalization of the
  `(2^wM)^numWin = 2^bits` normalization the audit pins at `EHWindowInPlaceReducedAt.lean:496`), the multiplicand
  digit bounds/expansion, and the variable-multiplication-width reduced lookup table + its row (Deliverable D
  arithmetic: the row selected by the actual address bits is the canonical `< N` reduced offset mod N).

  Kernel-clean; no `sorry`/`native_decide`/new axioms.  Resource counting remains forbidden.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.EHPartialWindow
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow

open FormalRV.Shor.WindowedCircuit (copyWindowAt)
open FormalRV.BQAlgo (ulookup_address_idx)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (widthsOf numWindows prefixW windowV windowV_lt windowedExpansionV prefixW_widthsOf prefixW_succ
   copyWindowAtV_places_windowV copyWindowAtV_clean_high)

/-- The multiplication-width schedule: partition the `bits`-wide multiplicand/accumulator register into windows
    of width `≤ wMmax` (the last window is the remainder), so `bits` need NOT be a multiple of `wMmax`. -/
noncomputable def mulWidths (bits wMmax : Nat) : ℕ → ℕ := widthsOf bits wMmax

/-- The number of multiplication windows tiling `bits` bits with max width `wMmax`. -/
noncomputable def mulNumWin (bits wMmax : Nat) : ℕ := numWindows bits wMmax

/-- **★ Deliverable B — the multiplication register is EXACTLY tiled** (`prefixW_widthsOf` at `bits`): the
    variable multiplication windows sum to EXACTLY `bits`, with NO `wMmax ∣ bits` divisibility.  This is what
    replaces the `numWin * wM = bits` exactness assumption. -/
theorem prefixW_mulWidths (bits wMmax : Nat) (hw : 0 < wMmax) :
    prefixW (mulWidths bits wMmax) (mulNumWin bits wMmax) = bits :=
  prefixW_widthsOf bits wMmax hw

/-- **★★ The window-range PRODUCT identity** `∏_{j<n} 2^(w j) = 2^(prefixW w n)` (generic).  Induction on `n` via
    `prefixW_succ` + `pow_add`.  The variable-width tool behind the `2^bits`-vs-window-product reconciliation. -/
theorem prod_pow_widths (w : ℕ → ℕ) :
    ∀ n, (∏ j ∈ Finset.range n, 2 ^ w j) = 2 ^ prefixW w n
  | 0 => by simp [prefixW]
  | n + 1 => by
    rw [Finset.prod_range_succ, prod_pow_widths w n, prefixW_succ w n, pow_add]

/-- **★★ Deliverable B — the multiplication window-range product equals `2^bits`.**  The variable-width
    generalization of the audit's `(2^wM)^numWin = 2^bits` (`EHWindowInPlaceReducedAt.lean:496`): the product of
    the per-window ranges `∏_j 2^(mulWidths j)` equals the accumulator modulus `2^bits`, with NO `wMmax ∣ bits`. -/
theorem prod_pow_mulWidths (bits wMmax : Nat) (hw : 0 < wMmax) :
    (∏ j ∈ Finset.range (mulNumWin bits wMmax), 2 ^ (mulWidths bits wMmax) j) = 2 ^ bits := by
  rw [prod_pow_widths (mulWidths bits wMmax) (mulNumWin bits wMmax), prefixW_mulWidths bits wMmax hw]

/-- **★ Deliverable B — the multiplicand digit bound** (`windowV_lt` at the mul schedule): window `j` of the
    multiplicand is `< 2^(mulWidths j)`. -/
theorem mulDigit_lt (bits wMmax y j : Nat) :
    windowV (mulWidths bits wMmax) y j < 2 ^ (mulWidths bits wMmax) j :=
  windowV_lt (mulWidths bits wMmax) y j

/-- **★★ Deliverable B — the multiplicand windowed EXPANSION** over the variable multiplication windows:
    `y = ∑_j windowV(mulWidths) y j · 2^(offset j)` (`windowedExpansionV` at the mul schedule) for any
    `y < 2^bits`. -/
theorem mulWindowedExpansion (bits wMmax : Nat) (hw : 0 < wMmax) (y : Nat) (hy : y < 2 ^ bits) :
    y = ∑ j ∈ Finset.range (mulNumWin bits wMmax),
        windowV (mulWidths bits wMmax) y j * 2 ^ prefixW (mulWidths bits wMmax) j := by
  refine windowedExpansionV (mulWidths bits wMmax) (mulNumWin bits wMmax) y ?_
  rw [prefixW_mulWidths bits wMmax hw]; exact hy

/-! ### Deliverable D arithmetic — the variable-multiplication-width reduced lookup table + its row. -/

/-- The variable-MULTIPLICATION-width reduced-mod table.  At concatenated address `addr = v + 2^wMj·ek` (the
    multiplicand window digit `v` in the low `wMj` bits, the exponent digit `ek` above), window `j` provides
    `(g_k^(ek mod 2^wk) · 2^offsetj · v) mod N`.  The multiplication analogue of `EHPartialWindow.expTableModNV`,
    with the FIXED window offset `(2^wM)^j` replaced by the VARIABLE offset `2^offsetj` (`offsetj = prefixW mulWidths j`)
    and the FIXED window width `wM` replaced by the variable width `wMj = mulWidths j`. -/
def expTableModNMul (g_k N wMj offsetj wk addr : ℕ) : ℕ :=
  (g_k ^ ((addr / 2 ^ wMj) % 2 ^ wk) * 2 ^ offsetj * (addr % 2 ^ wMj)) % N

/-- **★★ Deliverable D — the reduced table row at a concatenated address.**  Splitting the low `wMj` bits (the
    multiplicand digit `v`) from the exponent digit `ek` gives exactly `(g_k^(ek mod 2^wk) · 2^offsetj · v) mod N`. -/
theorem expTableModNMul_row (g_k N wMj offsetj wk v ek : ℕ) (hv : v < 2 ^ wMj) :
    expTableModNMul g_k N wMj offsetj wk (v + 2 ^ wMj * ek)
      = (g_k ^ (ek % 2 ^ wk) * 2 ^ offsetj * v) % N := by
  unfold expTableModNMul
  rw [show (v + 2 ^ wMj * ek) / 2 ^ wMj = ek from by
        rw [Nat.mul_comm, Nat.add_mul_div_right v ek (Nat.two_pow_pos wMj), Nat.div_eq_of_lt hv,
            Nat.zero_add],
      show (v + 2 ^ wMj * ek) % 2 ^ wMj = v from by
        rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]

/-- **★★★ Deliverable D — the reduced table row at the ACTUAL address bits IS the canonical `< N` reduced
    offset.**  With the multiplicand window digit `v = windowV(mulWidths) y j` (`< 2^(mulWidths j)`) in the low
    bits and the ACTUAL exponent digit `windowV w e k` (`< 2^(w k)`) above, the lookup row equals
    `(g_k^(windowV w e k) · 2^(offset j) · windowV(mulWidths) y j) mod N` — the canonical `< N` reduced
    multiplicand the variable-multiplication in-place pass adds.  (No exponent-digit `% 2^(w k)` survives —
    `windowV_lt`.) -/
theorem expTableModNMul_row_actual (g_k N bits wMmax j : ℕ) (w : ℕ → ℕ) (y e k : ℕ) :
    expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)
        (windowV (mulWidths bits wMmax) y j + 2 ^ (mulWidths bits wMmax) j * windowV w e k)
      = (g_k ^ windowV w e k * 2 ^ prefixW (mulWidths bits wMmax) j
          * windowV (mulWidths bits wMmax) y j) % N := by
  rw [expTableModNMul_row g_k N _ _ (w k) (windowV (mulWidths bits wMmax) y j) (windowV w e k)
        (mulDigit_lt bits wMmax y j),
      Nat.mod_eq_of_lt (windowV_lt w e k)]

/-- **★ Deliverable D — the reduced table row is `< N`** (a legal `Z_N` residue), for `0 < N`. -/
theorem expTableModNMul_lt (g_k N wMj offsetj wk addr : ℕ) (hN : 0 < N) :
    expTableModNMul g_k N wMj offsetj wk addr < N :=
  Nat.mod_lt _ hN

/-! ### Deliverable C — CROSSING INTO THE SYNTACTIC GATE: the variable-multiplication-window copy places the
    multiplicand digit `windowV mulWidths y j` into the lookup address, leaving unused high bits clean. -/

/-- **★★★ Deliverable C — the SYNTACTIC variable-multiplication-window copy places the multiplicand digit into
    the lookup address.**  `copyWindowAt (mulWidths j) (yBase + prefixW mulWidths j) 0 0` is the FIXED-footprint
    copy that reads the `j`-th multiplication window's `mulWidths j` bits from the multiplicand register at OFFSET
    `prefixW mulWidths j` (as LOCAL window `0`, so the layout does NOT shift per window) into the LOW lookup-address
    bits `[0, mulWidths j)`.  On any clean-address branch encoding `y` at `yBase`, address bit `i` becomes exactly
    `(windowV mulWidths y j).testBit i` — a `Gate.applyNat` theorem on the REAL syntactic object.  A direct
    instantiation of the (width- and offset-generic) Round-59 exponent copy `copyWindowAtV_places_windowV` at the
    multiplication schedule with destination `0`. -/
theorem copyMulWindow_places_mulDigit (bits wMmax j yBase y : Nat) (f : Nat → Bool)
    (hsrc : 2 * (0 + (mulWidths bits wMmax) j) ≤ yBase + prefixW (mulWidths bits wMmax) j)
    (hclean : ∀ i, i < (mulWidths bits wMmax) j → f (ulookup_address_idx (0 + i)) = false)
    (henc : ∀ i, i < (mulWidths bits wMmax) j →
      f (yBase + prefixW (mulWidths bits wMmax) j + i) = y.testBit (prefixW (mulWidths bits wMmax) j + i))
    (i : ℕ) (hi : i < (mulWidths bits wMmax) j) :
    FormalRV.BQAlgo.Gate.applyNat
        (copyWindowAt ((mulWidths bits wMmax) j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0) f
        (ulookup_address_idx (0 + i))
      = (windowV (mulWidths bits wMmax) y j).testBit i :=
  copyWindowAtV_places_windowV (mulWidths bits wMmax) j 0 yBase y f hsrc hclean henc i hi

/-- **★★ Deliverable C — the variable-multiplication-window copy leaves UNUSED HIGH address bits clean.**  Any
    address bit `r ≥ mulWidths j` (above the copied multiplicand digit) is untouched, so the fixed lookup-address
    footprint is stable across windows even when the per-window widths vary.  Instantiation of Round-60
    `copyWindowAtV_clean_high`. -/
theorem copyMulWindow_clean_high (bits wMmax j yBase : Nat) (f : Nat → Bool) (r : ℕ)
    (hr : 0 + (mulWidths bits wMmax) j ≤ r) (hf : f (ulookup_address_idx r) = false) :
    FormalRV.BQAlgo.Gate.applyNat
        (copyWindowAt ((mulWidths bits wMmax) j) (yBase + prefixW (mulWidths bits wMmax) j) 0 0) f
        (ulookup_address_idx r)
      = false :=
  copyWindowAtV_clean_high (mulWidths bits wMmax) j 0 yBase f r hr hf

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.copyMulWindow_places_mulDigit
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.copyMulWindow_clean_high
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.prefixW_mulWidths
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.prod_pow_mulWidths
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.mulDigit_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.mulWindowedExpansion
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.expTableModNMul_row
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.expTableModNMul_row_actual
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow.expTableModNMul_lt

end FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow
