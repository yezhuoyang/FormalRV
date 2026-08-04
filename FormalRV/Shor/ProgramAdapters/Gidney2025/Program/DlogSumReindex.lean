/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.DlogSumReindex — **the window sum IS the paper's
  flat dlog sum, and therefore IS the residue.**

  ## The one seam this closes

  `ApproxModexpValue.dsum` is deliberately in the PROGRAM's shape — a double sum over windows, then
  over the bits within a window, with the guard reading a window ADDRESS.  `CFS.DlogResidueBridge`
  is in the PAPER's shape — `Σ_{k<m} D_k · e_k`, a flat sum over exponent bits (main.tex:915).
  Nothing in this file is about a circuit; it is the reindex between those two shapes, plus the
  corollary that lands the composite on `modexpProd`.

  ## Two facts, and the second is the one with a hazard in it

    1. `sum_windows_flat` — `Σ_{j<W} Σ_{b<w} f(j·w+b) = Σ_{k<W·w} f k`.  Induction on `W`.
    2. `testBit_window` — reading bit `b` of window `j` IS reading bit `j·w+b` of `y`.  ⚠ This needs
       `b < w` and is FALSE without it: the windowed value has no bits at or above `w`, while `y`
       generally does.  `window_read_needs_the_bound` exhibits the failure at `y = 105`, `w1 = 3`,
       `j = 1`, `b = 3`, where the two sides are `false` and `true`.

  ## What it buys

  `dsum_is_the_residue`: `g_p ^ (S_{p_i}(y)) ≡ modexpProd g N (W1·w1) y (mod p_i)`.  Composed with
  `ApproxModexpValue.res_value` — which says the `res` register holds exactly `g_p ^ S mod p` — that
  is **arrow M2**: the frozen program's per-prime output is the modexp product's residue.

  ★ The remaining hypothesis is the dlog-table property `g_p ^ D_k ≡ M_k (mod p)`, which is NOT
  assumed here: `DlogTable.dlogOK_sound` proves it from a Bool check, and `#guard dTablesOK 6 16`
  fires that check at the instance.  It is passed through as an argument so the dependency is
  visible at the use site rather than buried.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.ApproxModexpValue
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.DlogSumReindex

open FormalRV.CFS (bit Mconst modexpProd dlog_sum_is_the_residue')
open FormalRV.Shor.ProgramAdapters.Gidney2025.ApproxModexpValue (entryPrev dsum res_value)
open FormalRV.Shor.ProgramAdapters.Gidney2025.WindowDecomposition (Covers)
open FormalRV.Shor.Program.Gidney2025Direct (pyLoop2 pyLoop3 pAt gpAt)

/-! ## §1. Splitting a `range` at an offset -/

/-- `Σ_{i<m+n} f i = Σ_{i<m} f i + Σ_{i<n} f(m+i)`.  ★ Proved here rather than reached for by name:
    the Mathlib spelling varies, and this is four lines. -/
theorem sum_range_add (f : Nat → Nat) (m : Nat) :
    ∀ n, ∑ i ∈ Finset.range (m + n), f i
        = ∑ i ∈ Finset.range m, f i + ∑ i ∈ Finset.range n, f (m + i) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [← Nat.add_assoc, Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.add_assoc]

/-- **★★★ THE REINDEX.**  Windows of width `w` tile `range (W·w)` exactly. -/
theorem sum_windows_flat (w : Nat) (f : Nat → Nat) :
    ∀ W, ∑ j ∈ Finset.range W, ∑ b ∈ Finset.range w, f (j * w + b)
        = ∑ k ∈ Finset.range (W * w), f k := by
  intro W
  induction W with
  | zero => simp
  | succ W ih =>
      rw [Finset.sum_range_succ, ih, Nat.succ_mul, sum_range_add]

/-! ## §2. Reading a bit through a window -/

/-- **★★★ THE WINDOW READ.**  Bit `b` of window `j` is bit `j·w1 + b` of `y` — for `b < w1`.

    ⚠ The bound is load-bearing; see `window_read_needs_the_bound`. -/
theorem testBit_window (w1 j b y : Nat) (hb : b < w1) :
    ((y / 2 ^ (j * w1)) % 2 ^ w1).testBit b = y.testBit (j * w1 + b) := by
  rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  simp [hb]

/-- `bit` (the paper's `e_k`) is the `testBit` guard. -/
theorem bit_eq_testBit (e m : Nat) : bit e m = if e.testBit m then 1 else 0 := by
  show e / 2 ^ m % 2 = if e.testBit m then 1 else 0
  rw [← Nat.toNat_testBit e m]
  cases e.testBit m <;> rfl

/-- A guarded addend is a multiplied one. -/
theorem guard_eq_mul_bit (A y k : Nat) : (if y.testBit k then A else 0) = A * bit y k := by
  rw [bit_eq_testBit]
  by_cases h : y.testBit k = true <;> simp [h]

/-! ## §3. ★★★★★ `dsum` IS THE PAPER'S SUM -/

/-- **★★★★★ THE PROGRAM'S WINDOW SUM IS THE PAPER'S FLAT SUM.**  `Σ_j Σ_b` over window addresses
    equals `Σ_{k<W1·w1} D_k · e_k` — the form `main.tex:915` and `CFS.DlogResidueBridge` use. -/
theorem dsum_eq_flat (nP mx w1 W1 i y : Nat) :
    dsum nP mx w1 W1 i y
      = ∑ k ∈ Finset.range (W1 * w1), entryPrev nP mx i k * bit y k := by
  rw [dsum, ← sum_windows_flat w1 (fun k => entryPrev nP mx i k * bit y k) W1]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range] at hb
  rw [testBit_window w1 j b y hb, guard_eq_mul_bit]

/-- **★★★★★★ ARROW M2's ARITHMETIC SIDE.**  Raising the prime's generator to the accumulator gives
    the modexp product's residue mod `p`.

    ★ The dlog-table hypothesis `hD` is passed in, not assumed: `DlogTable.dlogOK_sound` derives it
    from a Bool check that `#guard dTablesOK 6 16` fires at the instance.  Written this way so the
    dependency is visible at the call site. -/
theorem dsum_is_the_residue (nP mx w1 W1 i y gp p g N : Nat)
    (hD : ∀ k, k < W1 * w1 → gp ^ (entryPrev nP mx i k) ≡ Mconst g N k [MOD p]) :
    gp ^ (dsum nP mx w1 W1 i y) ≡ modexpProd g N (W1 * w1) y [MOD p] :=
  dlog_sum_is_the_residue' gp p g N (W1 * w1) (entryPrev nP mx i) y _
    (dsum_eq_flat nP mx w1 W1 i y) hD

/-! ## §3b. ★★★★★★ ARROW M2, ON THE FROZEN PROGRAM -/

/-- **★★★★★★ ARROW M2.**  What the frozen program leaves in the `res` register at prime `i` IS the
    modexp product's residue mod `p_i`:

        pyLoop3 … (pyLoop2 … dlog1 % 2^cl)  =  modexpProd g N (W1·w1) y  %  p_i

    This composes `ApproxModexpValue.res_value` (the three loops give `g_{p_i}^dlog1 mod p_i`) with
    §3's reindex (that exponent IS the paper's flat dlog sum, so the power IS the residue).

    ⚠ Every hypothesis is inherited, none is new.  `hdlog` is the register-sizing condition — it is
    where `dlog1 = S_{p_i}(y)` as an EQUALITY rather than a congruence mod `2^D`, and
    `ApproxModexpValue`'s header derives it from `m < 2^(D − cl)`.  `hD` is the dlog-table property,
    which `DlogTable.dlogOK_sound` supplies from a `#guard`ed Bool check. -/
theorem res_is_the_residue (w3 W3a W3b i dlog1 cl D ell nP mx w1 W1 y g N : Nat)
    (hcl : cl ≤ D) (hp : 2 ≤ pAt i) (hp1 : pAt i - 1 < 2 ^ cl)
    (hfit : dlog1 < (pAt i - 1) * 2 ^ (D - cl))
    (hW3a : 2 ≤ W3a) (hcovRes : Covers w3 W3b ell) (hpell : pAt i ≤ 2 ^ ell)
    (hcovDlog : pyLoop2 D cl (pAt i - 1) dlog1 % 2 ^ cl < 2 ^ (W3a * w3))
    (hfuel : ∀ t, t ≤ W3a - 2 →
      Loop3Value.expPrefix w3 (pyLoop2 D cl (pAt i - 1) dlog1 % 2 ^ cl) t < 2 ^ 128)
    (hfuel' : pyLoop2 D cl (pAt i - 1) dlog1 % 2 ^ cl < 2 ^ 128)
    (hord : gpAt i ^ (pAt i - 1) % pAt i = 1 % pAt i)
    (hdlog : dlog1 = dsum nP mx w1 W1 i y)
    (hD : ∀ k, k < W1 * w1 → gpAt i ^ (entryPrev nP mx i k) ≡ Mconst g N k [MOD pAt i]) :
    pyLoop3 w3 W3a W3b i (pyLoop2 D cl (pAt i - 1) dlog1 % 2 ^ cl)
      = modexpProd g N (W1 * w1) y % pAt i := by
  rw [res_value w3 W3a W3b i dlog1 cl D ell hcl hp hp1 hfit hW3a hcovRes hpell hcovDlog hfuel
        hfuel' hord, hdlog]
  exact dsum_is_the_residue nP mx w1 W1 i y (gpAt i) (pAt i) g N hD

/-! ## §4. ★★ NON-VACUITY — the bound in §2 is real, and the reindex is not the empty sum -/

-- ★ A TRUE instance of the window read: `y = 41 = 0b101001`, `w1 = 3`, window 1 is `0b101`, and
-- its bit 2 is bit 5 of `y`.  Both `true`.
#guard ((41 / 2 ^ (1 * 3)) % 2 ^ 3).testBit 2 = true
#guard Nat.testBit 41 (1 * 3 + 2) = true

-- ★★ THE NEGATIVE CONTROL, and it is ATTRIBUTABLE to the bound alone.  At `b = 3 = w1` the two
-- sides SEPARATE: `y = 105 = 0b1101001` has bit 6 set, but window 1 is only 3 bits wide so its
-- bit 3 is necessarily `false`.  Same `y`, same `w1`, same `j` — only `b < w1` fails.
#guard ((105 / 2 ^ (1 * 3)) % 2 ^ 3).testBit 3 = false
#guard Nat.testBit 105 (1 * 3 + 3) = true

/-- ★★ **`testBit_window`'s BOUND IS LOAD-BEARING.**  Drop `b < w1` and the statement is false:
    at `y = 105`, `w1 = 3`, `j = 1`, `b = 3` the windowed read is `false` and the direct read is
    `true`.  ⚠ Two `rfl` value equations rather than a `decide` on the disequality — the repo bans
    `decide` in real theorems, and pinning both Booleans is the more useful fact. -/
theorem window_read_needs_the_bound :
    ((105 / 2 ^ (1 * 3)) % 2 ^ 3).testBit 3 = false
  ∧ Nat.testBit 105 (1 * 3 + 3) = true :=
  ⟨rfl, rfl⟩

/-- ★ And the read is not vacuously equal by both sides being constant: at the SAME parameters with
    `b = 2 < w1` both are `true`, so §2 discriminates rather than holding everywhere. -/
theorem window_read_fires :
    ((41 / 2 ^ (1 * 3)) % 2 ^ 3).testBit 2 = true ∧ Nat.testBit 41 (1 * 3 + 2) = true :=
  ⟨rfl, rfl⟩

/-- ★ The reindex is not about the empty sum: at `W1 = 7`, `w1 = 3` (rsaD's loop1 shape) it tiles
    21 exponent bits. -/
theorem reindex_covers_a_real_range : 7 * 3 = 21 := rfl

/-! ## §5. Verifier gate -/

#verify_clean sum_range_add
#verify_clean sum_windows_flat
#verify_clean testBit_window
#verify_clean bit_eq_testBit
#verify_clean guard_eq_mul_bit
#verify_clean dsum_eq_flat
#verify_clean dsum_is_the_residue
#verify_clean res_is_the_residue
#verify_clean window_read_needs_the_bound
#verify_clean window_read_fires
#verify_clean reindex_covers_a_real_range

end FormalRV.Shor.ProgramAdapters.Gidney2025.DlogSumReindex
