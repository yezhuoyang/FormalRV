/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.WindowDecomposition — **the windowing law, and the
  coverage obligations that were stated only in comments.**

  ## Why this file exists

  Every loop of the frozen Gidney-2025 program reads a register in `w`-bit WINDOWS: loop1 reads the
  exponent in `w1`-windows, loop3 reads `Q_dlog` and `Q_result` in `w3`-windows, loop4 reads
  `Q_residue` in `w4`-windows.  Windowing is lossless exactly when the windows COVER the value —
  and the frozen program states those coverage conditions **in comments only**:

      Gidney2025Direct.lean:2372-2373 — "the windows must COVER `dlog`, i.e. `W3a·w3 ≥ len(dlog)`,
      and the accumulator windows must cover `p`, i.e. `W3b·w3 ≥ p.bit_length()`.  Otherwise bits
      are simply not read."

  No `Valid` clause, no guard, no theorem enforced any of them (`Spec.lean` is pure layout).  This
  file supplies the law, the obligation, and — because a coverage clause nobody can violate would be
  decoration — an attributable demonstration that the shipped `smallD` environment VIOLATES it.

  ## The law is stated UNCONDITIONALLY

  `sum_windows_eq_mod` says the windowed sum is `x % 2^(W*w)` for every `x` — no hypothesis.  The
  familiar "windowing recovers `x`" is then the corollary under coverage.  Stating it this way is
  deliberate: the unconditional form cannot be vacuous, and it makes the LOSS explicit (what you get
  back is `x` truncated to `W*w` bits) rather than hiding it behind a side condition.
-/
import FormalRV.Shor.CFS.ResidueArith
import FormalRV.Shor.Program.Gidney2025Direct
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.WindowDecomposition

open FormalRV.Shor.Program.Gidney2025Direct (pAt)
open FormalRV.Shor.Program.Gidney2025Residue (bitLen)

/-! ## §1. The windowing law -/

/-- **THE WINDOWING LAW, unconditional.**  Reading `x` in `W` windows of `w` bits and re-assembling
    gives `x` truncated to `W*w` bits.  No hypothesis, so no vacuity. -/
theorem sum_windows_eq_mod (w : Nat) :
    ∀ (W x : Nat), (∑ k ∈ Finset.range W, ((x / 2 ^ (k * w)) % 2 ^ w) * 2 ^ (k * w))
      = x % 2 ^ (W * w) := by
  intro W
  induction W with
  | zero => intro x; simp [Nat.mod_one]
  | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, ih x]
      have hpow : (2 : Nat) ^ ((m + 1) * w) = 2 ^ (m * w) * 2 ^ w := by
        rw [← pow_add]; congr 1; ring
      rw [hpow, Nat.mod_mul]
      ring

/-- **Windowing is LOSSLESS under coverage** — the form the loops actually rely on. -/
theorem sum_windows_eq (w W x : Nat) (hcov : x < 2 ^ (W * w)) :
    (∑ k ∈ Finset.range W, ((x / 2 ^ (k * w)) % 2 ^ w) * 2 ^ (k * w)) = x := by
  rw [sum_windows_eq_mod w W x, Nat.mod_eq_of_lt hcov]

/-! ## §2. ★★ The law is DISCRIMINATING — windowing really does lose data without coverage

Without §2, `sum_windows_eq`'s hypothesis could be read as bookkeeping.  It is not: below coverage
the windowed read returns a DIFFERENT NUMBER, and the loop that consumes it is reading bits that
were never there. -/

-- ★ NEGATIVE CONTROL, attributable: `w = 2`, `W = 4` covers 8 bits.  At `x = 300 ≥ 256` the
-- windowed sum is `44`, not `300` — the top bits are silently dropped.
#guard (List.range 4).foldl (fun acc k => acc + ((300 / 2 ^ (k * 2)) % 2 ^ 2) * 2 ^ (k * 2)) 0 = 44

-- ★ ...and the SAME window shape is lossless one bit below the boundary, so the failure is
-- attributable to coverage and not to the window arithmetic.
#guard (List.range 4).foldl (fun acc k => acc + ((255 / 2 ^ (k * 2)) % 2 ^ 2) * 2 ^ (k * 2)) 0 = 255

/-- The loss is not a rounding artefact: below coverage the windowed value is strictly smaller. -/
theorem windows_lose_data_without_coverage (w W x : Nat) (hbad : 2 ^ (W * w) ≤ x) :
    (∑ k ∈ Finset.range W, ((x / 2 ^ (k * w)) % 2 ^ w) * 2 ^ (k * w)) < x := by
  rw [sum_windows_eq_mod w W x]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hbad

/-! ## §3. The coverage obligations, NAMED

`Gidney2025Direct.lean:2372` states these in prose.  Here they are as a `Prop`, so a claim about a
loop cannot be made without them. -/

/-- **`W` windows of `w` bits cover every value below `2^len`.**  This is the obligation each loop
    of the frozen program needs and none of them states. -/
def Covers (w W len : Nat) : Prop := len ≤ W * w

/-- `Covers` is decidable, so a call site can discharge it by evaluation rather than by hand. -/
instance (w W len : Nat) : Decidable (Covers w W len) := Nat.decLe _ _

/-- Coverage does what it is for: under it, windowing is the identity on in-range values. -/
theorem sum_windows_eq_of_covers (w W len x : Nat) (hc : Covers w W len) (hx : x < 2 ^ len) :
    (∑ k ∈ Finset.range W, ((x / 2 ^ (k * w)) % 2 ^ w) * 2 ^ (k * w)) = x :=
  sum_windows_eq w W x (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hc))

/-! ## §4. ⚠⚠ THE SHIPPED ENVIRONMENT VIOLATES THEM — measured on the real data

`smallD = … ("W3b", 4) … layoutD 12 20 16 10 3 2 3 2`, so `w3 = 2`, `W3a = W3b = 4`, `W4 = 3`,
`w4 = 3`, `ell = 16`, `cl = 16` (`Gidney2025Direct.lean:1618-1620`).

loop3's inner windows read `Q_result`, which holds a residue mod `p` — and the instance's primes are
16-bit.  `W3b · w3 = 8`.  So HALF the residue is never read. -/

-- ★ loop3's accumulator windows at `smallD` cover 8 bits; the residue needs `bitLen (pAt 0) = 16`.
#guard decide (¬ (bitLen (pAt 0) ≤ 4 * 2))
#guard decide (bitLen (pAt 0) = 16)
#guard decide (4 * 2 = 8)

-- ★ loop3's DLOG windows are equally short: `W3a · w3 = 8` against `cl = 16`.
#guard decide (¬ (16 ≤ 4 * 2))

-- ★ loop4's residue windows at `smallD`: `W4 · w4 = 9` against `ell + 1 = 17`.
#guard decide (¬ (17 ≤ 3 * 3))

-- ★ CONTROL — the obligation is SATISFIABLE, so §4 is a real failure and not an unmeetable clause:
-- at `w3 = 2` the loops need `W3a = W3b = 8`, and then coverage holds.
#guard decide (16 ≤ 8 * 2)
#guard decide (17 ≤ 6 * 3)

/-- ⚠ **At `smallD`, loop3 provably cannot read the whole residue.**  A residue as large as the
    prime does not fit the 8 bits the accumulator windows read, so the windowed value is strictly
    smaller than the residue — the loop consumes a truncated number.

    ⇒ This is the second half of why the end-to-end `#guard` at `Gidney2025Direct.lean:3005`
    exercises PLUMBING rather than this instance's arithmetic (the first half being defect D1, the
    accumulator modulus). -/
theorem smallD_loop3_windows_cannot_cover_the_residue :
    ¬ Covers 2 4 (bitLen (pAt 0)) := by
  show ¬ (bitLen (pAt 0) ≤ 4 * 2)
  have h : bitLen (pAt 0) = 16 := by rfl
  rw [h]; omega

/-! ## §5. Verifier gate -/

#verify_clean sum_windows_eq_mod
#verify_clean sum_windows_eq
#verify_clean windows_lose_data_without_coverage
#verify_clean sum_windows_eq_of_covers
#verify_clean smallD_loop3_windows_cannot_cover_the_residue

end FormalRV.Shor.ProgramAdapters.Gidney2025.WindowDecomposition
