import Mathlib.Tactic
import FormalRV.Verifier.ProofGate

/-!
# Window products of a two-base exponentiation `g^x * h^y mod N`

The exponent word `x + 2^mx * y` of `m` bits is cut into windows of `w` bits, and window `j` at
address `a` selects the bits `j*w + b` with `bit(a, b) = 1`. This module defines the exponents of
`g` and `h` that an address selects (`winExpG`, `winExpH`) and the window product
`winProd = g^.. * h^.. mod N`, whose discrete-logarithm table modulo small primes a windowed
residue-number exponentiation looks up (Gidney 2025, loop 1: `winBitG`, `winBitH`, `winProd` of
`Gidney2025.prog`). For a window that does not straddle `mx` it proves closed forms: the product is
a power of `g^(2^(j*w)) mod N` or of `h^(2^(j*w - mx)) mod N` (`winExpG_eq`, `winExpH_of_le`,
`winExpH_of_ge`, `winProd_of_le`, `winProd_of_ge`).
-/

namespace FormalRV.Shor.Witness

/-- The exponent of `g` that address `a` selects in window `j`:
`Σ b < w . bit(a, b) * winBitG(w, mx, j, b)`. -/
def winExpG (w mx j a : ℕ) : ℕ :=
  ∑ b ∈ Finset.range w,
    (if a.testBit b then 1 else 0) * (if j * w + b < mx then 2 ^ (j * w + b) else 0)

/-- The exponent of `h` that address `a` selects in window `j`:
`Σ b < w . bit(a, b) * winBitH(w, mx, j, b)`, with the exponent word `m` bits long. -/
def winExpH (w mx m j a : ℕ) : ℕ :=
  ∑ b ∈ Finset.range w, (if a.testBit b then 1 else 0) *
    ((if j * w + b < mx then 0 else 2 ^ (j * w + b - mx)) * (if j * w + b < m then 1 else 0))

/-- The window product `winProd(w, mx, j, a)` at bases `g`, `h` and modulus `N`. -/
def winProd (g h N w mx m j a : ℕ) : ℕ :=
  g ^ winExpG w mx j a % N * (h ^ winExpH w mx m j a % N) % N

/-- The bits of `a` below `min n k`, weighted, are `a mod 2^(min n k)`. -/
theorem sum_testBit_two_pow_lt (a k : ℕ) : ∀ n : ℕ,
    ∑ b ∈ Finset.range n, (if a.testBit b then 1 else 0) * (if b < k then 2 ^ b else 0) =
      a % 2 ^ min n k
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_testBit_two_pow_lt a k n]
    have hbit : (if a.testBit n then 1 else 0) = a / 2 ^ n % 2 := by
      rw [← Nat.toNat_testBit]; cases a.testBit n <;> rfl
    by_cases hn : n < k
    · rw [ite_eq_left hn, min_eq_left hn.le, min_eq_left (show n + 1 ≤ k from hn), Nat.mod_pow_succ,
        hbit, Nat.mul_comm]
    · rw [ite_eq_right hn, Nat.mul_zero, Nat.add_zero, min_eq_right (Nat.le_of_not_lt hn),
        min_eq_right ((Nat.le_of_not_lt hn).trans (Nat.le_add_right n 1))]

/-- The `g` exponent of a window: the address bits below `mx - j*w`, shifted to the window. -/
theorem winExpG_eq (w mx j a : ℕ) :
    winExpG w mx j a = a % 2 ^ min w (mx - j * w) * 2 ^ (j * w) := by
  rw [← sum_testBit_two_pow_lt, Finset.sum_mul, winExpG]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : j * w + b < mx
  · rw [ite_eq_left hb, ite_eq_left (show b < mx - j * w by omega)]; ring
  · rw [ite_eq_right hb, ite_eq_right (show ¬ b < mx - j * w by omega)]; ring

/-- A window below `mx` selects nothing of `h`. -/
theorem winExpH_of_le {w mx j : ℕ} (m a : ℕ) (hj : (j + 1) * w ≤ mx) :
    winExpH w mx m j a = 0 := by
  have h1 : (j + 1) * w = j * w + w := by ring
  rw [winExpH]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hb' : j * w + b < mx := by have := Finset.mem_range.mp hb; omega
  rw [ite_eq_left hb', Nat.zero_mul, Nat.mul_zero]

/-- The `h` exponent of a window at or above `mx`: the address bits below `m - j*w`, shifted. -/
theorem winExpH_of_ge {w mx j : ℕ} (m a : ℕ) (hj : mx ≤ j * w) :
    winExpH w mx m j a = a % 2 ^ min w (m - j * w) * 2 ^ (j * w - mx) := by
  rw [← sum_testBit_two_pow_lt, Finset.sum_mul, winExpH]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ite_eq_right (show ¬ j * w + b < mx by omega)]
  by_cases hb : j * w + b < m
  · rw [ite_eq_left hb, ite_eq_left (show b < m - j * w by omega),
      show j * w + b - mx = b + (j * w - mx) by omega]
    ring
  · rw [ite_eq_right hb, ite_eq_right (show ¬ b < m - j * w by omega)]; ring

/-- ★ A window below `mx` is a power of the base `g^(2^(j*w)) mod N`. -/
theorem winProd_of_le {N w mx j : ℕ} (g h m a : ℕ) (hN : 1 < N) (hj : (j + 1) * w ≤ mx) :
    winProd g h N w mx m j a = (g ^ 2 ^ (j * w) % N) ^ (a % 2 ^ w) % N := by
  have h1 : (j + 1) * w = j * w + w := by ring
  have hmin : min w (mx - j * w) = w := by omega
  rw [winProd, winExpG_eq, hmin, winExpH_of_le m a hj, pow_zero, Nat.mod_eq_of_lt hN, mul_one,
    Nat.mod_mod, mul_comm, pow_mul, ← Nat.pow_mod]

/-- ★ A window at or above `mx` is a power of the base `h^(2^(j*w - mx)) mod N`. -/
theorem winProd_of_ge {N w mx j : ℕ} (g h m a : ℕ) (hN : 1 < N) (hj : mx ≤ j * w) :
    winProd g h N w mx m j a =
      (h ^ 2 ^ (j * w - mx) % N) ^ (a % 2 ^ min w (m - j * w)) % N := by
  have hmin : min w (mx - j * w) = 0 := by omega
  rw [winProd, winExpG_eq, hmin, pow_zero, Nat.mod_one, zero_mul, pow_zero, Nat.mod_eq_of_lt hN,
    one_mul, Nat.mod_mod, winExpH_of_ge m a hj, mul_comm, pow_mul, ← Nat.pow_mod]

#verify_clean sum_testBit_two_pow_lt
#verify_clean winExpG_eq
#verify_clean winExpH_of_le
#verify_clean winExpH_of_ge
#verify_clean winProd_of_le
#verify_clean winProd_of_ge

end FormalRV.Shor.Witness
