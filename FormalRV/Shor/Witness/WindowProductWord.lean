/-
  The product of the window products over an exponent word.

  `WindowProducts` gives one window: `winProd g h N w mx m j a`, a number below `N`.  A windowed
  residue-number exponentiation (Gidney 2025, loop 1) reads the `m`-bit exponent word `y` in `W`
  windows of `w` bits and multiplies the selected window products; `winWord` is that product over
  the integers.  It is below `N ^ W` (`winWord_lt`), which is why a residue system with
  `∏ P ≥ N ^ W` holds it without wrap-around, and modulo `N` it is the two-base power
  `g ^ (y mod 2^mx) * h ^ (y / 2^mx)` (`winWord_mod_of_lt`), for every window layout that covers
  the word, including a window that straddles `mx`.
-/
import Mathlib.Tactic
import FormalRV.Shor.Witness.WindowProducts
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.Witness

open Finset

/-- The product, over `W` windows of `w` bits, of the window products the exponent word `y`
selects: window `j` reads the address `y / 2^(j*w) % 2^w`. Each factor is below `N`. -/
def winWord (g h N w mx m W y : ℕ) : ℕ :=
  ∏ j ∈ range W, winProd g h N w mx m j (y / 2 ^ (j * w) % 2 ^ w)

/-- The window product is a residue of `N`. -/
theorem winProd_lt (g h N w mx m j a : ℕ) (hN : 0 < N) : winProd g h N w mx m j a < N :=
  Nat.mod_lt _ hN

/-- ★ The product of `W ≥ 1` window products is below `N ^ W`. -/
theorem winWord_lt (g h N w mx m W y : ℕ) (hN : 0 < N) (hW : 0 < W) :
    winWord g h N w mx m W y < N ^ W := by
  calc winWord g h N w mx m W y ≤ ∏ _j ∈ range W, (N - 1) :=
        prod_le_prod' fun j _ => Nat.le_sub_one_of_lt (winProd_lt g h N w mx m j _ hN)
    _ = (N - 1) ^ W := by rw [prod_const, card_range]
    _ < N ^ W := Nat.pow_lt_pow_left (by omega) hW.ne'

/-- A sum over the bits of every window is a sum over the bits of the word. -/
private theorem sum_window_bits (w y : ℕ) (F : ℕ → ℕ) : ∀ W : ℕ,
    ∑ j ∈ range W, ∑ b ∈ range w,
      (if (y / 2 ^ (j * w) % 2 ^ w).testBit b then 1 else 0) * F (j * w + b) =
    ∑ k ∈ range (W * w), (if y.testBit k then 1 else 0) * F k
  | 0 => by simp
  | W + 1 => by
    rw [sum_range_succ, sum_window_bits w y F W, Nat.succ_mul, sum_range_add]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (mem_range.mp hb),
      Bool.true_and, Nat.add_comm b]

/-- ★ The `g` exponents of all windows add up to the low `mx` bits of the word. -/
theorem sum_winExpG (w mx W y : ℕ) (hmx : mx ≤ W * w) :
    ∑ j ∈ range W, winExpG w mx j (y / 2 ^ (j * w) % 2 ^ w) = y % 2 ^ mx := by
  simp only [winExpG]
  rw [sum_window_bits w y (fun k => if k < mx then 2 ^ k else 0) W, sum_testBit_two_pow_lt,
    min_eq_right hmx]

/-- ★ The `h` exponents of all windows add up to the bits `mx ≤ k < m` of the word, shifted. -/
theorem sum_winExpH (w mx m W y : ℕ) (hmx : mx ≤ m) (hm : m ≤ W * w) :
    ∑ j ∈ range W, winExpH w mx m j (y / 2 ^ (j * w) % 2 ^ w) = y / 2 ^ mx % 2 ^ (m - mx) := by
  have hhigh := sum_testBit_two_pow_lt (y / 2 ^ mx) (m - mx) (W * w - mx)
  rw [min_eq_right (show m - mx ≤ W * w - mx by omega)] at hhigh
  simp only [winExpH]
  rw [sum_window_bits w y
    (fun k => (if k < mx then 0 else 2 ^ (k - mx)) * (if k < m then 1 else 0)) W,
    show W * w = mx + (W * w - mx) by omega, sum_range_add,
    sum_eq_zero fun k hk => by rw [if_pos (mem_range.mp hk), zero_mul, mul_zero], zero_add,
    ← hhigh]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_div_two_pow, Nat.add_comm i mx, if_neg (show ¬ mx + i < mx by omega),
    Nat.add_sub_cancel_left]
  by_cases hi : i < m - mx
  · rw [if_pos hi, if_pos (show mx + i < m by omega), mul_one]
  · rw [if_neg hi, if_neg (show ¬ mx + i < m by omega), mul_zero]

/-- ★★ **The window products multiply out to the two-base power.** For windows that cover the
`m`-bit exponent word (`mx ≤ m ≤ W*w`), modulo `N`. -/
theorem winWord_mod (g h N w mx m W y : ℕ) (hmx : mx ≤ m) (hm : m ≤ W * w) :
    winWord g h N w mx m W y % N = g ^ (y % 2 ^ mx) * h ^ (y / 2 ^ mx % 2 ^ (m - mx)) % N := by
  rw [winWord, prod_nat_mod,
    prod_congr rfl fun j _ => show winProd g h N w mx m j (y / 2 ^ (j * w) % 2 ^ w) % N =
        g ^ winExpG w mx j (y / 2 ^ (j * w) % 2 ^ w) *
          h ^ winExpH w mx m j (y / 2 ^ (j * w) % 2 ^ w) % N by
      rw [winProd, Nat.mod_mod, ← Nat.mul_mod],
    ← prod_nat_mod, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum,
    sum_winExpG w mx W y (hmx.trans hm), sum_winExpH w mx m W y hmx hm]

/-- ★★ For an exponent word below `2^m`: `g^(y mod 2^mx) · h^(y / 2^mx)` modulo `N`. -/
theorem winWord_mod_of_lt (g h N w mx m W y : ℕ) (hmx : mx ≤ m) (hm : m ≤ W * w)
    (hy : y < 2 ^ m) :
    winWord g h N w mx m W y % N = g ^ (y % 2 ^ mx) * h ^ (y / 2 ^ mx) % N := by
  rw [winWord_mod g h N w mx m W y hmx hm, Nat.mod_eq_of_lt (a := y / 2 ^ mx)]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos mx), ← pow_add, Nat.sub_add_cancel hmx]
  exact hy

#verify_clean winWord_lt
#verify_clean sum_winExpG
#verify_clean sum_winExpH
#verify_clean winWord_mod
#verify_clean winWord_mod_of_lt

end FormalRV.Shor.Witness
