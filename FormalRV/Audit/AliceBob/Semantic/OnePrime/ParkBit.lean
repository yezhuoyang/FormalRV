import Mathlib.Data.Nat.Bitwise
import FormalRV.Verifier.ProofGate

/-!
# A word with two of its bits exchanged

`parkBit i j d` is the word `d` with its bits `i` and `j` exchanged. `abOnePrime` exchanges rail 1
of position `cl` of the discrete-logarithm register with rail 1 of its top position `D + 1`, so the
register's word `d` becomes `parkBit cl (D + 1) d`.

`testBit_parkBit` reads every bit of the exchanged word, and `parkBit_parkBit` states that the
exchange is an involution. For a word below `2 ^ (D + 1)` and `cl ≤ D`, the top position holds
`0`: the exchanged word is below `2 ^ (D + 2)` (`parkBit_top_lt`), its bit `cl` is `0`
(`parkBit_top_bit`), its bit `D + 1` is bit `cl` of `d` (`parkBit_top_parked`), and its low
`cl + 1` bits are the low `cl` bits of `d` (`parkBit_top_mod_succ`). The bits below both
positions are unchanged (`parkBit_mod`, `parkBit_top_mod`), and a word whose bit `cl` is `0` is
unchanged (`parkBit_top_of_bit`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

/-- the word `d` with its bits `i` and `j` exchanged -/
def parkBit (i j d : Nat) : Nat :=
  if d.testBit i = d.testBit j then d else d ^^^ (2 ^ i ^^^ 2 ^ j)

/-- a word whose bits `i` and `j` agree is unchanged -/
theorem parkBit_of_eq {i j d : Nat} (h : d.testBit i = d.testBit j) : parkBit i j d = d :=
  ite_eq_left h

/-- Bit `i` of the exchanged word is bit `j` of the word, bit `j` is bit `i`, and every other
bit is unchanged. -/
theorem testBit_parkBit (i j d k : Nat) :
    (parkBit i j d).testBit k =
      if k = i then d.testBit j else if k = j then d.testBit i else d.testBit k := by
  unfold parkBit
  by_cases h : d.testBit i = d.testBit j
  · rw [ite_eq_left h]
    by_cases h1 : k = i
    · rw [ite_eq_left h1, h1, h]
    · rw [ite_eq_right h1]
      by_cases h2 : k = j
      · rw [ite_eq_left h2, h2, h]
      · rw [ite_eq_right h2]
  · have hij : i ≠ j := fun e ↦ h (by rw [e])
    rw [ite_eq_right h, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases h1 : k = i
    · rw [ite_eq_left h1, h1, decide_eq_true (rfl : i = i), decide_eq_false (Ne.symm hij)]
      revert h
      cases d.testBit i <;> cases d.testBit j <;> simp
    · rw [ite_eq_right h1, decide_eq_false (Ne.symm h1)]
      by_cases h2 : k = j
      · rw [ite_eq_left h2, h2, decide_eq_true (rfl : j = j)]
        revert h
        cases d.testBit i <;> cases d.testBit j <;> simp
      · rw [ite_eq_right h2, decide_eq_false (Ne.symm h2)]
        simp

/-- bit `i` of the exchanged word is bit `j` of the word -/
theorem testBit_parkBit_left (i j d : Nat) : (parkBit i j d).testBit i = d.testBit j := by
  rw [testBit_parkBit, ite_eq_left rfl]

/-- bit `j` of the exchanged word is bit `i` of the word -/
theorem testBit_parkBit_right (i j d : Nat) : (parkBit i j d).testBit j = d.testBit i := by
  rw [testBit_parkBit]
  by_cases h : j = i
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h, ite_eq_left rfl]

/-- a bit at neither position is unchanged -/
theorem testBit_parkBit_off {i j d k : Nat} (hi : k ≠ i) (hj : k ≠ j) :
    (parkBit i j d).testBit k = d.testBit k := by
  rw [testBit_parkBit, ite_eq_right hi, ite_eq_right hj]

/-- exchanging the two bits twice gives the word back -/
theorem parkBit_parkBit (i j d : Nat) : parkBit i j (parkBit i j d) = d := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h1 : k = i
  · rw [h1, testBit_parkBit_left, testBit_parkBit_right]
  · by_cases h2 : k = j
    · rw [h2, testBit_parkBit_right, testBit_parkBit_left]
    · rw [testBit_parkBit_off h1 h2, testBit_parkBit_off h1 h2]

/-- the exchange does not depend on the order of the two positions -/
theorem parkBit_comm (i j d : Nat) : parkBit i j d = parkBit j i d := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h1 : k = i
  · rw [h1, testBit_parkBit_left, testBit_parkBit_right]
  · by_cases h2 : k = j
    · rw [h2, testBit_parkBit_right, testBit_parkBit_left]
    · rw [testBit_parkBit_off h1 h2, testBit_parkBit_off h2 h1]

/-- a word below `2 ^ n` stays below `2 ^ n` when both positions are below `n` -/
theorem parkBit_lt {i j n d : Nat} (hi : i < n) (hj : j < n) (hd : d < 2 ^ n) :
    parkBit i j d < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [testBit_parkBit_off (by omega) (by omega)]
  exact Nat.testBit_lt_two_pow (hd.trans_le (Nat.pow_le_pow_right (by decide) hk))

/-- the bits below both positions are unchanged -/
theorem parkBit_mod {i j n : Nat} (d : Nat) (hi : n ≤ i) (hj : n ≤ j) :
    parkBit i j d % 2 ^ n = d % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hk : k < n
  · rw [testBit_parkBit_off (by omega) (by omega)]
  · rw [decide_eq_false hk, Bool.false_and, Bool.false_and]

/-! ### The top position of the register -/

section top
variable {cl D d : Nat}

/-- bit `k` of the word with bit `cl` exchanged with the top bit, in its three cases -/
theorem testBit_parkBit_top (cl D d k : Nat) :
    (parkBit cl (D + 1) d).testBit k =
      if k = cl then d.testBit (D + 1) else if k = D + 1 then d.testBit cl else d.testBit k :=
  testBit_parkBit cl (D + 1) d k

/-- the exchanged word of a word below `2 ^ (D + 1)` is below `2 ^ (D + 2)` -/
theorem parkBit_top_lt (hcl : cl ≤ D) (hd : d < 2 ^ (D + 1)) :
    parkBit cl (D + 1) d < 2 ^ (D + 2) :=
  parkBit_lt (by omega) (by omega)
    (hd.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

/-- bit `cl` of the exchanged word of a word below `2 ^ (D + 1)` is `0` -/
theorem parkBit_top_bit (hd : d < 2 ^ (D + 1)) : (parkBit cl (D + 1) d).testBit cl = false := by
  rw [testBit_parkBit_left]
  exact Nat.testBit_lt_two_pow hd

/-- the top bit of the exchanged word is bit `cl` of the word -/
theorem parkBit_top_parked (cl D d : Nat) :
    (parkBit cl (D + 1) d).testBit (D + 1) = d.testBit cl :=
  testBit_parkBit_right cl (D + 1) d

/-- The low `cl + 1` bits of the exchanged word of a word below `2 ^ (D + 1)` are the low `cl`
bits of the word: bit `cl` is `0` and the bits below it are unchanged. -/
theorem parkBit_top_mod_succ (hcl : cl ≤ D) (hd : d < 2 ^ (D + 1)) :
    parkBit cl (D + 1) d % 2 ^ (cl + 1) = d % 2 ^ cl := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  rcases Nat.lt_trichotomy k cl with hk | hk | hk
  · rw [testBit_parkBit_off (by omega) (by omega), decide_eq_true hk,
      decide_eq_true (show k < cl + 1 by omega)]
  · rw [hk, parkBit_top_bit hd, decide_eq_false (Nat.lt_irrefl cl), Bool.and_false,
      Bool.false_and]
  · rw [decide_eq_false (show ¬ k < cl + 1 by omega), decide_eq_false (show ¬ k < cl by omega),
      Bool.false_and, Bool.false_and]

/-- the low `n ≤ cl` bits of the exchanged word are the low `n` bits of the word -/
theorem parkBit_top_mod {n : Nat} (d : Nat) (hcl : cl ≤ D) (hn : n ≤ cl) :
    parkBit cl (D + 1) d % 2 ^ n = d % 2 ^ n :=
  parkBit_mod d hn (by omega)

/-- a word below `2 ^ (D + 1)` whose bit `cl` is `0` is unchanged -/
theorem parkBit_top_of_bit (hd : d < 2 ^ (D + 1)) (hb : d.testBit cl = false) :
    parkBit cl (D + 1) d = d :=
  parkBit_of_eq (by rw [hb, Nat.testBit_lt_two_pow hd])

/-- a word below `2 ^ cl` is unchanged -/
theorem parkBit_top_of_lt (hcl : cl ≤ D) (hd : d < 2 ^ cl) : parkBit cl (D + 1) d = d :=
  parkBit_top_of_bit (hd.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    (Nat.testBit_lt_two_pow hd)

end top

#verify_clean testBit_parkBit
#verify_clean parkBit_parkBit
#verify_clean parkBit_comm
#verify_clean parkBit_lt
#verify_clean parkBit_mod
#verify_clean parkBit_top_lt
#verify_clean parkBit_top_bit
#verify_clean parkBit_top_mod_succ
#verify_clean parkBit_top_mod
#verify_clean parkBit_top_of_bit
#verify_clean parkBit_top_of_lt

end FormalRV.Audit.AliceBob.Semantic.OnePrime
