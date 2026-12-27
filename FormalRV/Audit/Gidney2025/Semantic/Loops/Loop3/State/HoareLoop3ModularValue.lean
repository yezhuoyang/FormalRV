import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3StepValue

/-!
# Step arithmetic under the outer table law

This module interprets the existing step arithmetic under the outer table law. The author's table is
modular-negative; the actual adder receives its two's complement. In particular a zero contribution is
represented by zero. `subtract_addback` subtracts a bounded modular-negative table word and restores a
negative result, and `positive_contribution` shows that each step adds its positive logical contribution
modulo `p`, including the zero table entry.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3ModularValue

open HoareModAddBackChain (result wrap)

/-- Subtract a bounded modular-negative table word and restore a negative result.
This is the arithmetic function already proved for the actual measured circuit. -/
theorem subtract_addback (bits p t b : Nat) (hp : p ≤ 2 ^ bits)
    (ht : t < p) (hb : b < p) :
    result bits p (((2 ^ (bits + 1) - t) % 2 ^ (bits + 1) + b) % 2 ^ (bits + 1)) =
      if b < t then b + p - t else b - t := by
  have hpow : 2 ^ (bits + 1) = 2 * 2 ^ bits := by rw [pow_succ, Nat.mul_comm]
  have hpos := Nat.two_pow_pos bits
  have hbM : b < 2 ^ bits := by omega
  have htM : t < 2 ^ bits := by omega
  by_cases hz : t = 0
  · subst t
    simp [result, wrap, Nat.mod_eq_of_lt (by omega : b < 2 ^ (bits + 1)),
      Nat.testBit_eq_false_of_lt hbM]
  have htpos : 0 < t := by omega
  rw [Nat.mod_eq_of_lt (by omega : 2 ^ (bits + 1) - t < 2 ^ (bits + 1))]
  by_cases hsmall : b < t
  · rw [ite_eq_left hsmall, Nat.mod_eq_of_lt (by omega :
      2 ^ (bits + 1) - t + b < 2 ^ (bits + 1))]
    have hdiv : (2 ^ (bits + 1) - t + b) / 2 ^ bits = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hbit : (2 ^ (bits + 1) - t + b).testBit bits = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
    simp only [result, wrap, hbit, ↓reduceIte, Nat.one_mul]
    rw [show 2 ^ (bits + 1) - t + b + p = 2 ^ (bits + 1) + (b + p - t) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : b + p - t < 2 ^ (bits + 1))]
  · have hz' : (2 ^ (bits + 1) - t + b) % 2 ^ (bits + 1) = b - t := by
      rw [show 2 ^ (bits + 1) - t + b = 2 ^ (bits + 1) + (b - t) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : b - t < 2 ^ (bits + 1))]
    rw [ite_eq_right hsmall, hz']
    simp [result, wrap, Nat.testBit_eq_false_of_lt (by omega : b - t < 2 ^ bits),
      Nat.mod_eq_of_lt (by omega : b - t < 2 ^ (bits + 1))]

/-- The exact outer source encoding makes each step add its positive logical
contribution modulo p, including the zero table entry. -/
theorem positive_contribution (bits p q b : Nat) (hp : p ≤ 2 ^ bits)
    (hq : q < p) (hb : b < p) :
    result bits p
      (((2 ^ (bits + 1) - ((p - q) % p)) % 2 ^ (bits + 1) + b) % 2 ^ (bits + 1)) =
        (b + q) % p := by
  have hp0 : 0 < p := by omega
  rw [subtract_addback bits p ((p - q) % p) b hp (Nat.mod_lt _ hp0) hb]
  by_cases hz : q = 0
  · subst q; simp [Nat.mod_eq_of_lt hb]
  have ht : p - q < p := by omega
  rw [Nat.mod_eq_of_lt ht]
  by_cases hsmall : b < p - q
  · rw [ite_eq_left hsmall, Nat.mod_eq_of_lt (by omega : b + q < p)]
    omega
  · rw [ite_eq_right hsmall, Nat.mod_eq_sub_mod (by omega : p ≤ b + q),
      Nat.mod_eq_of_lt (by omega : b + q - p < p)]
    omega

#verify_clean subtract_addback
#verify_clean positive_contribution

end FormalRV.Audit.Gidney2025.HoareLoop3ModularValue
