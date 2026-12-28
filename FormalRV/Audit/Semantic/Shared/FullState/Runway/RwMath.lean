import FormalRV.Verifier.ProofGate
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Arithmetic of the oblivious-runway encoding

This module holds the pure natural-number arithmetic the runway encoding uses: `mod_split` (a low
part below `2^a` survives reduction modulo `2^(a+W)`), `sub_shift` and `testBit_lo_hi`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Runway

/-- a low part below `2^a` survives reduction modulo `2^(a+W)` -/
theorem mod_split {a W lo y : Nat} (hlo : lo < 2 ^ a) :
    (lo + 2 ^ a * y) % 2 ^ (a + W) = lo + 2 ^ a * (y % 2 ^ W) := by
  have hpow : 2 ^ (a + W) = 2 ^ a * 2 ^ W := by rw [pow_add]
  conv_lhs => rw [← Nat.div_add_mod y (2 ^ W)]
  rw [hpow, show lo + 2 ^ a * (2 ^ W * (y / 2 ^ W) + y % 2 ^ W) =
      (lo + 2 ^ a * (y % 2 ^ W)) + 2 ^ a * 2 ^ W * (y / 2 ^ W) by ring,
    Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have h1 : y % 2 ^ W < 2 ^ W := Nat.mod_lt _ (Nat.two_pow_pos W)
  have h2 : 2 ^ a * (y % 2 ^ W) ≤ 2 ^ a * (2 ^ W - 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : 2 ^ a * (2 ^ W - 1) = 2 ^ a * 2 ^ W - 2 ^ a := by
    rw [Nat.mul_sub, Nat.mul_one]
  have h4 : 2 ^ a ≤ 2 ^ a * 2 ^ W := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos W)
  omega

/-- subtracting `d·2^a` modulo `2^(a+W)`, read above bit `a`, subtracts `d` from the high part
modulo `2^W` -/
theorem sub_shift {a W X d : Nat} (hX : X < 2 ^ (a + W)) :
    ((X + 2 ^ (a + W) * d - d * 2 ^ a) % 2 ^ (a + W)) / 2 ^ a =
      (X / 2 ^ a + 2 ^ W * d - d) % 2 ^ W := by
  have hpow : 2 ^ (a + W) = 2 ^ a * 2 ^ W := by rw [pow_add]
  have hlo : X % 2 ^ a < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
  have hd : d ≤ 2 ^ W * d := Nat.le_mul_of_pos_left d (Nat.two_pow_pos W)
  have hsplit : X + 2 ^ (a + W) * d - d * 2 ^ a =
      X % 2 ^ a + 2 ^ a * (X / 2 ^ a + 2 ^ W * d - d) := by
    have hX' := Nat.mod_add_div X (2 ^ a)
    rw [hpow, Nat.mul_sub, show 2 ^ a * (X / 2 ^ a + 2 ^ W * d) =
      2 ^ a * (X / 2 ^ a) + 2 ^ a * 2 ^ W * d by ring]
    have : d * 2 ^ a ≤ 2 ^ a * 2 ^ W * d := by
      rw [Nat.mul_comm d, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hd
    have e : 2 ^ a * d = d * 2 ^ a := Nat.mul_comm _ _
    have : 2 ^ a * d ≤ 2 ^ a * (X / 2 ^ a) + 2 ^ a * 2 ^ W * d := by
      rw [e]; omega
    omega
  rw [hsplit, mod_split hlo]
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos a), Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- bits of `lo + 2^o·hi` for `lo < 2^o` -/
theorem testBit_lo_hi {o x y : Nat} (hx : x < 2 ^ o) (i : Nat) :
    (x + 2 ^ o * y).testBit i = if i < o then x.testBit i else y.testBit (i - o) := by
  rw [Nat.add_comm]; exact Nat.testBit_two_pow_mul_add y hx i

end FormalRV.Audit.Shared.Runway

#verify_clean FormalRV.Audit.Shared.Runway.sub_shift
