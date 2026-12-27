import FormalRV.QParam.Ex1_HBandWires

/-!
# The `mxPut` insertion agrees with the band writer

This module shows that the numeric insertion authored by `mxPut` agrees with the maintained band writer:
`packed` places the bits of a word on distinct wires, and `packed_bits` shows that adding it to a word clean
on those wires is `bandOverW`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphInsertion

open scoped BigOperators
open FormalRV.Framework FormalRV.QParam.Ex1W

theorem testBit_add_pow (a k : Nat) (h : a.testBit k = false) (j : Nat) :
    (a + 2 ^ k).testBit j = if j = k then true else a.testBit j := by
  induction k generalizing a j with
  | zero =>
    have ha : a % 2 = 0 := by
      simp only [Nat.testBit_zero, decide_eq_false_iff_not] at h
      omega
    cases j with
    | zero => simp [Nat.testBit_zero, Nat.add_mod, ha]
    | succ j =>
      have hd : (a + 1) / 2 = a / 2 := by omega
      simpa only [Nat.pow_zero, Nat.testBit_add_one, Nat.add_one_ne_zero, ↓reduceIte, hd]
  | succ k ih =>
    have hk : (a / 2).testBit k = false := by
      simpa only [Nat.testBit_add_one] using! h
    cases j with
    | zero => simp [Nat.testBit_zero, Nat.pow_succ, Nat.add_mod]
    | succ j =>
      simpa only [Nat.testBit_add_one, Nat.pow_succ,
        Nat.add_mul_div_right _ _ (by decide : 0 < 2), Nat.add_left_inj]
        using! ih (a / 2) hk j

def packed (wire : Nat → Nat) (n y : Nat) : Nat :=
  ∑ k ∈ Finset.range n, (if y.testBit k then 1 else 0 : Nat) * 2 ^ wire k

theorem packed_bits (wire : Nat → Nat) (n y z : Nat)
    (hi : ∀ i j, i < n → j < n → wire i = wire j → i = j)
    (hz : ∀ k < n, z.testBit (wire k) = false) :
    Nat.testBit (z + packed wire n y) = bandOverW (Nat.testBit z) wire n y := by
  induction n with
  | zero => simp [packed, bandOverW]
  | succ n ih =>
    have prev := ih (fun i j hi' hj' he ↦ hi i j (by omega) (by omega) he)
      (fun k hk ↦ hz k (by omega))
    have fresh : (z + packed wire n y).testBit (wire n) = false := by
      rw [prev, bandOverW_off _ _ _ _ _ (by
        intro k hk he
        have := hi n k (by omega) (by omega) he
        omega)]
      exact hz n (by omega)
    have hs : packed wire (n + 1) y = packed wire n y +
        (if y.testBit n then 1 else 0 : Nat) * 2 ^ wire n := by
      simp only [packed, Finset.sum_range_succ]
    rw [hs, ← Nat.add_assoc, bandOverW_succ, ← prev]
    cases hy : y.testBit n with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, Nat.add_zero]
      funext q
      by_cases hq : q = wire n
      · subst q
        simpa only [update, ↓reduceIte] using! fresh
      · simp [update, hq]
    | true =>
      simp only [↓reduceIte, one_mul]
      funext q
      simpa only [update] using! testBit_add_pow (z + packed wire n y) (wire n) fresh q

#print axioms testBit_add_pow
#print axioms packed_bits

end ReadoutGraphInsertion

end FormalRV.Audit.Gidney2025
