import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings

/-!
# Finite-register arithmetic of the loaded source contracts

This module states the exact finite-register arithmetic of the loaded source contracts, using the
QParamSpec meaning rather than another circuit semantics: the pass sum and update (`passSumN`,
`updateN`), the two multiplication results (`mulPN`, `mulWN`), and the step and state recurrence
(`stepN`, `stateN`). It proves their bounds (`multiplication_bounds`, `state_bound`) and their word
forms (`step_words`, `state_zero_words`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedStateValue

open scoped BigOperators
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open ResourceProof (geDefs)

def passSumN (we wm y e m pass count ts : Nat) (T : Nat → Nat) : Nat :=
  ∑ k ∈ Finset.range count,
    T (((2 * m + pass) * count + k) * ts + e + 2 ^ we * ((y >>> (k * wm)) % 2 ^ wm))

def updateN (n we wm x y e m pass count ts : Nat) (T : Nat → Nat) : Nat :=
  (x + passSumN we wm y e m pass count ts T) % 2 ^ n

def mulPN (n we wm x y e m count ts : Nat) (T : Nat → Nat) : Nat :=
  if m % 2 = 0 then
    updateN n we wm x (updateN n we wm y x e m 0 count ts T) e m 1 count ts T
  else updateN n we wm x y e m 0 count ts T

def mulWN (n we wm x y e m count ts : Nat) (T : Nat → Nat) : Nat :=
  if m % 2 = 0 then updateN n we wm y x e m 0 count ts T
  else updateN n we wm y (updateN n we wm x y e m 0 count ts T) e m 1 count ts T

def stepN (n we wm state e m count ts : Nat) (T : Nat → Nat) : Nat :=
  mulPN n we wm (state % 2 ^ n) (state / 2 ^ n)
      ((e >>> (m * we)) % 2 ^ we) m count ts T +
    2 ^ n * mulWN n we wm (state % 2 ^ n) (state / 2 ^ n)
      ((e >>> (m * we)) % 2 ^ we) m count ts T

/-- The recurrence has one scalar accumulator, exactly two finite-register words. -/
def stateN (n we wm x y e count ts : Nat) (T : Nat → Nat) : Nat → Nat
  | 0 => x + 2 ^ n * y
  | r + 1 => stepN n we wm (stateN n we wm x y e count ts T r) e r count ts T

theorem multiplication_bounds (n we wm x y e m count ts : Nat) (T : Nat → Nat) :
    mulPN n we wm x y e m count ts T < 2 ^ n ∧
    mulWN n we wm x y e m count ts T < 2 ^ n := by
  unfold mulPN mulWN
  split_ifs <;> exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem state_bound (n we wm x y e count ts r : Nat) (T : Nat → Nat)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    stateN n we wm x y e count ts T r < 2 ^ n * 2 ^ n := by
  cases r with
  | zero => simp only [stateN]; nlinarith [Nat.two_pow_pos n]
  | succ r =>
      simp only [stateN, stepN]
      obtain ⟨hp, hw⟩ := multiplication_bounds n we wm
        (stateN n we wm x y e count ts T r % 2 ^ n)
        (stateN n we wm x y e count ts T r / 2 ^ n)
        ((e >>> (r * we)) % 2 ^ we) r count ts T
      nlinarith [Nat.two_pow_pos n]

#verify_clean state_bound

/-- Packed-state projections recover exactly the two bounded output words. -/
theorem step_words (n we wm state e m count ts : Nat) (T : Nat → Nat) :
    stepN n we wm state e m count ts T % 2 ^ n =
      mulPN n we wm (state % 2 ^ n) (state / 2 ^ n)
        ((e >>> (m * we)) % 2 ^ we) m count ts T ∧
    stepN n we wm state e m count ts T / 2 ^ n =
      mulWN n we wm (state % 2 ^ n) (state / 2 ^ n)
        ((e >>> (m * we)) % 2 ^ we) m count ts T := by
  obtain ⟨hp, _⟩ := multiplication_bounds n we wm (state % 2 ^ n) (state / 2 ^ n)
    ((e >>> (m * we)) % 2 ^ we) m count ts T
  constructor
  · simp only [stepN, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul,
      Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt hp]
  · rw [stepN, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hp,
      Nat.zero_add]

theorem state_zero_words (n we wm x y e count ts : Nat) (T : Nat → Nat)
    (hx : x < 2 ^ n) :
    stateN n we wm x y e count ts T 0 % 2 ^ n = x ∧
    stateN n we wm x y e count ts T 0 / 2 ^ n = y := by
  constructor
  · simp only [stateN, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul,
      Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt hx]
  · rw [stateN, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hx,
      Nat.zero_add]

#verify_clean step_words
#verify_clean state_zero_words

end FormalRV.Audit.GidneyEkera2021.HoareLoadedStateValue
