import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import FormalRV.Verifier.ProofGate

/-!
# Spending a finite-arithmetic probability budget

These are numeric inequalities only. A circuit proof must separately establish
the ideal success probability and the comparison between ideal and actual events.
In particular, this file does not assert that a parsed circuit has trace distance
bounded by the expression below.
-/

set_option autoImplicit false

namespace FormalRV.Shor.EkeraHastad.ArithmeticBudget

/-- The natural-number padding guard leaves at most `1/16` for a `2 * sqrt` error. -/
theorem two_sqrt_error_le_sixteenth (K cm : ℕ) (hbudget : 1024 * K ≤ 2 ^ cm) :
    2 * Real.sqrt ((K : ℝ) / (2 : ℝ) ^ cm) ≤ 1 / 16 := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ cm := by positivity
  have hk : 1024 * (K : ℝ) ≤ (2 : ℝ) ^ cm := by exact_mod_cast hbudget
  have hratio : (K : ℝ) / (2 : ℝ) ^ cm ≤ (1 / 32 : ℝ) ^ 2 := by
    apply (div_le_iff₀ hp).2
    norm_num
    nlinarith
  have hsqrt := (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1 / 32)).2 hratio
  nlinarith

/-- Spending at most half of an ideal `1/8` lower bound leaves an actual `1/16`. -/
theorem probability_ge_sixteenth (ideal actual error : ℝ)
    (hideal : 1 / 8 ≤ ideal) (herror : error ≤ 1 / 16)
    (htransfer : ideal - error ≤ actual) : 1 / 16 ≤ actual := by
  linarith

/-- Numeric composition; the circuit-to-ideal comparison remains an explicit premise. -/
theorem probability_ge_sixteenth_of_budget (K cm : ℕ)
    (hbudget : 1024 * K ≤ 2 ^ cm) (ideal actual : ℝ)
    (hideal : 1 / 8 ≤ ideal)
    (htransfer : ideal - 2 * Real.sqrt ((K : ℝ) / (2 : ℝ) ^ cm) ≤ actual) :
    1 / 16 ≤ actual :=
  probability_ge_sixteenth ideal actual _ hideal
    (two_sqrt_error_le_sixteenth K cm hbudget) htransfer

#verify_clean two_sqrt_error_le_sixteenth
#verify_clean probability_ge_sixteenth
#verify_clean probability_ge_sixteenth_of_budget

end FormalRV.Shor.EkeraHastad.ArithmeticBudget
