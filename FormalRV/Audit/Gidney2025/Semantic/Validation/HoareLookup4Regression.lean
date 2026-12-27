import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareContributionValues
import Mathlib.Tactic.NormNum.PowMod

/-!
# Whole-window CRT truncation regression for `lookup4Val`

This module is a checked regression for whole-window CRT truncation: on this window a bitwise transcription
returns 326302 (`bitwise_value_differs`), while the author's whole-window rule returns 326301
(`whole_window_value`), and `parsed_value` pins that value to the parsed source at every sufficient fuel.
`negative_table_value` shows that the stored table is the modular negative of the positive contribution.
`lookup4Val` reads the instance from the context (`resProd(P)`, `modN`, `shT`); the regression is pinned at
a 40-bit instance as data (`fixtureTables`): the six-prime table `pAtN` (`P = 6`), `modN = 765770679491`,
`shT = 20`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.Gidney2025.HoareLookup4Regression

open Lean Elab Tactic Qq
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open HoareContributionValues
open ResourceProof (gDefs pAtN)
open HoareDlogTables (Tables)

/-- the old fixture's prime table as instance data (only `pr` is read by `lookup4Val`) -/
def fixtureTables : Tables := ⟨pAtN, HoarePrimeArithmetic.gpAtN, fun _ => 0⟩

private theorem inverse0 : (397051140584979926503303 : Nat) ^ 35595 % 35597 = 35464 := by
  run_tac
    let ⟨_, p⟩ := Mathlib.Meta.NormNum.evalNatPowMod q(nat_lit 397051140584979926503303)
      q(nat_lit 35595) q(nat_lit 35597)
    closeMainGoal `modularInverse p

private theorem coefficient0 : crtCoefficient 14133829451403530443738076891 35597 =
    14081021649705728113513137592 := by
  unfold crtCoefficient
  rw [show 14133829451403530443738076891 / 35597 = (397051140584979926503303 : Nat) by decide,
    show 35597 - 2 = (35595 : Nat) by decide, inverse0]

theorem whole_window_value :
    windowContribution fixtureTables 6 765770679491 20 2 0 1 3 = 326301 := by
  unfold windowContribution
  rw [resProdN_fixture fixtureTables rfl]
  norm_num [contribN, srcMod, fixtureTables, pAtN, coefficient0]

/-- Pin the corrected value to the actual parsed source at every sufficient fuel. -/
theorem parsed_value (F : Nat) (c : Ctx) (hT : fixtureTables.At c)
    (hP : c.lookupVar "P" = ((6 : Nat) : ℂ))
    (hN : c.lookupVar "modN" = ((765770679491 : Nat) : ℂ))
    (ht : c.lookupVar "shT" = ((20 : Nat) : ℂ)) : SExpr.evalF gDefs (F + 7) c
    (.app "lookup4Val" [.lit 2, .lit 0, .lit 1, .lit 3]) = ((326301 : Nat) : ℂ) := by
  have h := lookup4_app_value F c (.lit 2) (.lit 0) (.lit 1) (.lit 3) 2 0 1 3
    fixtureTables hT 6 765770679491 20 hP hN ht
    (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)
  simpa only [whole_window_value] using! h

/-- The two separately truncated set bits give a different answer. -/
theorem bitwise_value_differs :
    ((14081021649705728113513137592 * 4 % 14133829451403530443738076891 % 765770679491 /
      2 ^ 20 + 14081021649705728113513137592 * 8 % 14133829451403530443738076891 %
      765770679491 / 2 ^ 20) % 730295 : Nat) ≠
      windowContribution fixtureTables 6 765770679491 20 2 0 1 3 := by
  rw [whole_window_value]
  norm_num

/-- The author's stored table is the modular negative of the positive contribution. -/
theorem negative_table_value :
    (-(windowContribution fixtureTables 6 765770679491 20 2 0 1 3 : Int)) % 730295 = 403994 := by
  rw [whole_window_value]
  norm_num

#verify_clean coefficient0
#verify_clean whole_window_value
#verify_clean parsed_value
#verify_clean bitwise_value_differs
#verify_clean negative_table_value

end FormalRV.Audit.Gidney2025.HoareLookup4Regression
