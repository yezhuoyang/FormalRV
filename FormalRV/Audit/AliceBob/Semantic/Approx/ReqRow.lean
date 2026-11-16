import FormalRV.Audit.AliceBob.Semantic.Primes.Row
import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ApproxReq2
import FormalRV.Verifier.ProofGate

/-!
# The `abApproxModexp` row as parsed

This module parses the row of `abApproxModexp` as `abarow` and compares it with Gidney2025's parsed
`gApproxModexp` row `arow` (`Composition/ApproxModexp/ApproxReq`). The binders, the `given`, `assumes`
and `ensures` columns and the `outcomes` of the two rows are the same (`abarow_binders`, `abarow_given`,
`abarow_assumes`, `abarow_ensures`, `abarow_outcomes`), so the columns are Gidney2025's families `famIn`
and `famOut` (`abarow_assumes_fam`, `abarow_ensures_fam`).

The `requires` has 49 clauses, as `gApproxModexp`'s has (`abarow_nconj`, Gidney2025's `nconj_a`), and 47
of them are `gApproxModexp`'s clauses at the same positions (`abarow_conj`). Clause 15 is
`W3a*w3 ≤ cl + 1` where `gApproxModexp` has `W3a*w3 ≤ cl` (`abarow_conj15`, `arow_conj15`), and clause 20
is `ell ≤ W4*w4` where `gApproxModexp` has `ell + 1 ≤ W4*w4` (`abarow_conj20`, `arow_conj20`). Both are
weaker, so `gApproxModexp`'s `requires` gives this row's at every context that binds the names to numbers
(`abarow_of_arow`).

The module also reads each clause of the callee `abPrimes` off this row's `requires`: clause `j` of the
`abPrimes` row's `requires` (`Primes.abprow`, parsed in `Primes/Row`), other than the record-width
clause 38, is clause `primesSrc j` of `abarow.requires` (`abprow_conj_abarow`), and clause 38 bounds the
loop's records by `recBase` (`abprow_conj38`). `ReqNum` reads the row's `requires` as numbers and
`ReqCall` derives the callees' `requires` from it.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Approx

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open ApproxFramed (arow famIn famOut)
open PrimesFramed (nconj holds_of_conjs)
open ResourceProof (gDefs)
open OnePrimeFramed (conj holds_conj)
open FormalRV.Audit.AliceBob.Semantic.Primes (abprow)

qparmspec_def abarow from
  "FormalRV/Audit/AliceBob/AliceBob.prog" for "abApproxModexp"

/-- the parsed row is the row of `abApproxModexp` -/
theorem abarow_names_its_unit : abarow.unit = "abApproxModexp" := rfl

/-! ### The columns are `gApproxModexp`'s -/

/-- the row binds what `gApproxModexp`'s row binds -/
theorem abarow_binders : abarow.binders = arow.binders := rfl

/-- the row's `given` is `gApproxModexp`'s -/
theorem abarow_given : abarow.given = arow.given := rfl

/-- the row's `assumes` is `gApproxModexp`'s -/
theorem abarow_assumes : abarow.assumes = arow.assumes := rfl

/-- the row's `ensures` is `gApproxModexp`'s -/
theorem abarow_ensures : abarow.ensures = arow.ensures := rfl

/-- the row's `outcomes` is `gApproxModexp`'s -/
theorem abarow_outcomes : abarow.outcomes = arow.outcomes := rfl

/-- the row binds one amplitude table -/
theorem abarow_binders_amp : abarow.binders = [("α", none)] := rfl

/-- the row selects no record branch -/
theorem abarow_given_none : abarow.given = none := rfl

/-- the row's `assumes` is Gidney2025's input family -/
theorem abarow_assumes_fam : abarow.assumes = some { ket := famIn } := rfl

/-- the row's `ensures` is Gidney2025's output family -/
theorem abarow_ensures_fam : abarow.ensures = some { ket := famOut } := rfl

/-! ### The `requires` is `gApproxModexp`'s but for two clauses -/

/-- clause 15 of the row: `W3a*w3 ≤ cl + 1` -/
theorem abarow_conj15 : conj 15 abarow.requires =
    .cmp .le (.mul (.var "W3a") (.var "w3")) (.add (.var "cl") (.lit 1)) := rfl

/-- clause 15 of `gApproxModexp`'s row: `W3a*w3 ≤ cl` -/
theorem arow_conj15 : conj 15 arow.requires =
    .cmp .le (.mul (.var "W3a") (.var "w3")) (.var "cl") := rfl

/-- clause 20 of the row: `ell ≤ W4*w4` -/
theorem abarow_conj20 : conj 20 abarow.requires =
    .cmp .le (.var "ell") (.mul (.var "W4") (.var "w4")) := rfl

/-- clause 20 of `gApproxModexp`'s row: `ell + 1 ≤ W4*w4` -/
theorem arow_conj20 : conj 20 arow.requires =
    .cmp .le (.add (.var "ell") (.lit 1)) (.mul (.var "W4") (.var "w4")) := rfl

/-- every other clause of the row's `requires` is `gApproxModexp`'s clause at the same position -/
theorem abarow_conj (n : Nat) (hn : n < 49) (h15 : n ≠ 15) (h20 : n ≠ 20) :
    conj n abarow.requires = conj n arow.requires := by
  interval_cases n <;> first | rfl | exact absurd rfl h15 | exact absurd rfl h20

/-- the row's `requires` has 49 clauses -/
theorem abarow_nconj : nconj abarow.requires = 49 := rfl

/-- a clause of `gApproxModexp`'s `requires` other than the two holds under this row's `requires` -/
theorem arow_clause (F : Nat) (c : Ctx) (h : SProp'.holds gDefs F c abarow.requires) (n : Nat)
    (hn : n < 49) (h15 : n ≠ 15) (h20 : n ≠ 20) : SProp'.holds gDefs F c (conj n arow.requires) := by
  rw [← abarow_conj n hn h15 h20]
  exact holds_conj _ _ _ n _ h

/-- `gApproxModexp`'s `requires` gives the row's: the two clauses that differ are weaker -/
theorem abarow_of_arow (F : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (h : SProp'.holds gDefs F c arow.requires) : SProp'.holds gDefs F c abarow.requires := by
  refine holds_of_conjs gDefs F c _ (fun j hj ↦ ?_)
  rw [abarow_nconj] at hj
  by_cases h15 : j = 15
  · subst h15
    have h' := holds_conj _ _ _ 15 _ h
    rw [arow_conj15] at h'
    rw [abarow_conj15]
    have hl : SExpr.evalF gDefs F c (.mul (.var "W3a") (.var "w3")) =
        ((u "W3a" * u "w3" : Nat) : ℂ) :=
      evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "W3a")) (valN_var _ _ _ _ _ (hu "w3"))
    exact holds_le _ _ _ _ _ _ _ hl
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "cl")) (evalF_lit_any _ _ _ 1))
      (Nat.le_succ_of_le (le_of_holds _ _ _ _ _ _ _ hl (valN_var _ _ _ _ _ (hu "cl")) h'))
  · by_cases h20 : j = 20
    · subst h20
      have h' := holds_conj _ _ _ 20 _ h
      rw [arow_conj20] at h'
      rw [abarow_conj20]
      have hr : SExpr.evalF gDefs F c (.mul (.var "W4") (.var "w4")) =
          ((u "W4" * u "w4" : Nat) : ℂ) :=
        evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "W4")) (valN_var _ _ _ _ _ (hu "w4"))
      exact holds_le _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "ell")) hr
        (Nat.le_of_succ_le (le_of_holds _ _ _ _ _ _ _
          (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "ell")) (evalF_lit_any _ _ _ 1))
          hr h'))
    · rw [abarow_conj j hj h15 h20]
      exact holds_conj _ _ _ j _ h

/-! ### The prime loop's clauses are the row's -/

/-- the row's clause that clause `j` of the prime loop's `requires` is: the loop's first 21 clauses
are the row's clauses 2 to 22, its next two the row's first two, and the row's last three clauses
follow the loop's clause 45 -/
def primesSrc (j : Nat) : Nat :=
  if j < 21 then j + 2 else if j < 23 then j - 21 else if j < 46 then j else j + 1

/-- every clause of the prime loop's `requires` but the record-width clause 38 is a clause of the
row's -/
theorem abprow_conj_abarow (j : Nat) (hj : j < 48) (h38 : j ≠ 38) :
    conj j abprow.requires = conj (primesSrc j) abarow.requires := by
  interval_cases j <;> first | rfl | exact absurd rfl h38

/-- clause 38 of the prime loop's `requires`: its records end below `recBase` -/
theorem abprow_conj38 : conj 38 abprow.requires =
    .cmp .le (.add (.var "cb") (OnePrimeFramed.cwE (.var "P"))) (.var "recBase") := rfl

#verify_clean abarow_assumes
#verify_clean abarow_ensures
#verify_clean abarow_conj
#verify_clean arow_clause
#verify_clean abarow_of_arow
#verify_clean abprow_conj_abarow

end FormalRV.Audit.AliceBob.Semantic.Approx
