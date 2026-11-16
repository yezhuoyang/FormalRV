import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesReq

/-!
# The `abPrimes` row as parsed

This module parses the row of `abPrimes` as `abprow` and compares it with Gidney2025's parsed `gPrimes`
row `prow` (`PrimesRow/PrimesReq`). The binders, the `given`, `assumes` and `ensures` columns and the
`outcomes` of the two rows are the same (`abprow_binders`, `abprow_given`, `abprow_assumes`,
`abprow_ensures`, `abprow_outcomes`), so the columns are Gidney2025's family `pfam` on its writers `pIn`
and `pOut` (`abprow_assumes_pfam`, `abprow_ensures_pfam`).

The `requires` has 48 clauses, as `gPrimes`'s has (`abprow_nconj`, Gidney2025's `nconj_p`), and 46 of them
are `gPrimes`'s clauses at the same positions (`abprow_conj`). Clause 13 is `W3a*w3 ≤ cl + 1` where
`gPrimes` has `W3a*w3 ≤ cl` (`abprow_conj13`, `prow_conj13`), and clause 18 is `ell ≤ W4*w4` where
`gPrimes` has `ell + 1 ≤ W4*w4` (`abprow_conj18`, `prow_conj18`). Both are weaker, so `gPrimes`'s
`requires` gives this row's at every context that binds the names to numbers (`abprow_of_prow`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Primes

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.PrimesFramed
open ResourceProof (gDefs)
open OnePrimeFramed (conj holds_conj)

qparmspec_def abprow from
  "FormalRV/Audit/AliceBob/AliceBob.prog" for "abPrimes"

theorem abprow_names_its_unit : abprow.unit = "abPrimes" := rfl

/-! ### The columns are `gPrimes`'s -/

theorem abprow_binders : abprow.binders = prow.binders := rfl
theorem abprow_given : abprow.given = prow.given := rfl
theorem abprow_assumes : abprow.assumes = prow.assumes := rfl
theorem abprow_ensures : abprow.ensures = prow.ensures := rfl
theorem abprow_outcomes : abprow.outcomes = prow.outcomes := rfl

/-- the row binds one amplitude table -/
theorem abprow_binders_amp : abprow.binders = [("α", none)] := rfl

/-- the row selects no record branch -/
theorem abprow_given_none : abprow.given = none := rfl

/-- the row's `assumes` is Gidney2025's family on its `assumes` writer -/
theorem abprow_assumes_pfam : abprow.assumes = some { ket := pfam pIn } := rfl

/-- the row's `ensures` is Gidney2025's family on its `ensures` writer -/
theorem abprow_ensures_pfam : abprow.ensures = some { ket := pfam pOut } := rfl

/-! ### The `requires` is `gPrimes`'s but for two clauses -/

/-- clause 13 of the row: `W3a*w3 ≤ cl + 1` -/
theorem abprow_conj13 : conj 13 abprow.requires =
    .cmp .le (.mul (.var "W3a") (.var "w3")) (.add (.var "cl") (.lit 1)) := rfl

/-- clause 13 of `gPrimes`'s row: `W3a*w3 ≤ cl` -/
theorem prow_conj13 : conj 13 prow.requires =
    .cmp .le (.mul (.var "W3a") (.var "w3")) (.var "cl") := rfl

/-- clause 18 of the row: `ell ≤ W4*w4` -/
theorem abprow_conj18 : conj 18 abprow.requires =
    .cmp .le (.var "ell") (.mul (.var "W4") (.var "w4")) := rfl

/-- clause 18 of `gPrimes`'s row: `ell + 1 ≤ W4*w4` -/
theorem prow_conj18 : conj 18 prow.requires =
    .cmp .le (.add (.var "ell") (.lit 1)) (.mul (.var "W4") (.var "w4")) := rfl

/-- every other clause of the row's `requires` is `gPrimes`'s clause at the same position -/
theorem abprow_conj (n : Nat) (hn : n < 48) (h13 : n ≠ 13) (h18 : n ≠ 18) :
    conj n abprow.requires = conj n prow.requires := by
  interval_cases n <;> first | rfl | exact absurd rfl h13 | exact absurd rfl h18

/-- the row's `requires` has 48 clauses -/
theorem abprow_nconj : nconj abprow.requires = 48 := rfl

/-- a clause of `gPrimes`'s `requires` other than the two holds under this row's `requires` -/
theorem prow_clause (F : Nat) (c : Ctx) (h : SProp'.holds gDefs F c abprow.requires) (n : Nat)
    (hn : n < 48) (h13 : n ≠ 13) (h18 : n ≠ 18) : SProp'.holds gDefs F c (conj n prow.requires) := by
  rw [← abprow_conj n hn h13 h18]
  exact holds_conj _ _ _ n _ h

/-- `gPrimes`'s `requires` gives the row's: the two clauses that differ are weaker -/
theorem abprow_of_prow (F : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (h : SProp'.holds gDefs F c prow.requires) : SProp'.holds gDefs F c abprow.requires := by
  refine holds_of_conjs gDefs F c _ (fun j hj ↦ ?_)
  rw [abprow_nconj] at hj
  by_cases h13 : j = 13
  · subst h13
    have h' := holds_conj _ _ _ 13 _ h
    rw [prow_conj13] at h'
    rw [abprow_conj13]
    have hl : SExpr.evalF gDefs F c (.mul (.var "W3a") (.var "w3")) =
        ((u "W3a" * u "w3" : Nat) : ℂ) :=
      evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "W3a")) (valN_var _ _ _ _ _ (hu "w3"))
    exact holds_le _ _ _ _ _ _ _ hl
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "cl")) (evalF_lit_any _ _ _ 1))
      (Nat.le_succ_of_le (le_of_holds _ _ _ _ _ _ _ hl (valN_var _ _ _ _ _ (hu "cl")) h'))
  · by_cases h18 : j = 18
    · subst h18
      have h' := holds_conj _ _ _ 18 _ h
      rw [prow_conj18] at h'
      rw [abprow_conj18]
      have hr : SExpr.evalF gDefs F c (.mul (.var "W4") (.var "w4")) =
          ((u "W4" * u "w4" : Nat) : ℂ) :=
        evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "W4")) (valN_var _ _ _ _ _ (hu "w4"))
      exact holds_le _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "ell")) hr
        (Nat.le_of_succ_le (le_of_holds _ _ _ _ _ _ _
          (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hu "ell")) (evalF_lit_any _ _ _ 1))
          hr h'))
    · rw [abprow_conj j hj h13 h18]
      exact holds_conj _ _ _ j _ h

#verify_clean abprow_assumes
#verify_clean abprow_ensures
#verify_clean abprow_conj
#verify_clean prow_clause
#verify_clean abprow_of_prow

end FormalRV.Audit.AliceBob.Semantic.Primes
