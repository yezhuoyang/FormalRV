import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeRowShape
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Requires.OnePrimeCallReq
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesReq

/-!
# The `abOnePrime` row as parsed

This module parses the row of `abOnePrime` as `abrow` and compares it with Gidney2025's parsed
`gOnePrime` row `oprow` (`OnePrimeReq`, `OnePrimeRowShape`). The binders, the `given`, `assumes` and
`ensures` columns and the `outcomes` of the two rows are the same (`abrow_binders`, `abrow_given`,
`abrow_assumes`, `abrow_ensures`, `abrow_outcomes`), so the columns are Gidney2025's family `ofam` on
its writers `oIn` and `oOut` (`abrow_assumes_ofam`, `abrow_ensures_ofam`).

The `requires` has 57 clauses, as `gOnePrime`'s has (`abrow_nconj`, Gidney2025's `nconj_op`), and 55 of
them are `gOnePrime`'s clauses at the same positions (`abrow_conj`). Clause 9 is `W3a*w3 ≤ cl + 1` where
`gOnePrime` has `W3a*w3 ≤ cl` (`abrow_conj9`, `oprow_conj9`), and clause 21 is `ell ≤ W4*w4` where
`gOnePrime` has `ell + 1 ≤ W4*w4` (`abrow_conj21`, `oprow_conj21`). Both are weaker, so `gOnePrime`'s
`requires` gives this row's at every context that binds the names to numbers (`abrow_of_oprow`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open ResourceProof (gDefs)
open PrimesFramed (nconj holds_of_conjs)

qparmspec_def abrow from
  "FormalRV/Audit/AliceBob/AliceBob.prog" for "abOnePrime"

theorem abrow_names_its_unit : abrow.unit = "abOnePrime" := rfl

/-! ### The columns are `gOnePrime`'s -/

theorem abrow_binders : abrow.binders = oprow.binders := rfl
theorem abrow_given : abrow.given = oprow.given := rfl
theorem abrow_assumes : abrow.assumes = oprow.assumes := rfl
theorem abrow_ensures : abrow.ensures = oprow.ensures := rfl
theorem abrow_outcomes : abrow.outcomes = oprow.outcomes := rfl

/-- the row's `assumes` is Gidney2025's family on its `assumes` writer -/
theorem abrow_assumes_ofam : abrow.assumes = some { ket := ofam oIn } := rfl

/-- the row's `ensures` is Gidney2025's family on its `ensures` writer -/
theorem abrow_ensures_ofam : abrow.ensures = some { ket := ofam oOut } := rfl

/-! ### The `requires` is `gOnePrime`'s but for two clauses -/

/-- clause 9 of the row: `W3a*w3 ≤ cl + 1` -/
theorem abrow_conj9 : conj 9 abrow.requires =
    .cmp .le (.mul (.var "W3a") (.var "w3")) (.add (.var "cl") (.lit 1)) := rfl

/-- clause 9 of `gOnePrime`'s row: `W3a*w3 ≤ cl` -/
theorem oprow_conj9 : conj 9 oprow.requires =
    .cmp .le (.mul (.var "W3a") (.var "w3")) (.var "cl") := rfl

/-- clause 21 of the row: `ell ≤ W4*w4` -/
theorem abrow_conj21 : conj 21 abrow.requires =
    .cmp .le (.var "ell") (.mul (.var "W4") (.var "w4")) := rfl

/-- clause 21 of `gOnePrime`'s row: `ell + 1 ≤ W4*w4` -/
theorem oprow_conj21 : conj 21 oprow.requires =
    .cmp .le (.add (.var "ell") (.lit 1)) (.mul (.var "W4") (.var "w4")) := rfl

/-- every other clause of the row's `requires` is `gOnePrime`'s clause at the same position -/
theorem abrow_conj (n : Nat) (hn : n < 57) (h9 : n ≠ 9) (h21 : n ≠ 21) :
    conj n abrow.requires = conj n oprow.requires := by
  interval_cases n <;> first | rfl | exact absurd rfl h9 | exact absurd rfl h21

/-- the row's `requires` has 57 clauses -/
theorem abrow_nconj : nconj abrow.requires = 57 := rfl

/-- `gOnePrime`'s `requires` gives the row's: the two clauses that differ are weaker -/
theorem abrow_of_oprow (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (h : SProp'.holds gDefs F c oprow.requires) : SProp'.holds gDefs F c abrow.requires := by
  refine holds_of_conjs gDefs F c _ (fun j hj ↦ ?_)
  rw [abrow_nconj] at hj
  by_cases h9 : j = 9
  · subst h9
    have h' := holds_conj _ _ _ 9 _ h
    rw [oprow_conj9] at h'
    rw [abrow_conj9]
    have hl : SExpr.evalF gDefs F c (.mul (.var "W3a") (.var "w3")) =
        ((v "W3a" * v "w3" : Nat) : ℂ) :=
      evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "W3a")) (valN_var _ _ _ _ _ (hv "w3"))
    exact holds_le _ _ _ _ _ _ _ hl
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "cl")) (evalF_lit_any _ _ _ 1))
      (Nat.le_succ_of_le (le_of_holds _ _ _ _ _ _ _ hl (valN_var _ _ _ _ _ (hv "cl")) h'))
  · by_cases h21 : j = 21
    · subst h21
      have h' := holds_conj _ _ _ 21 _ h
      rw [oprow_conj21] at h'
      rw [abrow_conj21]
      have hr : SExpr.evalF gDefs F c (.mul (.var "W4") (.var "w4")) =
          ((v "W4" * v "w4" : Nat) : ℂ) :=
        evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "W4")) (valN_var _ _ _ _ _ (hv "w4"))
      exact holds_le _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "ell")) hr
        (Nat.le_of_succ_le (le_of_holds _ _ _ _ _ _ _
          (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "ell")) (evalF_lit_any _ _ _ 1))
          hr h'))
    · rw [abrow_conj j hj h9 h21]
      exact holds_conj _ _ _ j _ h

#verify_clean abrow_assumes
#verify_clean abrow_ensures
#verify_clean abrow_conj
#verify_clean abrow_of_oprow

end FormalRV.Audit.AliceBob.Semantic.OnePrime
