import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopReq
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesReq

/-!
# The row of the program `alicebob` as parsed

This module parses the top row of `AliceBob.prog` as `abtrow` and compares it with Gidney2025's
parsed top row `trow` (`Composition/Top/TopReq`). The binders, the `given`, `assumes` and `ensures`
columns and the `outcomes` of the two rows are the same (`abtrow_binders`, `abtrow_given`,
`abtrow_assumes`, `abtrow_ensures`, `abtrow_outcomes`).

The `requires` has 65 clauses, as Gidney2025's has (`abtrow_nconj`, `nconj_t`), and 63 of them are
that row's clauses at the same positions (`abtrow_conj`). Clause 6 is `W3a*w3 ≤ cl + 1` where
Gidney2025's is `W3a*w3 ≤ cl` (`abtrow_conj6`, `trow_conj6`), and clause 9 is `ell ≤ W4*w4` where
Gidney2025's is `ell + 1 ≤ W4*w4` (`abtrow_conj9`, `trow_conj9`). `abtrow_clause` reads any other
clause of Gidney2025's row off this row's `requires`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Top

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.TopFramed
open ResourceProof (gDefs)
open OnePrimeFramed (conj holds_conj)
open PrimesFramed (nconj)

qparmspec_def abtrow from
  "FormalRV/Audit/AliceBob/AliceBob.prog" for "alicebob"

theorem abtrow_names_its_unit : abtrow.unit = "alicebob" := rfl

/-! ### The columns are Gidney2025's -/

theorem abtrow_binders : abtrow.binders = trow.binders := rfl
theorem abtrow_given : abtrow.given = trow.given := rfl
theorem abtrow_assumes : abtrow.assumes = trow.assumes := rfl
theorem abtrow_ensures : abtrow.ensures = trow.ensures := rfl
theorem abtrow_outcomes : abtrow.outcomes = trow.outcomes := rfl

/-! ### The `requires` is Gidney2025's but for two clauses -/

/-- clause 6 of the row: `W3a*w3 ≤ cl + 1` -/
theorem abtrow_conj6 : conj 6 abtrow.requires =
    .cmp .le (.mul (.var "W3a") (.var "w3")) (.add (.var "cl") (.lit 1)) := rfl

/-- clause 6 of Gidney2025's row: `W3a*w3 ≤ cl` -/
theorem trow_conj6 : conj 6 trow.requires =
    .cmp .le (.mul (.var "W3a") (.var "w3")) (.var "cl") := rfl

/-- clause 9 of the row: `ell ≤ W4*w4` -/
theorem abtrow_conj9 : conj 9 abtrow.requires =
    .cmp .le (.var "ell") (.mul (.var "W4") (.var "w4")) := rfl

/-- clause 9 of Gidney2025's row: `ell + 1 ≤ W4*w4` -/
theorem trow_conj9 : conj 9 trow.requires =
    .cmp .le (.add (.var "ell") (.lit 1)) (.mul (.var "W4") (.var "w4")) := rfl

/-- every other clause of the row's `requires` is Gidney2025's clause at the same position -/
theorem abtrow_conj (n : Nat) (hn : n < 65) (h6 : n ≠ 6) (h9 : n ≠ 9) :
    conj n abtrow.requires = conj n trow.requires := by
  interval_cases n <;> first | rfl | exact absurd rfl h6 | exact absurd rfl h9

/-- the row's `requires` has 65 clauses -/
theorem abtrow_nconj : nconj abtrow.requires = 65 := rfl

/-- a clause of Gidney2025's top `requires` other than clauses 6 and 9 holds wherever this row's
`requires` holds -/
theorem abtrow_clause (F : Nat) (c : Ctx) (n : Nat) (hn : n < 65) (h6 : n ≠ 6) (h9 : n ≠ 9)
    (h : SProp'.holds gDefs F c abtrow.requires) :
    SProp'.holds gDefs F c (conj n trow.requires) := by
  rw [← abtrow_conj n hn h6 h9]
  exact holds_conj _ _ _ n _ h

#verify_clean abtrow_assumes
#verify_clean abtrow_ensures
#verify_clean abtrow_conj
#verify_clean abtrow_clause

end FormalRV.Audit.AliceBob.Semantic.Top
