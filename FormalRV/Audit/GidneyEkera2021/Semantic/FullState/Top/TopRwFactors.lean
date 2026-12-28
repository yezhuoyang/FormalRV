import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwTable
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareSuccessRequires
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.TopRwFactors

/-!
# The factor clauses of Ekerå's offset reduction, decoded

The top `requires` states the factorization through the factor sum
`ehSum(ehD, ehM) = 2*(ehD + 2^ehM + 1)` (ePrint 2017/1122, App. A.2): `4*N ≤ ehSum²`, the roots
`ehFactorHigh/Low(ehSum, N)` of `x² − ehSum·x + N`, their order, and their primality by trial
division. Decoded (`factorization_of_fieldsO`), they give distinct primes `p, q` with `N = pq` and
`p + q = 2(ehD + 2^ehM + 1)`.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.TopRwFactors`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.GidneyEkera2021 FormalRV.Audit.SharedGadgets.Runway
open FormalRV.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.SharedGadgets.HoareSuccessRequires (factorName factorN primeClause)
open FormalRV.Audit.GidneyEkera2021.FullState (newDefs)

/-! ### GE2021's table -/

theorem new_offset_defs : OffsetFactorDefs newDefs "N" := ⟨by decide, rfl, rfl, rfl⟩

theorem sum_value (F : Nat) (c : Ctx) (d m : Nat) (hD : c.lookupVar "ehD" = (d : ℂ))
    (hM : c.lookupVar "ehM" = (m : ℂ)) :
    SExpr.evalF newDefs (F + 1) c sumExpr = ((2 * (d + 2 ^ m + 1) : Nat) : ℂ) :=
  sum_valueD newDefs new_offset_defs F c d m hD hM

theorem factor_valueO (F : Nat) (high : Bool) (d m N : Nat) (c : Ctx)
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hM : c.lookupVar "ehM" = (m : ℂ))
    (hN : c.lookupVar "N" = (N : ℂ))
    (hdisc : 4 * N ≤ (2 * (d + 2 ^ m + 1)) * (2 * (d + 2 ^ m + 1))) :
    SExpr.evalF newDefs (F + 2) c (factorExprO high) =
      (factorN high (2 * (d + 2 ^ m + 1)) N : ℂ) :=
  factor_valueD newDefs new_offset_defs F high d m N c hD hM hN hdisc

theorem factorization_of_fieldsO (F : Nat) (d m N : Nat) (c : Ctx)
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hM : c.lookupVar "ehM" = (m : ℂ))
    (hN : c.lookupVar "N" = (N : ℂ))
    (h : SProp'.holds newDefs (F + 2) c factorFieldsO) :
    let p := factorN false (2 * (d + 2 ^ m + 1)) N
    let q := factorN true (2 * (d + 2 ^ m + 1)) N
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ N = p * q ∧ 2 * (d + 2 ^ m + 1) = p + q :=
  factorization_of_fieldsD newDefs new_offset_defs F d m N c hD hM hN h

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.sum_value
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.factor_valueO
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.factorization_of_fieldsO
#verify_clean FormalRV.Audit.SharedGadgets.Runway.factorization_of_fieldsD

end FormalRV.Audit.GidneyEkera2021.Runway
