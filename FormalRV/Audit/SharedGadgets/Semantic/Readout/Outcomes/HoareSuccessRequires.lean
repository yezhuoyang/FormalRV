import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareModularTableValue
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareTableRequires
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Outcomes.HoareIdealOutcome
import FormalRV.QParamSpec.Basis.Probability.PermutationOverlap
import FormalRV.QParamSpec.Basis.Probability.PureEventDistance
import FormalRV.Shor.EkeraHastad.ArithmeticBudget

/-!
# GE2021 top requirement: decoding the factoring and period clauses: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareSuccessRequires` that read
no program: `factorName`, `factorN`, `primeClause`, `periodClause`, `period_guard_of_clause`. CainXu2026,
GidneyEkera2021, Jacinto2026 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareSuccessRequires` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoareSuccessRequires

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail

def factorName (high : Bool) : String := if high then "ehFactorHigh" else "ehFactorLow"

/-- These are abbreviations of the two existing authored integer expressions. -/
def factorN (high : Bool) (d N : Nat) : Nat :=
  if high then (d + Nat.sqrt (d * d - 4 * N)) / 2 else (d - Nat.sqrt (d * d - 4 * N)) / 2

def primeClause (a : SExpr) : SProp' :=
  .allLt "a" a (.or (.cmp .lt (.var "a") (.lit 2))
    (.cmp .ne (.mod a (.var "a")) (.lit 0)))

def periodClause : SProp' :=
  .allLt "t" (.add (.pow (.lit 2) (.var "nA"))
    (.mul (.var "ehD") (.sub (.pow (.lit 2) (.var "ehL")) (.lit 1))))
    (.or (.cmp .eq (.var "t") (.lit 0))
      (.cmp .ne (.mod (.pow (.var "g") (.var "t")) (.var "N")) (.lit 1)))

/-- Decode the finite no-collision clause independently of its containing program row. -/
theorem period_guard_of_clause (de : DefEnv) (fuel : Nat) (c : Ctx)
    (na d ℓ g N : Nat) (hna : c.lookupVar "nA" = (na : ℂ))
    (hd : c.lookupVar "ehD" = (d : ℂ)) (hℓ : c.lookupVar "ehL" = (ℓ : ℂ))
    (hg : c.lookupVar "g" = (g : ℂ)) (hn : c.lookupVar "N" = (N : ℂ)) (hN : 0 < N)
    (h : SProp'.holds de fuel c periodClause) :
    ∀ t, t < 2 ^ na + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1 := by
  have bound := evalF_add_nat de fuel c _ _ _ _
    (valN_pow _ _ _ _ _ 2 na (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hna))
    (evalF_mul_nat _ _ _ _ _ d (2 ^ ℓ - 1) (valN_var _ _ _ _ _ hd)
      (valN_sub _ _ _ _ _ (2 ^ ℓ) 1
        (valN_pow _ _ _ _ _ 2 ℓ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hℓ))
        (evalF_lit_any _ _ _ _) (by
          have hp : 0 < 2 ^ ℓ := by positivity
          omega)))
  change ∀ t < toN (SExpr.evalF de fuel c _), _ at h
  rw [valN_toN bound] at h
  intro t ht
  specialize h t ht
  let ct := c.withVar "t" (t : ℂ)
  have tv : SExpr.evalF de fuel ct (.var "t") = (t : ℂ) := by
    simp [evalF_var_any, ct, Ctx.withVar, Ctx.lookupVar]
  have gv : SExpr.evalF de fuel ct (.var "g") = (g : ℂ) :=
    valN_var _ _ _ _ _ (by simpa [ct, Ctx.withVar, Ctx.lookupVar] using! hg)
  have nv : SExpr.evalF de fuel ct (.var "N") = (N : ℂ) :=
    valN_var _ _ _ _ _ (by simpa [ct, Ctx.withVar, Ctx.lookupVar] using! hn)
  rcases h with h | h
  · exact Or.inl (eq_of_holds _ _ _ _ _ _ _ tv (evalF_lit_any _ _ _ _) h)
  · exact Or.inr (ne_of_holds _ _ _ _ _ _ _
      (valN_mod _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ g t gv tv) nv hN) (evalF_lit_any _ _ _ _) h)

end FormalRV.Audit.GidneyEkera2021.HoareSuccessRequires
