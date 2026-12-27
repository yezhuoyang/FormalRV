import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.TopRwReq
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Outcomes.HoareSuccessRequires
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# The runway top `requires`, encoded: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReqExact` that read no
program: `clause_of_period_guard`, `factorN_of_primes`. CainXu2026, Jacinto2026 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReqExact` keeps the rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-! ## The top `requires`, encoded

`rw_req_of_requires` reads every premise of the runway top row off the parsed `requires`. The
reading loses only three conjuncts (`0 < gInv`, `gInv < N`, `N < 2^W`), which the top proof never
uses. With those three it is exact: `rw_requires_of_req` proves the parsed `requires` from the
numbers alone. A regression fixture states its point in these numbers. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021
open GEWordContract
open FormalRV.Audit.GidneyEkera2021.ResourceProof (measLaChainN)
open FormalRV.Audit.GidneyEkera2021.HoareTableRequires (tableArgsNE entryExpr
  modularTableClauseNE tableArgsAt modularTableClauseAt)
open FormalRV.Audit.GidneyEkera2021.HoareSuccessRequires (factorN primeClause periodClause)

/-! ### The period and factor clauses -/

/-- the finite no-collision clause, from its guard -/
theorem clause_of_period_guard (de : DefEnv) (fuel : Nat) (c : Ctx)
    (na d ℓ g N : Nat) (hna : c.lookupVar "nA" = (na : ℂ))
    (hd : c.lookupVar "ehD" = (d : ℂ)) (hℓ : c.lookupVar "ehL" = (ℓ : ℂ))
    (hg : c.lookupVar "g" = (g : ℂ)) (hn : c.lookupVar "N" = (N : ℂ)) (hN : 0 < N)
    (h : ∀ t, t < 2 ^ na + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1) :
    SProp'.holds de fuel c periodClause := by
  have bound := evalF_add_nat de fuel c _ _ _ _
    (valN_pow _ _ _ _ _ 2 na (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hna))
    (evalF_mul_nat _ _ _ _ _ d (2 ^ ℓ - 1) (valN_var _ _ _ _ _ hd)
      (valN_sub _ _ _ _ _ (2 ^ ℓ) 1
        (valN_pow _ _ _ _ _ 2 ℓ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hℓ))
        (evalF_lit_any _ _ _ _) (by
          have hp : 0 < 2 ^ ℓ := by positivity
          omega)))
  change ∀ t < toN (SExpr.evalF de fuel c _), _
  rw [valN_toN bound]
  intro t ht
  let ct := c.withVar "t" (t : ℂ)
  have tv : SExpr.evalF de fuel ct (.var "t") = (t : ℂ) := by
    simp [evalF_var_any, ct, Ctx.withVar, Ctx.lookupVar]
  have gv : SExpr.evalF de fuel ct (.var "g") = (g : ℂ) :=
    valN_var _ _ _ _ _ (by simpa [ct, Ctx.withVar, Ctx.lookupVar] using! hg)
  have nv : SExpr.evalF de fuel ct (.var "N") = (N : ℂ) :=
    valN_var _ _ _ _ _ (by simpa [ct, Ctx.withVar, Ctx.lookupVar] using! hn)
  rcases h t ht with h | h
  · exact Or.inl (holds_eq _ _ _ _ _ _ _ tv (evalF_lit_any _ _ _ _) h)
  · exact Or.inr (holds_ne _ _ _ _ _ _ _
      (valN_mod _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ g t gv tv) nv hN) (evalF_lit_any _ _ _ _) h)

/-- the two roots of `x² − d·x + N` for `N = p·q`, `d = p + q`, `p < q` -/
theorem factorN_of_primes (p q : Nat) (hpq : p < q) :
    factorN false (p + q) (p * q) = p ∧ factorN true (p + q) (p * q) = q := by
  have hsq : (p + q) * (p + q) - 4 * (p * q) = (q - p) * (q - p) := by
    obtain ⟨r, rfl⟩ : ∃ r, q = p + r := ⟨q - p, by omega⟩
    rw [show p + r - p = r by omega]
    have e : (p + (p + r)) * (p + (p + r)) = 4 * (p * (p + r)) + r * r := by ring
    omega
  have hs : Nat.sqrt ((p + q) * (p + q) - 4 * (p * q)) = q - p := by
    rw [hsq, Nat.sqrt_eq]
  unfold factorN
  simp only [Bool.false_eq_true, ↓reduceIte, hs]
  omega

end GERunway
