import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareIdealOutcome
import FormalRV.Audit.GidneyEkera2021.Semantic.Validation.PaddingRegression
import FormalRV.QParamSpec.Basis.Probability.PermutationOverlap
import FormalRV.QParamSpec.Basis.Probability.PureEventDistance
import FormalRV.Shor.EkeraHastad.ArithmeticBudget
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareTableRequires
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Runway.HoareRunwayValue
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareModularTableValue

/-!
# GE2021 top requirement: decoding the factoring and period clauses

This module decodes the remaining analytic and number-theoretic input conditions from the actual authored
GE2021 top requirement; no output distribution is an input. It defines the authored factor expressions
`factorExpr` and their values `factorN`, proves `factor_definition` and `factor_value` (one application
level evaluates them), and decodes the clause list `factorFields` into the factorization of `N` into two
distinct primes with `d = p + q` (`factorization_of_fields`). `period_guard_of_clause` decodes the finite
no-collision clause `periodClause` independently of its containing program row.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoareSuccessRequires

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open ResourceProof (geDefs geTopReq)

def factorName (high : Bool) : String := if high then "ehFactorHigh" else "ehFactorLow"
def factorExpr (high : Bool) : SExpr := .app (factorName high) [.var "ehD", .var "N"]
private def discriminant : SExpr :=
  .isqrt (.sub (.mul (.var "d") (.var "d")) (.mul (.lit 4) (.var "N")))
private def factorBody (high : Bool) : SExpr :=
  .fdiv (if high then .add (.var "d") discriminant else .sub (.var "d") discriminant) (.lit 2)

/-- These are abbreviations of the two existing authored integer expressions. -/
def factorN (high : Bool) (d N : Nat) : Nat :=
  if high then (d + Nat.sqrt (d * d - 4 * N)) / 2 else (d - Nat.sqrt (d * d - 4 * N)) / 2

theorem factor_definition (high : Bool) :
    geDefs.find? (fun p => p.1 == factorName high) =
      some (factorName high, { params := ["d", "N"], body := factorBody high }) := by
  cases high <;> rfl

/-- A single application level suffices for both actual factor expressions. -/
theorem factor_value (F : Nat) (high : Bool) (d N : Nat) (c : Ctx)
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hN : c.lookupVar "N" = (N : ℂ))
    (hdisc : 4 * N ≤ d * d) :
    SExpr.evalF geDefs (F + 1) c (factorExpr high) = (factorN high d N : ℂ) := by
  unfold factorExpr
  rewrite [evalF_app_any geDefs F c _ _ _ _ (factor_definition high)]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
    List.cons_append, List.nil_append, evalF_var_any, hD, hN]
  let cx : Ctx := { c with vars := [("d", (d : ℂ)), ("N", (N : ℂ))] ++ c.vars }
  change SExpr.evalF geDefs F cx (factorBody high) = (factorN high d N : ℂ)
  have hd : SExpr.evalF geDefs F cx (.var "d") = (d : ℂ) := by
    simp [evalF_var_any, cx, Ctx.lookupVar]
  have hn : SExpr.evalF geDefs F cx (.var "N") = (N : ℂ) := by
    simp [evalF_var_any, cx, Ctx.lookupVar]
  have hs : SExpr.evalF geDefs F cx discriminant = (Nat.sqrt (d * d - 4 * N) : ℂ) := by
    rw [discriminant, evalF_isqrt_any,
      valN_toN (valN_sub _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ hd hd)
        (evalF_mul_nat _ _ _ _ _ 4 N (evalF_lit_any _ _ _ _) hn) hdisc)]
  have hsd : Nat.sqrt (d * d - 4 * N) ≤ d := by
    have hs := Nat.sqrt_le (d * d - 4 * N)
    have hb := Nat.sub_le (d * d) (4 * N)
    nlinarith
  cases high
  · exact valN_fdiv _ _ _ _ _ _ 2
      (valN_sub _ _ _ _ _ _ _ hd hs hsd) (evalF_lit_any _ _ _ _) (by decide)
  · exact valN_fdiv _ _ _ _ _ _ 2
      (evalF_add_nat _ _ _ _ _ _ _ hd hs) (evalF_lit_any _ _ _ _) (by decide)

def primeClause (a : SExpr) : SProp' :=
  .allLt "a" a (.or (.cmp .lt (.var "a") (.lit 2))
    (.cmp .ne (.mod a (.var "a")) (.lit 0)))
def rootClause (a : SExpr) : SProp' :=
  .cmp .eq (.add (.mul a a) (.var "N")) (.mul (.var "ehD") a)
def factorFields : SProp' :=
  ([.cmp .le (.mul (.lit 4) (.var "N")) (.mul (.var "ehD") (.var "ehD")),
    rootClause (factorExpr true), rootClause (factorExpr false),
    .cmp .lt (.lit 1) (factorExpr false), .cmp .lt (factorExpr false) (factorExpr true),
    primeClause (factorExpr false), primeClause (factorExpr true)] : List SProp').foldr .and .tt

private theorem prime_of_source_clause (F : Nat) (high : Bool) (d N : Nat) (c : Ctx)
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hN : c.lookupVar "N" = (N : ℂ))
    (hdisc : 4 * N ≤ d * d) (hpos : 2 ≤ factorN high d N)
    (h : SProp'.holds geDefs (F + 1) c (primeClause (factorExpr high))) :
    (factorN high d N).Prime := by
  apply Nat.prime_def_lt'.mpr
  refine ⟨hpos, ?_⟩
  intro a ha halt hadvd
  change ∀ a < toN (SExpr.evalF geDefs (F + 1) c (factorExpr high)), _ at h
  rw [factor_value F high d N c hD hN hdisc, toN_natCast] at h
  specialize h a halt
  let ca := c.withVar "a" (a : ℂ)
  have hda : ca.lookupVar "ehD" = (d : ℂ) := by
    simpa [ca, Ctx.withVar, Ctx.lookupVar] using hD
  have hna : ca.lookupVar "N" = (N : ℂ) := by
    simpa [ca, Ctx.withVar, Ctx.lookupVar] using hN
  have haV : SExpr.evalF geDefs (F + 1) ca (.var "a") = (a : ℂ) := by
    simp [ca, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  rcases h with h | h
  · have := lt_of_holds _ _ _ _ _ _ _ haV (evalF_lit_any _ _ _ _) h
    omega
  · have := ne_of_holds _ _ _ _ _ _ _
      (valN_mod _ _ _ _ _ _ _ (factor_value F high d N ca hda hna hdisc) haV (by omega))
      (evalF_lit_any _ _ _ _) h
    exact this (Nat.mod_eq_zero_of_dvd hadvd)

/-- Decode the common authored factor clauses without requiring a particular program row. -/
theorem factorization_of_fields (F : Nat) (d N : Nat) (c : Ctx)
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hN : c.lookupVar "N" = (N : ℂ))
    (h : SProp'.holds geDefs (F + 1) c factorFields) :
    let p := factorN false d N
    let q := factorN true d N
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ N = p * q ∧ d = p + q := by
  simp only [factorFields, List.foldr, SProp'.holds] at h
  obtain ⟨hd, hq, hp, h2, hpq, hpp, hqq, _⟩ := h
  have dv := valN_var geDefs (F + 1) c "ehD" d hD
  have nv := valN_var geDefs (F + 1) c "N" N hN
  have hd' := le_of_holds _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ 4 N (evalF_lit_any _ _ _ _) nv) (evalF_mul_nat _ _ _ _ _ d d dv dv) hd
  have pv := factor_value F false d N c hD hN hd'
  have qv := factor_value F true d N c hD hN hd'
  have hp' := eq_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ pv pv) nv)
    (evalF_mul_nat _ _ _ _ _ _ _ dv pv) hp
  have hq' := eq_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ qv qv) nv)
    (evalF_mul_nat _ _ _ _ _ _ _ dv qv) hq
  have h2' := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) pv h2
  have hpq' := lt_of_holds _ _ _ _ _ _ _ pv qv hpq
  have hpPrime := prime_of_source_clause F false d N c hD hN hd' (by omega) hpp
  have hqPrime := prime_of_source_clause F true d N c hD hN hd' (by omega) hqq
  dsimp only
  refine ⟨hpPrime, hqPrime, by omega, ?_, ?_⟩ <;> nlinarith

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
    valN_var _ _ _ _ _ (by simpa [ct, Ctx.withVar, Ctx.lookupVar] using hg)
  have nv : SExpr.evalF de fuel ct (.var "N") = (N : ℂ) :=
    valN_var _ _ _ _ _ (by simpa [ct, Ctx.withVar, Ctx.lookupVar] using hn)
  rcases h with h | h
  · exact Or.inl (eq_of_holds _ _ _ _ _ _ _ tv (evalF_lit_any _ _ _ _) h)
  · exact Or.inr (ne_of_holds _ _ _ _ _ _ _
      (valN_mod _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ g t gv tv) nv hN) (evalF_lit_any _ _ _ _) h)

#verify_clean factor_definition
#verify_clean factor_value
#verify_clean prime_of_source_clause
#verify_clean factorization_of_fields
#verify_clean period_guard_of_clause

end FormalRV.Audit.GidneyEkera2021.HoareSuccessRequires
