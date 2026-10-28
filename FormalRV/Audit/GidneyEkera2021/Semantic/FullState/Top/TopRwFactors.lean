import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwTable
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareSuccessRequires

/-!
# The factor clauses of Ekerå's offset reduction, decoded

The top `requires` states the factorization through the factor sum
`ehSum(ehD, ehM) = 2*(ehD + 2^ehM + 1)` (ePrint 2017/1122, App. A.2): `4*N ≤ ehSum²`, the roots
`ehFactorHigh/Low(ehSum, N)` of `x² − ehSum·x + N`, their order, and their primality by trial
division. Decoded (`factorization_of_fieldsO`), they give distinct primes `p, q` with `N = pq` and
`p + q = 2(ehD + 2^ehM + 1)`.
-/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.HoareSuccessRequires (factorName factorN primeClause)
open GEFullStatePilot (newDefs)

/-- `ehSum(ehD, ehM)`, as the requires writes it -/
def sumExpr : SExpr := .app "ehSum" [.var "ehD", .var "ehM"]
/-- `ehFactorHigh/Low(ehSum(ehD, ehM), N)` -/
def factorExprO (high : Bool) : SExpr := .app (factorName high) [sumExpr, .var "N"]
/-- `ehRootEq(a, ehSum(ehD, ehM), N)`, expanded -/
def rootClauseO (a : SExpr) : SProp' := .cmp .eq (.add (.mul a a) (.var "N")) (.mul sumExpr a)
/-- the seven factor clauses -/
def factorFieldsO : SProp' :=
  ([.cmp .le (.mul (.lit 4) (.var "N")) (.mul sumExpr sumExpr),
    rootClauseO (factorExprO true), rootClauseO (factorExprO false),
    .cmp .lt (.lit 1) (factorExprO false), .cmp .lt (factorExprO false) (factorExprO true),
    primeClause (factorExprO false), primeClause (factorExprO true)] : List SProp').foldr .and .tt

/-- the parsed body of `define ehSum(d, m) = 2*(d + 2^m + 1)` -/
def sumBody : SExpr := .mul (.lit 2) (.add (.add (.var "d") (.pow (.lit 2) (.var "m"))) (.lit 1))

/-- the discriminant `isqrt(d*d - 4*nn)`, its second formal named `nn` -/
def discriminantN (nn : String) : SExpr :=
  .isqrt (.sub (.mul (.var "d") (.var "d")) (.mul (.lit 4) (.var nn)))

/-- the parsed bodies of `ehFactorHigh/Low(d, nn) = (d ± isqrt(d*d - 4*nn))//2` -/
def factorBodyN (nn : String) (high : Bool) : SExpr :=
  .fdiv (if high then .add (.var "d") (discriminantN nn) else .sub (.var "d") (discriminantN nn))
    (.lit 2)

/-- the lookups a define table must answer to evaluate the offset factor clauses; the factor
defines' second formal is `nn` -/
structure OffsetFactorDefs (de : DefEnv) (nn : String) : Prop where
  ne : nn ≠ "d"
  sum : de.find? (fun p ↦ p.1 == "ehSum") =
    some ("ehSum", { params := ["d", "m"], body := sumBody })
  low : de.find? (fun p ↦ p.1 == factorName false) =
    some (factorName false, { params := ["d", nn], body := factorBodyN nn false })
  high : de.find? (fun p ↦ p.1 == factorName true) =
    some (factorName true, { params := ["d", nn], body := factorBodyN nn true })

theorem OffsetFactorDefs.factor {de : DefEnv} {nn : String} (hd : OffsetFactorDefs de nn)
    (high : Bool) :
    de.find? (fun p ↦ p.1 == factorName high) =
      some (factorName high, { params := ["d", nn], body := factorBodyN nn high }) := by
  cases high
  · exact hd.low
  · exact hd.high

/-- `ehSum(ehD, ehM)` is `2(d + 2^m + 1)` -/
theorem sum_valueD (de : DefEnv) {nn : String} (hd : OffsetFactorDefs de nn) (F : Nat) (c : Ctx) (d m : Nat)
    (hD : c.lookupVar "ehD" = (d : ℂ))
    (hM : c.lookupVar "ehM" = (m : ℂ)) :
    SExpr.evalF de (F + 1) c sumExpr = ((2 * (d + 2 ^ m + 1) : Nat) : ℂ) := by
  unfold sumExpr
  rw [evalF_app_any de F c _ _ _ _ hd.sum]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
    List.cons_append, List.nil_append, evalF_var_any, hD, hM]
  set cx : Ctx := { c with vars := [("d", (d : ℂ)), ("m", (m : ℂ))] ++ c.vars }
  have hd : SExpr.evalF de F cx (.var "d") = (d : ℂ) := by
    simp [evalF_var_any, cx, Ctx.lookupVar]
  have hm : SExpr.evalF de F cx (.var "m") = (m : ℂ) := by
    simp [evalF_var_any, cx, Ctx.lookupVar]
  unfold sumBody
  exact evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ hd (valN_pow _ _ _ _ _ 2 m (evalF_lit_any _ _ _ _) hm)) (evalF_lit_any _ _ _ _))

/-- the factor expressions on the factor sum `s` -/
theorem factor_valueD (de : DefEnv) {nn : String} (hd : OffsetFactorDefs de nn) (F : Nat) (high : Bool)
    (d m N : Nat) (c : Ctx)
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hM : c.lookupVar "ehM" = (m : ℂ))
    (hN : c.lookupVar "N" = (N : ℂ))
    (hdisc : 4 * N ≤ (2 * (d + 2 ^ m + 1)) * (2 * (d + 2 ^ m + 1))) :
    SExpr.evalF de (F + 2) c (factorExprO high) =
      (factorN high (2 * (d + 2 ^ m + 1)) N : ℂ) := by
  set s := 2 * (d + 2 ^ m + 1) with hs
  unfold factorExprO
  rw [evalF_app_any de (F + 1) c _ _ _ _ (hd.factor high)]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
    List.cons_append, List.nil_append, sum_valueD de hd F c d m hD hM, evalF_var_any, hN]
  let cx : Ctx := { c with vars := [("d", (s : ℂ)), (nn, (N : ℂ))] ++ c.vars }
  change SExpr.evalF de (F + 1) cx (factorBodyN nn high) = (factorN high s N : ℂ)
  have hne : ("d" == nn) = false := by
    simpa [beq_iff_eq] using hd.ne.symm
  have hd : SExpr.evalF de (F + 1) cx (.var "d") = (s : ℂ) := by
    simp [evalF_var_any, cx, Ctx.lookupVar]
  have hn : SExpr.evalF de (F + 1) cx (.var nn) = (N : ℂ) := by
    simp [evalF_var_any, cx, Ctx.lookupVar, List.find?, hne]
  have hsq : SExpr.evalF de (F + 1) cx (discriminantN nn) =
      (Nat.sqrt (s * s - 4 * N) : ℂ) := by
    rw [discriminantN, evalF_isqrt_any,
      valN_toN (valN_sub _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ hd hd)
        (evalF_mul_nat _ _ _ _ _ 4 N (evalF_lit_any _ _ _ _) hn) hdisc)]
  have hsd : Nat.sqrt (s * s - 4 * N) ≤ s := by
    have h1 := Nat.sqrt_le (s * s - 4 * N)
    have h2 := Nat.sub_le (s * s) (4 * N)
    nlinarith
  cases high
  · exact valN_fdiv _ _ _ _ _ _ 2
      (valN_sub _ _ _ _ _ _ _ hd hsq hsd) (evalF_lit_any _ _ _ _) (by decide)
  · exact valN_fdiv _ _ _ _ _ _ 2
      (evalF_add_nat _ _ _ _ _ _ _ hd hsq) (evalF_lit_any _ _ _ _) (by decide)

private theorem prime_of_clauseD (de : DefEnv) {nn : String} (hd : OffsetFactorDefs de nn) (F : Nat)
    (high : Bool) (d m N : Nat) (c : Ctx)
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hM : c.lookupVar "ehM" = (m : ℂ))
    (hN : c.lookupVar "N" = (N : ℂ))
    (hdisc : 4 * N ≤ (2 * (d + 2 ^ m + 1)) * (2 * (d + 2 ^ m + 1)))
    (hpos : 2 ≤ factorN high (2 * (d + 2 ^ m + 1)) N)
    (h : SProp'.holds de (F + 2) c (primeClause (factorExprO high))) :
    (factorN high (2 * (d + 2 ^ m + 1)) N).Prime := by
  apply Nat.prime_def_lt'.mpr
  refine ⟨hpos, ?_⟩
  intro a ha halt hadvd
  change ∀ a < toN (SExpr.evalF de (F + 2) c (factorExprO high)), _ at h
  rw [factor_valueD de hd F high d m N c hD hM hN hdisc, toN_natCast] at h
  specialize h a halt
  let ca := c.withVar "a" (a : ℂ)
  have hda : ca.lookupVar "ehD" = (d : ℂ) := by
    simpa [ca, Ctx.withVar, Ctx.lookupVar] using hD
  have hma : ca.lookupVar "ehM" = (m : ℂ) := by
    simpa [ca, Ctx.withVar, Ctx.lookupVar] using hM
  have hna : ca.lookupVar "N" = (N : ℂ) := by
    simpa [ca, Ctx.withVar, Ctx.lookupVar] using hN
  have haV : SExpr.evalF de (F + 2) ca (.var "a") = (a : ℂ) := by
    simp [ca, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  rcases h with h | h
  · have := lt_of_holds _ _ _ _ _ _ _ haV (evalF_lit_any _ _ _ _) h
    omega
  · have := ne_of_holds _ _ _ _ _ _ _
      (valN_mod _ _ _ _ _ _ _ (factor_valueD de hd F high d m N ca hda hma hna hdisc) haV
        (by omega))
      (evalF_lit_any _ _ _ _) h
    exact this (Nat.mod_eq_zero_of_dvd hadvd)

/-- **The factor clauses of the offset reduction, decoded**: distinct primes `p, q` with
`N = pq` and `p + q = 2(ehD + 2^ehM + 1)`. -/
theorem factorization_of_fieldsD (de : DefEnv) {nn : String} (hd : OffsetFactorDefs de nn) (F : Nat)
    (d m N : Nat) (c : Ctx)
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hM : c.lookupVar "ehM" = (m : ℂ))
    (hN : c.lookupVar "N" = (N : ℂ))
    (h : SProp'.holds de (F + 2) c factorFieldsO) :
    let p := factorN false (2 * (d + 2 ^ m + 1)) N
    let q := factorN true (2 * (d + 2 ^ m + 1)) N
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ N = p * q ∧ 2 * (d + 2 ^ m + 1) = p + q := by
  simp only [factorFieldsO, List.foldr, SProp'.holds] at h
  obtain ⟨hdc, hq, hp, h2, hpq, hpp, hqq, _⟩ := h
  have sv := sum_valueD de hd (F + 1) c d m hD hM
  have nv := valN_var de (F + 2) c "N" N hN
  have hd' := le_of_holds _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ 4 N (evalF_lit_any _ _ _ _) nv) (evalF_mul_nat _ _ _ _ _ _ _ sv sv) hdc
  have pv := factor_valueD de hd F false d m N c hD hM hN hd'
  have qv := factor_valueD de hd F true d m N c hD hM hN hd'
  have hp' := eq_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ pv pv) nv)
    (evalF_mul_nat _ _ _ _ _ _ _ sv pv) hp
  have hq' := eq_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ qv qv) nv)
    (evalF_mul_nat _ _ _ _ _ _ _ sv qv) hq
  have h2' := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) pv h2
  have hpq' := lt_of_holds _ _ _ _ _ _ _ pv qv hpq
  have hpPrime := prime_of_clauseD de hd F false d m N c hD hM hN hd' (by omega) hpp
  have hqPrime := prime_of_clauseD de hd F true d m N c hD hM hN hd' (by omega) hqq
  dsimp only
  refine ⟨hpPrime, hqPrime, by omega, ?_, ?_⟩ <;> nlinarith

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

/-- For odd `N = pq` with `p + q = 2(d + 2^m + 1)`: both primes are odd, the short logarithm is
`d = (p − 1)/2 + (q − 1)/2 − 2^m`, and `f(N)` does not truncate: `2^m ≤ (N − 1)/2`. -/
theorem offset_facts (p q d m N : Nat) (hp : p.Prime) (hq : q.Prime) (hNpq : N = p * q)
    (hodd : N % 2 = 1) (hsum : 2 * (d + 2 ^ m + 1) = p + q) :
    p ≠ 2 ∧ q ≠ 2 ∧ d = (p - 1) / 2 + (q - 1) / 2 - 2 ^ m ∧
      2 ^ m ≤ (p - 1) / 2 + (q - 1) / 2 ∧ 2 ^ m ≤ (N - 1) / 2 :=
  FormalRV.Shor.EkeraHastad.OffsetReduction.offset_of_factor_sum p q d m N hp hq hNpq hodd hsum

#verify_clean GERunway.sum_value
#verify_clean GERunway.factor_valueO
#verify_clean GERunway.factorization_of_fieldsO
#verify_clean GERunway.factorization_of_fieldsD
#verify_clean GERunway.offset_facts

end GERunway