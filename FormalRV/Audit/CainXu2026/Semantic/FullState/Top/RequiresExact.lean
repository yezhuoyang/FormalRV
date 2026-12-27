import FormalRV.Audit.CainXu2026.Semantic.Readout.Outcomes.HoareSuccessTables
import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpTables
import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpInputLayout
import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareIQFTAdmission
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReqExact
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.TopRwReqExact

/-!
# Cain–Xu top `requires`, encoded from its numbers

This module reads the production decoders of Cain–Xu's top `requires` backwards. `CxTopReq` gives the parsed
`requires` as numbers, one field per conjunct in source order, and `cx_requires_of_req` proves every parsed
conjunct at a context whose variables and arrays carry numbers satisfying it. The generic clauses
(`clause_of_tboundD`, `clause_of_primeD`, `fields_of_factorizationD`) hold in any define table with the
right defines, and the table and phase clauses (`clause_of_table`, `clause_of_phase`, with `table_value`)
are proved for every index at once, so a point of any size needs no enumeration.
-/

/-! ## CainXu's top `requires`, encoded

The production decoders read CainXu's parsed top `requires` into the numbers its row uses
(`HoareSuccessConditions`, `HoareSuccessTables`, `HoareModExpTables`, `HoareModExpInputLayout`,
`HoareIQFTRequires`). `cx_requires_of_req` reads them backwards: every conjunct of the parsed
`requires` holds at a context whose variables and arrays are given numbers satisfying `CxTopReq`.
The table and phase clauses and the factor and period clauses are proved from their numeric forms
for every index at once, so a point of any size needs no enumeration. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CainXu2026.RequiresExact

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.HoareTableRequires (tableArgsNE entryExpr
  modularTableClauseNE)
open FormalRV.Audit.GidneyEkera2021.HoareSuccessRequires (factorN primeClause periodClause)
open FormalRV.Audit.GidneyEkera2021.HoareStraddledExponent (StraddleDefs factorSN factorS_lt
  factorS_value)
open FormalRV.Audit.CainXu2026.HoareStraddledRecoverBound (tableValueSN)
open FormalRV.Audit.GidneyEkera2021.HoareWindowValue (sourceWindowN)
open FormalRV.Audit.GidneyEkera2021.HoarePhaseTablePacking (phaseWordN)
open GERunway (OffsetFactorDefs factorFieldsO factorExprO sumExpr sum_valueD factor_valueD
  factorN_of_primes phField phWidth phOff phHalf phOffset)
open ProgramProof (cxDefs cxTopReq)

/-! ### Generic clauses -/

/-- `≥`, as its clause -/
theorem holds_ge (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ))
    (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (hab : b ≤ a) : SProp'.holds de fuel c (SProp'.cmp CmpOp.ge l r) := by
  simp only [SProp'.holds, hl, hr, toI_natCast]
  show ((b : Nat) : ℤ) ≤ ((a : Nat) : ℤ)
  exact_mod_cast hab

/-- the table word bound, as its clause, in any define table -/
theorem clause_of_tboundD (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Nat → Nat)
    (hT : ∀ i, c.lookupArr "T" i = (T i : ℂ))
    (hb : ∀ j, j < 2 * v "numMults" * v "numWinMul" * v "tSize" → T j < 2 ^ v "W") :
    SProp'.holds de F c (.allLt "a"
      (.mul (.mul (.mul (.lit 2) (.var "numMults")) (.var "numWinMul")) (.var "tSize"))
      (.cmp .lt (.idx "T" (.var "a")) (.pow (.lit 2) (.var "W")))) := by
  have varValue (s : String) := valN_var de F c s (v s) (hv s)
  have hbound := evalF_mul_nat de F c _ _ _ (v "tSize")
    (evalF_mul_nat _ _ _ _ _ _ (v "numWinMul")
      (evalF_mul_nat _ _ _ _ _ 2 (v "numMults") (evalF_lit_any _ _ _ _) (varValue "numMults"))
      (varValue "numWinMul")) (varValue "tSize")
  change ∀ a < toN (SExpr.evalF de F c _), SProp'.holds de F (c.withVar "a" (a : ℂ)) _
  rw [valN_toN hbound]
  intro j hj
  let cj := c.withVar "a" (j : ℂ)
  have hread : SExpr.evalF de F cj (.idx "T" (.var "a")) = (T j : ℂ) := by
    rw [evalF_idx_any, evalF_var_any]
    have ha : cj.lookupVar "a" = (j : ℂ) := by simp [cj, Ctx.withVar, Ctx.lookupVar]
    rw [ha, toN_natCast]
    exact hT j
  have hW : cj.lookupVar "W" = (v "W" : ℂ) := by
    simpa [cj, Ctx.withVar, Ctx.lookupVar] using! hv "W"
  exact holds_lt _ _ _ _ _ _ _ hread
    (valN_pow _ _ _ _ _ 2 (v "W") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hW)) (hb j hj)

/-- a prime's authored divisor test on the offset factor sum, in any define table carrying the
offset factor defines -/
theorem clause_of_primeD (de : DefEnv) {nn : String} (hd : OffsetFactorDefs de nn) (F : Nat)
    (high : Bool) (d m N : Nat) (c : Ctx)
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hM : c.lookupVar "ehM" = (m : ℂ))
    (hN : c.lookupVar "N" = (N : ℂ))
    (hdisc : 4 * N ≤ (2 * (d + 2 ^ m + 1)) * (2 * (d + 2 ^ m + 1)))
    (hp : (factorN high (2 * (d + 2 ^ m + 1)) N).Prime) :
    SProp'.holds de (F + 2) c (primeClause (factorExprO high)) := by
  change ∀ a < toN (SExpr.evalF de (F + 2) c (factorExprO high)), _
  rw [factor_valueD de hd F high d m N c hD hM hN hdisc, toN_natCast]
  intro a ha
  let ca := c.withVar "a" (a : ℂ)
  have hda : ca.lookupVar "ehD" = (d : ℂ) := by
    simpa [ca, Ctx.withVar, Ctx.lookupVar] using! hD
  have hma : ca.lookupVar "ehM" = (m : ℂ) := by
    simpa [ca, Ctx.withVar, Ctx.lookupVar] using! hM
  have hna : ca.lookupVar "N" = (N : ℂ) := by
    simpa [ca, Ctx.withVar, Ctx.lookupVar] using! hN
  have haV : SExpr.evalF de (F + 2) ca (.var "a") = (a : ℂ) := by
    simp [ca, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  by_cases h2 : a < 2
  · exact Or.inl (holds_lt _ _ _ _ _ _ _ haV (evalF_lit_any _ _ _ _) h2)
  · refine Or.inr (holds_ne _ _ _ _ _ _ 0
      (valN_mod _ _ _ _ _ _ _ (factor_valueD de hd F high d m N ca hda hma hna hdisc) haV
        (by omega))
      (evalF_lit_any _ _ _ _) ?_)
    intro h0
    rcases hp.eq_one_or_self_of_dvd a (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

/-- the offset reduction's factor clauses, from a factorisation into two distinct primes with
`p + q = 2(d + 2^m + 1)`, in any define table carrying the offset factor defines -/
theorem fields_of_factorizationD (de : DefEnv) {nn : String} (hd : OffsetFactorDefs de nn)
    (F : Nat) (d m N : Nat) (c : Ctx)
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hM : c.lookupVar "ehM" = (m : ℂ))
    (hN : c.lookupVar "N" = (N : ℂ))
    (h : ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ N = p * q ∧ 2 * (d + 2 ^ m + 1) = p + q) :
    SProp'.holds de (F + 2) c factorFieldsO := by
  obtain ⟨p, q, hp, hq, hne, hNpq, hsum⟩ := h
  wlog hlt : p < q generalizing p q
  · exact this q p hq hp (Ne.symm hne) (by rw [hNpq]; ring) (by omega) (by omega)
  have hdisc : 4 * N ≤ (2 * (d + 2 ^ m + 1)) * (2 * (d + 2 ^ m + 1)) := by
    rw [hNpq, hsum]
    nlinarith [Nat.zero_le (q - p)]
  obtain ⟨hlo, hhi⟩ := factorN_of_primes p q hlt
  rw [← hNpq, ← hsum] at hlo hhi
  have sv := sum_valueD de hd (F + 1) c d m hD hM
  have nv := valN_var de (F + 2) c "N" N hN
  have pv := factor_valueD de hd F false d m N c hD hM hN hdisc
  have qv := factor_valueD de hd F true d m N c hD hM hN hdisc
  rw [hlo] at pv
  rw [hhi] at qv
  have hp2 := hp.two_le
  simp only [factorFieldsO, List.foldr, SProp'.holds]
  refine ⟨holds_le _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ 4 N (evalF_lit_any _ _ _ _) nv)
      (evalF_mul_nat _ _ _ _ _ _ _ sv sv) hdisc,
    holds_eq _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ qv qv) nv)
      (evalF_mul_nat _ _ _ _ _ _ _ sv qv) (by rw [hNpq, hsum]; ring),
    holds_eq _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ pv pv) nv)
      (evalF_mul_nat _ _ _ _ _ _ _ sv pv) (by rw [hNpq, hsum]; ring),
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) pv (by omega),
    holds_lt _ _ _ _ _ _ _ pv qv hlt,
    clause_of_primeD de hd F false d m N c hD hM hN hdisc (by rw [hlo]; exact hp),
    clause_of_primeD de hd F true d m N c hD hM hN hdisc (by rw [hhi]; exact hq), trivial⟩

/-! ### CainXu's table value

The value of `geTableValue` in CainXu's define table, as `HoareSuccessTables` evaluates it (its
evaluation lemmas are private there). -/

private def physicalIndex : SExpr := .add (.mul (.var "k") (.var "wMul")) (.var "i")
private def physicalWeight : SExpr :=
  .add (.mul (.fdiv physicalIndex (.var "pieceLen")) (.var "gSep"))
    (.mod physicalIndex (.var "pieceLen"))
private def windowTerm : SExpr :=
  .iteCmp .lt physicalIndex
    (.mul (.app "pieceCount" [.var "bits", .var "gSep"]) (.var "pieceLen"))
    (.mul (.app "bit" [.var "y", .var "i"]) (.pow (.lit 2) physicalWeight)) (.lit 0)

private theorem window_lookup : cxDefs.find? (fun p ↦ p.1 == "geSourceWindow") =
    some ("geSourceWindow", {
      params := ["bits", "gSep", "pieceLen", "wMul", "k", "y"]
      body := .sum "i" (.var "wMul") windowTerm }) := rfl

private theorem window_value (F : Nat) (c : Ctx) (args : List SExpr)
    (bits gSep pieceLen wMul k y : Nat) (hg : 0 < gSep) (hp : 0 < pieceLen)
    (hargs : args.map (SExpr.evalF cxDefs (F + 2) c) =
      [(bits : ℂ), (gSep : ℂ), (pieceLen : ℂ), (wMul : ℂ), (k : ℂ), (y : ℂ)]) :
    SExpr.evalF cxDefs (F + 3) c (.app "geSourceWindow" args) =
      (sourceWindowN bits gSep pieceLen wMul k y : ℂ) := by
  rw [evalF_app_any cxDefs (F + 2) c _ _ _ _ window_lookup, hargs]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.cons_append, List.nil_append]
  let c' : Ctx := { c with vars := [("bits", (bits : ℂ)), ("gSep", (gSep : ℂ)),
    ("pieceLen", (pieceLen : ℂ)), ("wMul", (wMul : ℂ)), ("k", (k : ℂ)), ("y", (y : ℂ))] ++
      c.vars }
  change SExpr.evalF cxDefs (F + 2) c' (.sum "i" (.var "wMul") windowTerm) = _
  rw [valN_sum cxDefs (F + 2) c' "i" (.var "wMul") windowTerm wMul
    (fun i ↦ if k * wMul + i < ((bits + gSep - 1) / gSep) * pieceLen then
      bitN y i * 2 ^ ((k * wMul + i) / pieceLen * gSep + (k * wMul + i) % pieceLen) else 0)
    (valN_var _ _ _ _ _ rfl) ?_, foldl_range_add_eq_sum]
  · rfl
  · intro i hi
    let ci : Ctx := c'.withVar "i" (i : ℂ)
    have hv (name : String) (n : Nat) (hn : ci.lookupVar name = (n : ℂ)) :
        SExpr.evalF cxDefs (F + 2) ci (.var name) = (n : ℂ) := valN_var _ _ _ _ _ hn
    have hiVal : SExpr.evalF cxDefs (F + 2) ci physicalIndex = (k * wMul + i : ℕ) :=
      evalF_add_nat _ _ _ _ _ (k * wMul) i
        (evalF_mul_nat _ _ _ _ _ k wMul (hv "k" k rfl) (hv "wMul" wMul rfl)) (hv "i" i rfl)
    have hbound : SExpr.evalF cxDefs (F + 2) ci
        (.mul (.app "pieceCount" [.var "bits", .var "gSep"]) (.var "pieceLen")) =
        (((bits + gSep - 1) / gSep) * pieceLen : ℕ) :=
      evalF_mul_nat _ _ _ _ _ _ _
        (ResourceProof.pieceCount_value_at F ci _ _ bits gSep (valN_var _ _ _ _ _ rfl)
          (valN_var _ _ _ _ _ rfl) (by omega))
        (hv "pieceLen" pieceLen rfl)
    have hw : SExpr.evalF cxDefs (F + 2) ci physicalWeight =
        ((k * wMul + i) / pieceLen * gSep + (k * wMul + i) % pieceLen : ℕ) :=
      evalF_add_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ _ _
          (valN_fdiv _ _ _ _ _ _ _ hiVal (hv "pieceLen" pieceLen rfl) hp)
          (hv "gSep" gSep rfl))
        (valN_mod _ _ _ _ _ _ _ hiVal (hv "pieceLen" pieceLen rfl) hp)
    have hb : SExpr.evalF cxDefs (F + 2) ci (.app "bit" [.var "y", .var "i"]) =
        (bitN y i : ℂ) :=
      bit_value_gen cxDefs (by rfl) (F + 1) ci _ _ y i
        (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
    change SExpr.evalF cxDefs (F + 2) ci windowTerm = _
    unfold windowTerm
    conv_lhs => rw [SExpr.evalF]
    rw [hiVal, hbound]
    have hcmp : cmpHolds .lt ((k * wMul + i : ℕ) : ℂ)
        ((((bits + gSep - 1) / gSep) * pieceLen : ℕ) : ℂ) =
        decide (k * wMul + i < ((bits + gSep - 1) / gSep) * pieceLen) := by
      simp [cmpHolds]
      norm_cast
    rw [hcmp]
    dsimp only
    split <;> rename_i h
    · have h' := of_decide_eq_true h
      rw [ite_eq_left h']
      exact evalF_mul_nat _ _ _ _ _ _ _ hb
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) hw)
    · have h' : ¬ k * wMul + i < ((bits + gSep - 1) / gSep) * pieceLen := by simpa using! h
      rw [ite_eq_right h']
      exact evalF_lit_any _ _ _ _

private def factorArgs (swap : Bool) : List SExpr :=
  [.var "N", .var (if swap then "gInv" else "g"), .var (if swap then "g" else "gInv"),
    .var "wExp", .var "nA", .var "nE", .var "m",
    .mod (.var "a") (.pow (.lit 2) (.var "wExp"))]
private def sourceArgs : List SExpr :=
  [.var "bits", .var "gSep", .var "pieceLen", .var "wMul", .var "k",
    .fdiv (.var "a") (.pow (.lit 2) (.var "wExp"))]
private def tableBody : SExpr :=
  .mod (.mul (.iteCmp .eq (.var "pass") (.lit 0) (.app "geFactor" (factorArgs false))
      (.sub (.var "N") (.app "geFactor" (factorArgs true))))
    (.app "geSourceWindow" sourceArgs)) (.var "N")

private theorem table_lookup : cxDefs.find? (fun p ↦ p.1 == "geTableValue") =
    some ("geTableValue", {
      params := ["bits", "N", "g", "gInv", "wExp", "wMul", "gSep", "pieceLen", "nA",
        "nE", "m", "pass", "k", "a"]
      body := tableBody }) := rfl

/-- `geTableValue` in CainXu's define table is `tableValueSN` -/
theorem table_value (F : Nat) (c : Ctx) (args : List SExpr)
    (bits N g gInv wExp wMul gSep pieceLen nA nE m pass k a : Nat)
    (hN : 0 < N) (hg : 0 < gSep) (hp : 0 < pieceLen)
    (hnE : nE ≤ 2 * nA) (hoff : 2 ^ (2 * nA - nE) ≤ (N - 1) / 2)
    (hargs : args.map (SExpr.evalF cxDefs (F + 4) c) =
      [(bits : ℂ), (N : ℂ), (g : ℂ), (gInv : ℂ), (wExp : ℂ), (wMul : ℂ), (gSep : ℂ),
        (pieceLen : ℂ), (nA : ℂ), (nE : ℂ), (m : ℂ), (pass : ℂ), (k : ℂ), (a : ℂ)]) :
    SExpr.evalF cxDefs (F + 5) c (.app "geTableValue" args) =
      (tableValueSN bits N g gInv wExp wMul gSep pieceLen nA nE m pass k a : ℂ) := by
  rw [evalF_app_any cxDefs (F + 4) c _ _ _ _ table_lookup, hargs]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.cons_append, List.nil_append]
  let c' : Ctx := { c with vars := [("bits", (bits : ℂ)), ("N", (N : ℂ)), ("g", (g : ℂ)),
    ("gInv", (gInv : ℂ)), ("wExp", (wExp : ℂ)), ("wMul", (wMul : ℂ)), ("gSep", (gSep : ℂ)),
    ("pieceLen", (pieceLen : ℂ)), ("nA", (nA : ℂ)), ("nE", (nE : ℂ)),
    ("m", (m : ℂ)), ("pass", (pass : ℂ)), ("k", (k : ℂ)), ("a", (a : ℂ))] ++ c.vars }
  change SExpr.evalF cxDefs (F + 4) c' tableBody = _
  have hv (fuel : Nat) (name : String) (n : Nat) (hn : c'.lookupVar name = (n : ℂ)) :
      SExpr.evalF cxDefs fuel c' (.var name) = (n : ℂ) := valN_var _ _ _ _ _ hn
  have hpow (fuel : Nat) :
      SExpr.evalF cxDefs fuel c' (.pow (.lit 2) (.var "wExp")) = (2 ^ wExp : ℕ) :=
    valN_pow _ _ _ _ _ 2 wExp (evalF_lit_any _ _ _ _) (hv fuel "wExp" wExp rfl)
  have hs : SExpr.evalF cxDefs (F + 3) c' (.fdiv (.var "a") (.pow (.lit 2) (.var "wExp"))) =
      (a / 2 ^ wExp : ℕ) := valN_fdiv _ _ _ _ _ _ _ (hv _ "a" a rfl) (hpow _) (by positivity)
  have hfac (swap : Bool) (x y : Nat)
      (hx : c'.lookupVar (if swap then "gInv" else "g") = (x : ℂ))
      (hy : c'.lookupVar (if swap then "g" else "gInv") = (y : ℂ)) :
      SExpr.evalF cxDefs (F + 4) c' (.app "geFactor" (factorArgs swap)) =
        (factorSN N x y wExp nA nE m (a % 2 ^ wExp) : ℂ) := by
    apply factorS_value cxDefs HoareSuccessTables.cx_straddle_defs F c' _ N x y wExp nA nE m _
      hN hnE hoff
    have he : SExpr.evalF cxDefs (F + 3) c'
        (.mod (.var "a") (.pow (.lit 2) (.var "wExp"))) = (a % 2 ^ wExp : ℕ) :=
      valN_mod _ _ _ _ _ _ _ (valN_var _ _ _ _ _ rfl) (hpow _) (by positivity)
    simp only [factorArgs, List.map_cons, List.map_nil, he, evalF_var_any, hx, hy]
    simp [c', Ctx.lookupVar]
  have hf := hfac false g gInv rfl rfl
  have hi := hfac true gInv g rfl rfl
  have hsource : SExpr.evalF cxDefs (F + 4) c' (.app "geSourceWindow" sourceArgs) =
      (sourceWindowN bits gSep pieceLen wMul k (a / 2 ^ wExp) : ℂ) := by
    apply window_value (F + 1) c' _ bits gSep pieceLen wMul k _ hg hp
    change sourceArgs.map (SExpr.evalF cxDefs (F + 3) c') = _
    simp only [sourceArgs, List.map_cons, List.map_nil, hs]
    simp [SExpr.evalF, c', Ctx.lookupVar]
  unfold tableBody tableValueSN
  apply valN_mod _ _ _ _ _ _ _ ?_ (hv _ "N" N rfl) hN
  apply evalF_mul_nat _ _ _ _ _ _ _ ?_ hsource
  apply valN_iteCmp_eq _ _ _ _ _ _ _ pass 0 _ (hv _ "pass" pass rfl) (evalF_lit_any _ _ _ _)
  · intro h
    rw [ite_eq_left h]
    exact hf
  · intro h
    rw [ite_eq_right h]
    exact valN_sub _ _ _ _ _ _ _ (hv _ "N" N rfl) hi
      (Nat.le_of_lt (factorS_lt _ _ _ _ _ _ _ _ hN))

/-! ### The table and phase clauses -/

/-- CainXu's modular table clause, from the table's values -/
theorem clause_of_table (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Nat → Nat)
    (hT : ∀ i, c.lookupArr "T" i = (T i : ℂ)) (hN : 0 < v "N") (hg : 0 < v "gSep")
    (hp : 0 < v "pieceLen") (hnE : v "nA" + v "ehL" ≤ 2 * v "nA")
    (hoff : 2 ^ (2 * v "nA" - (v "nA" + v "ehL")) ≤ (v "N" - 1) / 2)
    (htab : ∀ m, m < v "numMults" → ∀ pass, pass < 2 → ∀ k, k < v "numWinMul" →
      ∀ a, a < v "tSize" → T (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a) =
        tableValueSN (v "bits") (v "N") (v "g") (v "gInv") (v "wExp") (v "wMul") (v "gSep")
          (v "pieceLen") (v "nA") (v "nA" + v "ehL") m pass k a) :
    SProp'.holds cxDefs (F + 6) c modularTableClauseNE := by
  simp only [modularTableClauseNE, SProp'.holds]
  rw [evalF_var_any, hv, toN_natCast]
  intro m hm
  simp only [evalF_lit_any, toN_natCast]
  intro pass hpass
  have hnwc : ((c.withVar "m" (m : ℂ)).withVar "pass" (pass : ℂ)).lookupVar "numWinMul" =
      (v "numWinMul" : ℂ) := by
    simpa only [lookupVar_withVar_ne _ "pass" "numWinMul" _ rfl,
      lookupVar_withVar_ne _ "m" "numWinMul" _ rfl] using! hv "numWinMul"
  rw [evalF_var_any, hnwc, toN_natCast]
  intro k hk
  have htsc : (((c.withVar "m" (m : ℂ)).withVar "pass" (pass : ℂ)).withVar "k"
      (k : ℂ)).lookupVar "tSize" = (v "tSize" : ℂ) := by
    simpa only [lookupVar_withVar_ne _ "k" "tSize" _ rfl,
      lookupVar_withVar_ne _ "pass" "tSize" _ rfl, lookupVar_withVar_ne _ "m" "tSize" _ rfl]
      using! hv "tSize"
  rw [evalF_var_any, htsc, toN_natCast]
  intro a ha
  set c' := (((c.withVar "m" (m : ℂ)).withVar "pass" (pass : ℂ)).withVar "k" (k : ℂ)).withVar "a"
    (a : ℂ) with hc'
  have hargs : tableArgsNE.map (SExpr.evalF cxDefs (F + 5) c') =
      [(v "bits" : ℂ), (v "N" : ℂ), (v "g" : ℂ), (v "gInv" : ℂ), (v "wExp" : ℂ),
        (v "wMul" : ℂ), (v "gSep" : ℂ), (v "pieceLen" : ℂ), (v "nA" : ℂ),
        ((v "nA" + v "ehL" : Nat) : ℂ), (m : ℂ), (pass : ℂ), (k : ℂ), (a : ℂ)] := by
    simp [tableArgsNE, evalF_var_any, evalF_add_any, c', lookupVar_withVar_ne,
      lookupVar_withVar_shadows, hv]
  have hentry : SExpr.evalF cxDefs (F + 6) c' entryExpr =
      (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a : Nat) := by
    simp only [entryExpr, evalF_add_any, evalF_mul_any, evalF_var_any, evalF_lit_any]
    simp [c', lookupVar_withVar_ne, lookupVar_withVar_shadows, hv]
  change toI (SExpr.evalF cxDefs (F + 6) c' (.idx "T" entryExpr)) =
    toI (SExpr.evalF cxDefs (F + 6) c' (.app "geTableValue" tableArgsNE))
  rw [table_value (F + 1) c' tableArgsNE (v "bits") (v "N") (v "g") (v "gInv") (v "wExp")
      (v "wMul") (v "gSep") (v "pieceLen") (v "nA") (v "nA" + v "ehL") m pass k a hN hg hp hnE
      hoff hargs,
    evalF_idx_any, valN_toN hentry,
    show c'.lookupArr "T" (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a) = (T _ : ℂ)
      from hT _, toI_natCast, toI_natCast]
  exact_mod_cast htab m hm pass hpass k hk a ha

/-- CainXu's phase-table clause, from the packed words -/
theorem clause_of_phase (F : Nat) (c : Ctx) (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ)) (hB : ∀ a, c.lookupArr "Tbar" a = (tb a : ℂ))
    (hphase : ∀ b, b < 2 * v "numMults" * v "numWinMul" → ∀ i, i < v "W" →
      ∀ lo, lo < 2 ^ ((v "wExp" + v "wMul") / 2) →
        tb ((b * v "tSize") * (v "W" * 2 ^ ((v "wExp" + v "wMul") / 2)) +
          i * 2 ^ ((v "wExp" + v "wMul") / 2) + lo) =
          phaseWordN ((v "wExp" + v "wMul") / 2)
            ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2)
            (fun a ↦ bitN (T (b * v "tSize" + a)) i) lo) :
    SProp'.holds cxDefs (F + 5) c phField := by
  have widthValue (f : Nat) (cx : Ctx) (hxe : cx.lookupVar "wExp" = (v "wExp" : ℂ))
      (hxm : cx.lookupVar "wMul" = (v "wMul" : ℂ)) :
      SExpr.evalF cxDefs f cx phWidth = ((v "wExp" + v "wMul" : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hxe) (valN_var _ _ _ _ _ hxm)
  have halfValue (cx : Ctx) (hxe : cx.lookupVar "wExp" = (v "wExp" : ℂ))
      (hxm : cx.lookupVar "wMul" = (v "wMul" : ℂ)) :
      SExpr.evalF cxDefs (F + 5) cx phHalf =
        ((2 ^ ((v "wExp" + v "wMul") / 2) : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (ResourceProof.halfLo_value_at (F + 4) cx phWidth (v "wExp" + v "wMul")
        (widthValue _ _ hxe hxm))
  intro b hb'
  rw [valN_toN (evalF_mul_nat _ _ _ _ _ (2 * v "numMults") (v "numWinMul")
    (evalF_mul_nat _ _ _ _ _ 2 (v "numMults") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv _)))
    (valN_var _ _ _ _ _ (hv _)))] at hb'
  let cb := c.withVar "b" (b : ℂ)
  intro i hi'
  rw [valN_toN (valN_var _ _ cb _ (v "W") (by
    simpa [cb, Ctx.withVar, Ctx.lookupVar] using! hv "W"))] at hi'
  let ci := cb.withVar "i" (i : ℂ)
  have hwei : ci.lookupVar "wExp" = (v "wExp" : ℂ) := by
    simpa [ci, cb, Ctx.withVar, Ctx.lookupVar] using! hv "wExp"
  have hwmi : ci.lookupVar "wMul" = (v "wMul" : ℂ) := by
    simpa [ci, cb, Ctx.withVar, Ctx.lookupVar] using! hv "wMul"
  intro lo hlo'
  rw [valN_toN (halfValue ci hwei hwmi)] at hlo'
  let cil := ci.withVar "lo" (lo : ℂ)
  have hweil : cil.lookupVar "wExp" = (v "wExp" : ℂ) := by
    simpa [cil, Ctx.withVar, Ctx.lookupVar] using! hwei
  have hwmil : cil.lookupVar "wMul" = (v "wMul" : ℂ) := by
    simpa [cil, Ctx.withVar, Ctx.lookupVar] using! hwmi
  have hWil : cil.lookupVar "W" = (v "W" : ℂ) := by
    simpa [cil, ci, cb, Ctx.withVar, Ctx.lookupVar] using! hv "W"
  have htil : cil.lookupVar "tSize" = (v "tSize" : ℂ) := by
    simpa [cil, ci, cb, Ctx.withVar, Ctx.lookupVar] using! hv "tSize"
  have hbil : cil.lookupVar "b" = (b : ℂ) := by
    simp [cil, ci, cb, Ctx.withVar, Ctx.lookupVar]
  have hiil : cil.lookupVar "i" = (i : ℂ) := by
    simp [cil, ci, Ctx.withVar, Ctx.lookupVar]
  have hlil : cil.lookupVar "lo" = (lo : ℂ) := by
    simp [cil, Ctx.withVar, Ctx.lookupVar]
  have offsetValue (f : Nat) :
      SExpr.evalF cxDefs f cil phOff = ((b * v "tSize" : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ b (v "tSize") (valN_var _ _ _ _ _ hbil) (valN_var _ _ _ _ _ htil)
  have hentry : SExpr.evalF cxDefs (F + 5) cil phOffset =
      (((b * v "tSize") * (v "W" * 2 ^ ((v "wExp" + v "wMul") / 2)) +
        i * 2 ^ ((v "wExp" + v "wMul") / 2) + lo : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ lo
      (evalF_add_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ (b * v "tSize") _ (offsetValue _)
          (evalF_mul_nat _ _ _ _ _ (v "W") _ (valN_var _ _ _ _ _ hWil)
            (halfValue cil hweil hwmil)))
        (evalF_mul_nat _ _ _ _ _ i _ (valN_var _ _ _ _ _ hiil) (halfValue cil hweil hwmil)))
      (valN_var _ _ _ _ _ hlil)
  have hread : SExpr.evalF cxDefs (F + 5) cil (.idx "Tbar" phOffset) =
      (tb ((b * v "tSize") * (v "W" * 2 ^ ((v "wExp" + v "wMul") / 2)) +
        i * 2 ^ ((v "wExp" + v "wMul") / 2) + lo) : ℂ) := by
    rw [evalF_idx_any, valN_toN hentry]
    exact hB _
  have hword := HoareModExpTables.phase_word_value (F + 1) cil phWidth phOff (.var "i")
    (.var "lo") (v "wExp" + v "wMul") (b * v "tSize") i lo T
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [phWidth, phOff, SExpr.appsOf])
    (widthValue _ _ hweil hwmil) (offsetValue _) (valN_var _ _ _ _ _ hiil)
    (valN_var _ _ _ _ _ hlil) (fun a ↦ hT a)
  exact holds_eq _ _ _ _ _ _ _ hread hword (hphase b hb' i hi' lo hlo')

/-! ### The whole `requires` -/

/-- the number of source pieces, as the source writes it -/
abbrev cxP (v : String → Nat) : Nat := (v "bits" + v "gSep" - 1) / v "gSep"

/-- CainXu's top `requires`, as numbers: one field per parsed conjunct, in source order -/
structure CxTopReq (v : String → Nat) (T tb : Nat → Nat) : Prop where
  wE : 0 < v "wExp"
  wM : 0 < v "wMul"
  nM : 0 < v "numMults"
  nW : 0 < v "numWinMul"
  nA0 : 0 < v "nA"
  cm : 0 < v "cm"
  cmb : v "cm" ≤ v "bits"
  pad : v "N" * 2 ^ v "cm" ≤ 2 ^ v "bits"
  budget : 4 ^ (v "ehB" + 1) * (2 * v "numMults" * v "numWinMul") ≤ 2 ^ v "cm"
  gS : 0 < v "gSep"
  pl2 : 2 < v "pieceLen"
  gpl : v "gSep" ≤ v "pieceLen"
  lg1 : 2 ^ v "lgPiece" ≤ v "pieceLen"
  lg2 : v "pieceLen" < 2 * 2 ^ v "lgPiece"
  odd : v "N" % 2 = 1
  Nbits : v "N" < 2 ^ v "bits"
  inv : v "N" * v "Ninv" % 2 ^ v "bits" = 1
  Ninv : v "Ninv" < 2 ^ v "bits"
  g1 : 1 < v "g"
  gN : v "g" < v "N"
  gi0 : 0 < v "gInv"
  giN : v "gInv" < v "N"
  ginv : v "g" * v "gInv" % v "N" = 1
  ts : v "tSize" = 2 ^ (v "wExp" + v "wMul")
  W0 : 0 < v "W"
  NW : v "N" < 2 ^ v "W"
  tbound : ∀ j, j < 2 * v "numMults" * v "numWinMul" * v "tSize" → T j < 2 ^ v "W"
  table : ∀ m, m < v "numMults" → ∀ pass, pass < 2 → ∀ k, k < v "numWinMul" →
    ∀ a, a < v "tSize" → T (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a) =
      tableValueSN (v "bits") (v "N") (v "g") (v "gInv") (v "wExp") (v "wMul") (v "gSep")
        (v "pieceLen") (v "nA") (v "nA" + v "ehL") m pass k a
  phase : ∀ b, b < 2 * v "numMults" * v "numWinMul" → ∀ i, i < v "W" →
    ∀ lo, lo < 2 ^ ((v "wExp" + v "wMul") / 2) →
      tb ((b * v "tSize") * (v "W" * 2 ^ ((v "wExp" + v "wMul") / 2)) +
        i * 2 ^ ((v "wExp" + v "wMul") / 2) + lo) =
        phaseWordN ((v "wExp" + v "wMul") / 2)
          ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2)
          (fun a ↦ bitN (T (b * v "tSize" + a)) i) lo
  WP : v "W" ≤ cxP v * v "gSep"
  cover : cxP v * v "pieceLen" ≤ v "numWinMul" * v "wMul"
  nwr : v "numWinMul" * v "wMul" ≤ ResourceProof.regWidthN (v "bits") (v "gSep") (v "pieceLen")
  fit : 2 ^ (v "wExp" + v "wMul" + 1) - 1 ≤
    ResourceProof.regWidthN (v "bits") (v "gSep") (v "pieceLen")
  nWc : v "numWinMul" = (cxP v * v "pieceLen" + v "wMul" - 1) / v "wMul"
  recS : v "recSlots" = ResourceProof.measLaChainN (v "wExp") (v "wMul") (v "W") (v "numMults")
    (v "numWinMul") + v "nA" + v "ehL" + ResourceProof.regWidthN (v "bits") (v "gSep")
      (v "pieceLen")
  fitR : v "ctrlWire" + 1 + v "recSlots" ≤ v "dim"
  ehL : 1 ≤ v "ehL"
  ehM : 2 ≤ v "ehM"
  ehD : v "ehD" < 2 ^ v "ehM"
  nA5 : 5 ≤ v "nA"
  ehA : 0 < v "ehA"
  ehR0 : 0 < v "ehR0"
  ehR0M : v "ehR0" ≤ 2 ^ v "ehM"
  nAeq : v "nA" = v "ehL" + v "ehM"
  nMc : v "numMults" = (v "nA" + v "ehL" + v "wExp" - 1) / v "wExp"
  guard : ∀ t, t < 2 ^ v "nA" + v "ehD" * (2 ^ v "ehL" - 1) → t = 0 ∨ v "g" ^ t % v "N" ≠ 1
  factors : ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ v "N" = p * q ∧
    2 * (v "ehD" + 2 ^ v "ehM" + 1) = p + q
  pw : v "pBase" + ResourceProof.regWidthN (v "bits") (v "gSep") (v "pieceLen") ≤ v "wBase"
  wa : v "wBase" + ResourceProof.regWidthN (v "bits") (v "gSep") (v "pieceLen") ≤ v "ancZone"
  az : v "ancZone" + ResourceProof.regWidthN (v "bits") (v "gSep") (v "pieceLen") ≤
    v "addrZone"
  zs : v "addrZone" + v "numWinMul" * ResourceProof.zoneStrideN (v "wExp") (v "wMul") ≤
    v "accBase"
  sa : v "accBase" + v "bits" ≤ v "addBase"
  ax : v "addBase" + v "bits" + 1 ≤ v "expWire"
  xr : v "expWire" + v "numMults" * v "wExp" ≤ v "recBase"
  rc : v "recBase" + v "numMults" * v "wExp" ≤ v "ctrlWire"
  cd : v "ctrlWire" < v "dim"
  gb : v "gSep" = v "bits"
  pb : v "pieceLen" = v "bits"

/-- CainXu's parsed top `requires`, from its numbers: the production decoders read backwards -/
theorem cx_requires_of_req (F : Nat) (c : Ctx) (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (R : CxTopReq v T tb) :
    SProp'.holds cxDefs (F + 6) c cxTopReq.requires := by
  have x (fu : Nat) (s : String) := valN_var cxDefs fu c s (v s) (hv s)
  have p2 (fu : Nat) (s : String) :=
    valN_pow cxDefs fu c (.lit 2) (.var s) 2 (v s) (evalF_lit_any _ _ _ _) (x fu s)
  have hN0 : 0 < v "N" := by have := R.g1; have := R.gN; omega
  have hbs : 1 ≤ v "bits" + v "gSep" := by have := R.gS; omega
  have pc := ResourceProof.pieceCount_value_at (F + 4) c (.var "bits") (.var "gSep") _ _
    (x _ "bits") (x _ "gSep") hbs
  have pc5 := ResourceProof.pieceCount_value_at (F + 3) c (.var "bits") (.var "gSep") _ _
    (x _ "bits") (x _ "gSep") hbs
  have rwv := ResourceProof.regWidth_value_at (F + 3) c (.var "bits") (.var "gSep")
    (.var "pieceLen") _ _ _ (x _ _) (x _ _) (x _ _) hbs
  have ms := ResourceProof.measLaChain_value_at (F + 1) c (.var "wExp") (.var "wMul") (.var "W")
    (.var "numMults") (.var "numWinMul") _ _ _ _ _ (x _ _) (x _ _) (x _ _) (x _ _) (x _ _)
  have zs := HoareIQFTAdmission.stride_value (F + 3) c _ _ (hv "wExp") (hv "wMul")
  have nwc := GEWordContract.ceilDiv_value cxDefs rfl (F + 5) c _ (.var "wMul") _ (v "wMul")
    (evalF_mul_nat _ _ _ _ _ _ _ pc5 (x _ "pieceLen")) (x _ "wMul") R.wM
  have nmc := GEWordContract.ceilDiv_value cxDefs rfl (F + 5) c _ (.var "wExp")
    (v "nA" + v "ehL") (v "wExp") (evalF_add_nat _ _ _ _ _ _ _ (x _ "nA") (x _ "ehL")) (x _ "wExp")
    R.wE
  obtain ⟨fp, fq, fpp, fqq, -, fN, fs⟩ := R.factors
  obtain ⟨-, -, -, -, hoffN⟩ :=
    FormalRV.Shor.EkeraHastad.OffsetReduction.offset_of_factor_sum
        fp fq (v "ehD") (v "ehM") (v "N") fpp fqq fN R.odd fs
  have table := clause_of_table F c v hv T hT hN0 R.gS (by have := R.pl2; omega)
    (by have := R.nAeq; omega)
    (by rw [show 2 * v "nA" - (v "nA" + v "ehL") = v "ehM" by have := R.nAeq; omega]
        exact hoffN) R.table
  have phase := clause_of_phase (F + 1) c v T tb hv hT hB R.phase
  have guard := GERunway.clause_of_period_guard cxDefs (F + 6) c (v "nA") (v "ehD") (v "ehL")
    (v "g") (v "N") (hv _) (hv _) (hv _) (hv _) (hv _) hN0 R.guard
  have tbound := clause_of_tboundD cxDefs (F + 6) c v hv T hT R.tbound
  have hfields := fields_of_factorizationD cxDefs HoareSuccessConditions.cx_offset_defs (F + 4)
    (v "ehD") (v "ehM") (v "N") c (hv _) (hv _) (hv _) R.factors
  simp only [factorFieldsO, List.foldr, SProp'.holds] at hfields
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hfields
  have lit0 := evalF_lit_any cxDefs (F + 6) c
  unfold cxTopReq
  simp only [SProp'.holds]
  refine ⟨holds_lt _ _ _ _ _ _ _ (lit0 _) (x _ "wExp") R.wE,
    holds_lt _ _ _ _ _ _ _ (lit0 _) (x _ "wMul") R.wM,
    holds_lt _ _ _ _ _ _ _ (lit0 _) (x _ "numMults") R.nM,
    holds_lt _ _ _ _ _ _ _ (lit0 _) (x _ "numWinMul") R.nW,
    holds_lt _ _ _ _ _ _ _ (lit0 _) (x _ "nA") R.nA0,
    holds_lt _ _ _ _ _ _ _ (lit0 _) (x _ "cm") R.cm,
    holds_le _ _ _ _ _ _ _ (x _ "cm") (x _ "bits") R.cmb,
    holds_le _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x _ "N") (p2 _ "cm")) (p2 _ "bits") R.pad,
    holds_le _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _
        (valN_pow _ _ _ _ _ 4 _ (lit0 _) (evalF_add_nat _ _ _ _ _ _ _ (x _ "ehB") (lit0 _)))
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (lit0 _) (x _ "numMults"))
          (x _ "numWinMul")))
      (p2 _ "cm") R.budget,
    holds_lt _ _ _ _ _ _ _ (lit0 _) (x _ "gSep") R.gS,
    holds_lt _ _ _ _ _ _ _ (lit0 _) (x _ "pieceLen") R.pl2,
    holds_le _ _ _ _ _ _ _ (x _ "gSep") (x _ "pieceLen") R.gpl,
    holds_le _ _ _ _ _ _ _ (p2 _ "lgPiece") (x _ "pieceLen") R.lg1,
    holds_lt _ _ _ _ _ _ _ (x _ "pieceLen")
      (evalF_mul_nat _ _ _ _ _ 2 _ (lit0 _) (p2 _ "lgPiece")) R.lg2,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ 2 (x _ "N") (lit0 _) (by decide)) (lit0 _)
      R.odd,
    holds_lt _ _ _ _ _ _ _ (x _ "N") (p2 _ "bits") R.Nbits,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x _ "N") (x _ "Ninv"))
      (p2 _ "bits") (Nat.two_pow_pos _)) (lit0 _) R.inv,
    holds_lt _ _ _ _ _ _ _ (x _ "Ninv") (p2 _ "bits") R.Ninv,
    holds_lt _ _ _ _ _ _ _ (lit0 _) (x _ "g") R.g1,
    holds_lt _ _ _ _ _ _ _ (x _ "g") (x _ "N") R.gN,
    holds_lt _ _ _ _ _ _ _ (lit0 _) (x _ "gInv") R.gi0,
    holds_lt _ _ _ _ _ _ _ (x _ "gInv") (x _ "N") R.giN,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x _ "g") (x _ "gInv"))
      (x _ "N") hN0) (lit0 _) R.ginv,
    holds_eq _ _ _ _ _ _ _ (x _ "tSize")
      (valN_pow _ _ _ _ _ 2 _ (lit0 _) (evalF_add_nat _ _ _ _ _ _ _ (x _ "wExp") (x _ "wMul"))) R.ts,
    holds_lt _ _ _ _ _ _ _ (lit0 _) (x _ "W") R.W0,
    holds_lt _ _ _ _ _ _ _ (x _ "N") (p2 _ "W") R.NW,
    tbound, table, phase,
    holds_le _ _ _ _ _ _ _ (x _ "W") (evalF_mul_nat _ _ _ _ _ _ _ pc (x _ "gSep")) R.WP,
    holds_ge _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x _ "numWinMul") (x _ "wMul"))
      (evalF_mul_nat _ _ _ _ _ _ _ pc (x _ "pieceLen")) R.cover,
    holds_le _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x _ "numWinMul") (x _ "wMul")) rwv R.nwr,
    holds_le _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 _ (lit0 _) (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (x _ "wExp") (x _ "wMul")) (lit0 _)))
      (lit0 _) Nat.one_le_two_pow) rwv R.fit,
    holds_eq _ _ _ _ _ _ _ (x _ "numWinMul") nwc R.nWc,
    holds_eq _ _ _ _ _ _ _ (x _ "recSlots")
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ ms (x _ "nA"))
        (x _ "ehL")) rwv) R.recS,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "ctrlWire") (lit0 _)) (x _ "recSlots")) (x _ "dim") R.fitR,
    holds_le _ _ _ _ _ _ _ (lit0 _) (x _ "ehL") R.ehL,
    holds_le _ _ _ _ _ _ _ (lit0 _) (x _ "ehM") R.ehM,
    holds_lt _ _ _ _ _ _ _ (x _ "ehD") (p2 _ "ehM") R.ehD,
    holds_le _ _ _ _ _ _ _ (lit0 _) (x _ "nA") R.nA5,
    holds_lt _ _ _ _ _ _ _ (lit0 _) (x _ "ehA") R.ehA,
    holds_lt _ _ _ _ _ _ _ (lit0 _) (x _ "ehR0") R.ehR0,
    holds_le _ _ _ _ _ _ _ (x _ "ehR0") (p2 _ "ehM") R.ehR0M,
    holds_eq _ _ _ _ _ _ _ (x _ "nA") (evalF_add_nat _ _ _ _ _ _ _ (x _ "ehL") (x _ "ehM")) R.nAeq,
    holds_eq _ _ _ _ _ _ _ (x _ "numMults") nmc R.nMc,
    guard, h1, h2, h3, h4, h5, h6, h7,
    ⟨holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "pBase") rwv) (x _ "wBase") R.pw,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "wBase") rwv) (x _ "ancZone") R.wa,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "ancZone") rwv) (x _ "addrZone") R.az,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "addrZone")
        (evalF_mul_nat _ _ _ _ _ _ _ (x _ "numWinMul") zs)) (x _ "accBase") R.zs,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "accBase") (x _ "bits"))
        (x _ "addBase") R.sa,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (x _ "addBase") (x _ "bits")) (lit0 _)) (x _ "expWire") R.ax,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "expWire")
        (evalF_mul_nat _ _ _ _ _ _ _ (x _ "numMults") (x _ "wExp"))) (x _ "recBase") R.xr,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "recBase")
        (evalF_mul_nat _ _ _ _ _ _ _ (x _ "numMults") (x _ "wExp"))) (x _ "ctrlWire") R.rc,
      holds_lt _ _ _ _ _ _ _ (x _ "ctrlWire") (x _ "dim") R.cd⟩,
    holds_eq _ _ _ _ _ _ _ (x _ "gSep") (x _ "bits") R.gb,
    holds_eq _ _ _ _ _ _ _ (x _ "pieceLen") (x _ "bits") R.pb⟩

end FormalRV.Audit.CainXu2026.RequiresExact
