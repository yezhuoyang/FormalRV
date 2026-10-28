import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReq

/-!
# The runway top `requires`, encoded

`rw_req_of_requires` reads every premise of the runway top row off the parsed `requires`, losing only
three conjuncts (`0 < gInv`, `gInv < N`, `N < 2^W`) that the top proof never uses. This module proves
the converse, `rw_requires_of_req`: with those three, the parsed `requires` follows from the numbers
alone. It encodes each clause from its values: the table clauses (`clause_of_table`), the phase-table
clause (`clause_of_phase`), the period guard (`clause_of_period_guard`), and the factor clauses from a
factorisation into two distinct primes (`fields_of_factorization`, `fields_of_factorizationO`).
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
open FormalRV.Audit.GidneyEkera2021.HoareSuccessRequires (factorN factorExpr factor_value
  factorFields primeClause periodClause)

open GEFullStatePilot (newDefs newTop new_ceilDiv_lookup new_pieceCount_lookup new_regWidth_lookup
  new_outWidth_lookup)

/-! ### The table clauses -/

/-- the table clause at the widths named `gS` and `LS`, from the table's values -/
theorem clause_of_table_at (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Nat → Nat)
    (hT : ∀ i, c.lookupArr "T" i = (T i : ℂ)) (gS LS : String)
    (hgS : ∀ x ∈ ["m", "pass", "k", "a"], (x == gS) = false)
    (hLS : ∀ x ∈ ["m", "pass", "k", "a"], (x == LS) = false) (hN : 0 < v "N")
    (hb : 0 < v "bits") (hg : 0 < v gS)
    (hnE : v "nA" + v "ehL" ≤ 2 * v "nA")
    (hoff : 2 ^ (2 * v "nA" - (v "nA" + v "ehL")) ≤ (v "N" - 1) / 2)
    (htab : ∀ m, m < v "numMults" → ∀ pass, pass < 2 → ∀ k, k < v "numWinMul" →
      ∀ a, a < v "tSize" → T (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a) =
        tableRwN ((v "bits" + v gS - 1) / v gS) (v "N") (v "g") (v "gInv") (v "wExp")
          (v "wMul") (v gS) (v LS) (v "nA") (v "nA" + v "ehL") m pass k a) :
    SProp'.holds newDefs (F + 6) c (modularTableClauseAt gS LS) := by
  simp only [modularTableClauseAt, SProp'.holds]
  rw [evalF_var_any, hv, toN_natCast]
  intro m hm
  simp only [evalF_lit_any, toN_natCast]
  intro pass hpass
  have hnwc : ((c.withVar "m" (m : ℂ)).withVar "pass" (pass : ℂ)).lookupVar "numWinMul" =
      (v "numWinMul" : ℂ) := by
    simpa only [lookupVar_withVar_ne _ "pass" "numWinMul" _ rfl,
      lookupVar_withVar_ne _ "m" "numWinMul" _ rfl] using hv "numWinMul"
  rw [evalF_var_any, hnwc, toN_natCast]
  intro k hk
  have htsc : (((c.withVar "m" (m : ℂ)).withVar "pass" (pass : ℂ)).withVar "k"
      (k : ℂ)).lookupVar "tSize" = (v "tSize" : ℂ) := by
    simpa only [lookupVar_withVar_ne _ "k" "tSize" _ rfl,
      lookupVar_withVar_ne _ "pass" "tSize" _ rfl, lookupVar_withVar_ne _ "m" "tSize" _ rfl]
      using hv "tSize"
  rw [evalF_var_any, htsc, toN_natCast]
  intro a ha
  set c' := (((c.withVar "m" (m : ℂ)).withVar "pass" (pass : ℂ)).withVar "k" (k : ℂ)).withVar "a"
    (a : ℂ) with hc'
  have hvar : ∀ s, (∀ x ∈ ["m", "pass", "k", "a"], (x == s) = false) →
      c'.lookupVar s = (v s : ℂ) := fun s hs ↦ by
    rw [hc', lookupVar_withVar_ne _ _ _ _ (hs "a" (by simp)),
      lookupVar_withVar_ne _ _ _ _ (hs "k" (by simp)),
      lookupVar_withVar_ne _ _ _ _ (hs "pass" (by simp)),
      lookupVar_withVar_ne _ _ _ _ (hs "m" (by simp))]
    exact hv s
  have hargs : (tableArgsAt gS LS).map (SExpr.evalF newDefs (F + 5) c') =
      [(v "bits" : ℂ), (v "N" : ℂ), (v "g" : ℂ), (v "gInv" : ℂ), (v "wExp" : ℂ),
        (v "wMul" : ℂ), (v gS : ℂ), (v LS : ℂ), (v "nA" : ℂ),
        ((v "nA" + v "ehL" : Nat) : ℂ), (m : ℂ), (pass : ℂ), (k : ℂ), (a : ℂ)] := by
    simp only [tableArgsAt, List.map, evalF_var_any, evalF_add_any, hvar gS hgS, hvar LS hLS,
      hvar "bits" (by decide), hvar "N" (by decide), hvar "g" (by decide),
      hvar "gInv" (by decide), hvar "wExp" (by decide), hvar "wMul" (by decide),
      hvar "nA" (by decide), hvar "ehL" (by decide), Nat.cast_add]
    simp [c', lookupVar_withVar_ne, lookupVar_withVar_shadows]
  have hentry : SExpr.evalF newDefs (F + 6) c' entryExpr =
      (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a : Nat) := by
    simp only [entryExpr, evalF_add_any, evalF_mul_any, evalF_var_any, evalF_lit_any]
    simp [c', lookupVar_withVar_ne, lookupVar_withVar_shadows, hv]
  change toI (SExpr.evalF newDefs (F + 6) c' (.idx "T" entryExpr)) =
    toI (SExpr.evalF newDefs (F + 6) c' (.app "geTableValue" (tableArgsAt gS LS)))
  rw [tableRw_value F c' (tableArgsAt gS LS) (v "bits") (v "N") (v "g") (v "gInv") (v "wExp")
      (v "wMul") (v gS) (v LS) (v "nA") (v "nA" + v "ehL") m pass k a hN hb hg hnE hoff hargs,
    evalF_idx_any, valN_toN hentry,
    show c'.lookupArr "T" (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a) = (T _ : ℂ)
      from hT _, toI_natCast, toI_natCast]
  exact_mod_cast htab m hm pass hpass k hk a ha

/-- the table clause, from the table's values -/
theorem clause_of_table (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Nat → Nat)
    (hT : ∀ i, c.lookupArr "T" i = (T i : ℂ)) (hN : 0 < v "N")
    (hb : 0 < v "bits") (hg : 0 < v "gSep")
    (hnE : v "nA" + v "ehL" ≤ 2 * v "nA")
    (hoff : 2 ^ (2 * v "nA" - (v "nA" + v "ehL")) ≤ (v "N" - 1) / 2)
    (htab : ∀ m, m < v "numMults" → ∀ pass, pass < 2 → ∀ k, k < v "numWinMul" →
      ∀ a, a < v "tSize" → T (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a) =
        tableRwN ((v "bits" + v "gSep" - 1) / v "gSep") (v "N") (v "g") (v "gInv") (v "wExp")
          (v "wMul") (v "gSep") (v "pieceLen") (v "nA") (v "nA" + v "ehL") m pass k a) :
    SProp'.holds newDefs (F + 6) c modularTableClauseNE :=
  clause_of_table_at F c v hv T hT "gSep" "pieceLen" (by decide) (by decide) hN hb hg hnE hoff htab

/-- the table word bound, as its clause -/
theorem clause_of_tbound (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Nat → Nat)
    (hT : ∀ i, c.lookupArr "T" i = (T i : ℂ))
    (hb : ∀ j, j < 2 * v "numMults" * v "numWinMul" * v "tSize" → T j < 2 ^ v "W") :
    SProp'.holds newDefs F c (.allLt "a"
      (.mul (.mul (.mul (.lit 2) (.var "numMults")) (.var "numWinMul")) (.var "tSize"))
      (.cmp .lt (.idx "T" (.var "a")) (.pow (.lit 2) (.var "W")))) := by
  have varValue (s : String) := valN_var newDefs F c s (v s) (hv s)
  have hbound := evalF_mul_nat newDefs F c _ _ _ (v "tSize")
    (evalF_mul_nat _ _ _ _ _ _ (v "numWinMul")
      (evalF_mul_nat _ _ _ _ _ 2 (v "numMults") (evalF_lit_any _ _ _ _) (varValue "numMults"))
      (varValue "numWinMul")) (varValue "tSize")
  change ∀ a < toN (SExpr.evalF newDefs F c _),
    SProp'.holds newDefs F (c.withVar "a" (a : ℂ)) _
  rw [valN_toN hbound]
  intro j hj
  let cj := c.withVar "a" (j : ℂ)
  have hread : SExpr.evalF newDefs F cj (.idx "T" (.var "a")) = (T j : ℂ) := by
    rw [evalF_idx_any, evalF_var_any]
    have ha : cj.lookupVar "a" = (j : ℂ) := by simp [cj, Ctx.withVar, Ctx.lookupVar]
    rw [ha, toN_natCast]
    exact hT j
  have hW : cj.lookupVar "W" = (v "W" : ℂ) := by
    simpa [cj, Ctx.withVar, Ctx.lookupVar] using hv "W"
  exact holds_lt _ _ _ _ _ _ _ hread
    (valN_pow _ _ _ _ _ 2 (v "W") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hW)) (hb j hj)

/-! ### The phase-table clause -/

/-- the phase-table clause, from the packed words -/
theorem clause_of_phase (F we wm W mults count ts : Nat) (c : Ctx) (T tb : Nat → Nat)
    (hwe : c.lookupVar "wExp" = (we : ℂ)) (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hW : c.lookupVar "W" = (W : ℂ)) (hm : c.lookupVar "numMults" = (mults : ℂ))
    (hc : c.lookupVar "numWinMul" = (count : ℂ)) (ht : c.lookupVar "tSize" = (ts : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ)) (hTB : ∀ a, c.lookupArr "Tbar" a = (tb a : ℂ))
    (hphase : ∀ b, b < 2 * mults * count → ∀ i, i < W →
      ∀ lo, lo < 2 ^ ((we + wm) / 2) →
        tb ((b * ts) * (W * 2 ^ ((we + wm) / 2)) + i * 2 ^ ((we + wm) / 2) + lo) =
          HoarePhaseTablePacking.phaseWordN ((we + wm) / 2)
            ((we + wm) - (we + wm) / 2) (fun a ↦ bitN (T (b * ts + a)) i) lo) :
    SProp'.holds ResourceProof.geDefs (F + 5) c phField := by
  have widthValue (f : Nat) (cx : Ctx) (hxe : cx.lookupVar "wExp" = (we : ℂ))
      (hxm : cx.lookupVar "wMul" = (wm : ℂ)) :
      SExpr.evalF ResourceProof.geDefs f cx phWidth = ((we + wm : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ we wm (valN_var _ _ _ _ _ hxe) (valN_var _ _ _ _ _ hxm)
  have halfValue (cx : Ctx) (hxe : cx.lookupVar "wExp" = (we : ℂ))
      (hxm : cx.lookupVar "wMul" = (wm : ℂ)) :
      SExpr.evalF ResourceProof.geDefs (F + 5) cx phHalf =
        ((2 ^ ((we + wm) / 2) : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (ResourceProof.halfLo_value (F + 4) cx phWidth (we + wm)
        (widthValue _ _ hxe hxm))
  intro b hb'
  rw [valN_toN (evalF_mul_nat _ _ _ _ _ (2 * mults) count
    (evalF_mul_nat _ _ _ _ _ 2 mults (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hm))
    (valN_var _ _ _ _ _ hc))] at hb'
  let cb := c.withVar "b" (b : ℂ)
  intro i hi'
  rw [valN_toN (valN_var _ _ cb _ W (by
    simpa [cb, Ctx.withVar, Ctx.lookupVar] using hW))] at hi'
  let ci := cb.withVar "i" (i : ℂ)
  have hwei : ci.lookupVar "wExp" = (we : ℂ) := by
    simpa [ci, cb, Ctx.withVar, Ctx.lookupVar] using hwe
  have hwmi : ci.lookupVar "wMul" = (wm : ℂ) := by
    simpa [ci, cb, Ctx.withVar, Ctx.lookupVar] using hwm
  intro lo hlo'
  rw [valN_toN (halfValue ci hwei hwmi)] at hlo'
  let cil := ci.withVar "lo" (lo : ℂ)
  have hweil : cil.lookupVar "wExp" = (we : ℂ) := by
    simpa [cil, Ctx.withVar, Ctx.lookupVar] using hwei
  have hwmil : cil.lookupVar "wMul" = (wm : ℂ) := by
    simpa [cil, Ctx.withVar, Ctx.lookupVar] using hwmi
  have hWil : cil.lookupVar "W" = (W : ℂ) := by
    simpa [cil, ci, cb, Ctx.withVar, Ctx.lookupVar] using hW
  have htil : cil.lookupVar "tSize" = (ts : ℂ) := by
    simpa [cil, ci, cb, Ctx.withVar, Ctx.lookupVar] using ht
  have hbil : cil.lookupVar "b" = (b : ℂ) := by
    simp [cil, ci, cb, Ctx.withVar, Ctx.lookupVar]
  have hiil : cil.lookupVar "i" = (i : ℂ) := by
    simp [cil, ci, Ctx.withVar, Ctx.lookupVar]
  have hlil : cil.lookupVar "lo" = (lo : ℂ) := by
    simp [cil, Ctx.withVar, Ctx.lookupVar]
  have offsetValue (f : Nat) :
      SExpr.evalF ResourceProof.geDefs f cil phOff = ((b * ts : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ b ts (valN_var _ _ _ _ _ hbil) (valN_var _ _ _ _ _ htil)
  have hentry : SExpr.evalF ResourceProof.geDefs (F + 5) cil phOffset =
      (((b * ts) * (W * 2 ^ ((we + wm) / 2)) + i * 2 ^ ((we + wm) / 2) + lo : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ lo
      (evalF_add_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ (b * ts) _ (offsetValue _)
          (evalF_mul_nat _ _ _ _ _ W _ (valN_var _ _ _ _ _ hWil)
            (halfValue cil hweil hwmil)))
        (evalF_mul_nat _ _ _ _ _ i _ (valN_var _ _ _ _ _ hiil) (halfValue cil hweil hwmil)))
      (valN_var _ _ _ _ _ hlil)
  have hread : SExpr.evalF ResourceProof.geDefs (F + 5) cil (.idx "Tbar" phOffset) =
      (tb ((b * ts) * (W * 2 ^ ((we + wm) / 2)) + i * 2 ^ ((we + wm) / 2) + lo) : ℂ) := by
    rw [evalF_idx_any, valN_toN hentry]
    exact hTB _
  have hword := HoarePhaseTableSource.word_value (F + 1) cil phWidth phOff (.var "i") (.var "lo")
    (we + wm) (b * ts) i lo T (widthValue _ _ hweil hwmil) (offsetValue _)
    (valN_var _ _ _ _ _ hiil) (valN_var _ _ _ _ _ hlil) (fun a _ ↦ hT _)
  exact holds_eq _ _ _ _ _ _ _ hread hword (hphase b hb' i hi' lo hlo')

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
    valN_var _ _ _ _ _ (by simpa [ct, Ctx.withVar, Ctx.lookupVar] using hg)
  have nv : SExpr.evalF de fuel ct (.var "N") = (N : ℂ) :=
    valN_var _ _ _ _ _ (by simpa [ct, Ctx.withVar, Ctx.lookupVar] using hn)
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

/-- a prime's authored divisor test -/
theorem clause_of_prime (F : Nat) (high : Bool) (d N : Nat) (c : Ctx)
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hN : c.lookupVar "N" = (N : ℂ))
    (hdisc : 4 * N ≤ d * d) (hp : (factorN high d N).Prime) :
    SProp'.holds ResourceProof.geDefs (F + 1) c (primeClause (factorExpr high)) := by
  change ∀ a < toN (SExpr.evalF ResourceProof.geDefs (F + 1) c (factorExpr high)), _
  rw [factor_value F high d N c hD hN hdisc, toN_natCast]
  intro a ha
  let ca := c.withVar "a" (a : ℂ)
  have hda : ca.lookupVar "ehD" = (d : ℂ) := by
    simpa [ca, Ctx.withVar, Ctx.lookupVar] using hD
  have hna : ca.lookupVar "N" = (N : ℂ) := by
    simpa [ca, Ctx.withVar, Ctx.lookupVar] using hN
  have haV : SExpr.evalF ResourceProof.geDefs (F + 1) ca (.var "a") = (a : ℂ) := by
    simp [ca, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  by_cases h2 : a < 2
  · exact Or.inl (holds_lt _ _ _ _ _ _ _ haV (evalF_lit_any _ _ _ _) h2)
  · refine Or.inr (holds_ne _ _ _ _ _ _ 0
      (valN_mod _ _ _ _ _ _ _ (factor_value F high d N ca hda hna hdisc) haV (by omega))
      (evalF_lit_any _ _ _ _) ?_)
    intro h0
    rcases hp.eq_one_or_self_of_dvd a (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

/-- the factor clauses, from a factorisation into two distinct primes -/
theorem fields_of_factorization (F : Nat) (d N : Nat) (c : Ctx)
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hN : c.lookupVar "N" = (N : ℂ))
    (h : ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ N = p * q ∧ d = p + q) :
    SProp'.holds ResourceProof.geDefs (F + 1) c factorFields := by
  obtain ⟨p, q, hp, hq, hne, hNpq, hd⟩ := h
  wlog hlt : p < q generalizing p q
  · exact this q p hq hp (Ne.symm hne) (by rw [hNpq]; ring) (by omega) (by omega)
  have hdisc : 4 * N ≤ d * d := by
    subst hNpq hd
    nlinarith
  obtain ⟨hlo, hhi⟩ := factorN_of_primes p q hlt
  rw [← hNpq, ← hd] at hlo hhi
  have dv := valN_var ResourceProof.geDefs (F + 1) c "ehD" d hD
  have nv := valN_var ResourceProof.geDefs (F + 1) c "N" N hN
  have pv := factor_value F false d N c hD hN hdisc
  have qv := factor_value F true d N c hD hN hdisc
  rw [hlo] at pv
  rw [hhi] at qv
  have hp2 := hp.two_le
  simp only [factorFields, List.foldr, SProp'.holds]
  refine ⟨holds_le _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ 4 N (evalF_lit_any _ _ _ _) nv)
      (evalF_mul_nat _ _ _ _ _ d d dv dv) hdisc,
    holds_eq _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ qv qv) nv)
      (evalF_mul_nat _ _ _ _ _ _ _ dv qv) (by subst hNpq hd; ring),
    holds_eq _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ pv pv) nv)
      (evalF_mul_nat _ _ _ _ _ _ _ dv pv) (by subst hNpq hd; ring),
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) pv (by omega),
    holds_lt _ _ _ _ _ _ _ pv qv hlt,
    clause_of_prime F false d N c hD hN hdisc (by rw [hlo]; exact hp),
    clause_of_prime F true d N c hD hN hdisc (by rw [hhi]; exact hq), trivial⟩

/-- a prime's authored divisor test, on the offset reduction's factor sum -/
theorem clause_of_primeO (F : Nat) (high : Bool) (d m N : Nat) (c : Ctx)
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hM : c.lookupVar "ehM" = (m : ℂ))
    (hN : c.lookupVar "N" = (N : ℂ))
    (hdisc : 4 * N ≤ (2 * (d + 2 ^ m + 1)) * (2 * (d + 2 ^ m + 1)))
    (hp : (factorN high (2 * (d + 2 ^ m + 1)) N).Prime) :
    SProp'.holds newDefs (F + 2) c (primeClause (factorExprO high)) := by
  change ∀ a < toN (SExpr.evalF newDefs (F + 2) c (factorExprO high)), _
  rw [factor_valueO F high d m N c hD hM hN hdisc, toN_natCast]
  intro a ha
  let ca := c.withVar "a" (a : ℂ)
  have hda : ca.lookupVar "ehD" = (d : ℂ) := by
    simpa [ca, Ctx.withVar, Ctx.lookupVar] using hD
  have hma : ca.lookupVar "ehM" = (m : ℂ) := by
    simpa [ca, Ctx.withVar, Ctx.lookupVar] using hM
  have hna : ca.lookupVar "N" = (N : ℂ) := by
    simpa [ca, Ctx.withVar, Ctx.lookupVar] using hN
  have haV : SExpr.evalF newDefs (F + 2) ca (.var "a") = (a : ℂ) := by
    simp [ca, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  by_cases h2 : a < 2
  · exact Or.inl (holds_lt _ _ _ _ _ _ _ haV (evalF_lit_any _ _ _ _) h2)
  · refine Or.inr (holds_ne _ _ _ _ _ _ 0
      (valN_mod _ _ _ _ _ _ _ (factor_valueO F high d m N ca hda hma hna hdisc) haV (by omega))
      (evalF_lit_any _ _ _ _) ?_)
    intro h0
    rcases hp.eq_one_or_self_of_dvd a (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

/-- the offset reduction's factor clauses, from a factorisation into two distinct primes with
`p + q = 2(d + 2^m + 1)` -/
theorem fields_of_factorizationO (F : Nat) (d m N : Nat) (c : Ctx)
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hM : c.lookupVar "ehM" = (m : ℂ))
    (hN : c.lookupVar "N" = (N : ℂ))
    (h : ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ N = p * q ∧ 2 * (d + 2 ^ m + 1) = p + q) :
    SProp'.holds newDefs (F + 2) c factorFieldsO := by
  obtain ⟨p, q, hp, hq, hne, hNpq, hd⟩ := h
  wlog hlt : p < q generalizing p q
  · exact this q p hq hp (Ne.symm hne) (by rw [hNpq]; ring) (by omega) (by omega)
  have hdisc : 4 * N ≤ (2 * (d + 2 ^ m + 1)) * (2 * (d + 2 ^ m + 1)) := by
    rw [hNpq, hd]
    nlinarith [Nat.zero_le (q - p)]
  obtain ⟨hlo, hhi⟩ := factorN_of_primes p q hlt
  rw [← hNpq, ← hd] at hlo hhi
  have sv := sum_value (F + 1) c d m hD hM
  have nv := valN_var newDefs (F + 2) c "N" N hN
  have pv := factor_valueO F false d m N c hD hM hN hdisc
  have qv := factor_valueO F true d m N c hD hM hN hdisc
  rw [hlo] at pv
  rw [hhi] at qv
  have hp2 := hp.two_le
  simp only [factorFieldsO, List.foldr, SProp'.holds]
  refine ⟨holds_le _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ 4 N (evalF_lit_any _ _ _ _) nv)
      (evalF_mul_nat _ _ _ _ _ _ _ sv sv) hdisc,
    holds_eq _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ qv qv) nv)
      (evalF_mul_nat _ _ _ _ _ _ _ sv qv) (by rw [hNpq, hd]; ring),
    holds_eq _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ pv pv) nv)
      (evalF_mul_nat _ _ _ _ _ _ _ sv pv) (by rw [hNpq, hd]; ring),
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) pv (by omega),
    holds_lt _ _ _ _ _ _ _ pv qv hlt,
    clause_of_primeO F false d m N c hD hM hN hdisc (by rw [hlo]; exact hp),
    clause_of_primeO F true d m N c hD hM hN hdisc (by rw [hhi]; exact hq), trivial⟩

/-! ### The whole `requires` -/

/-- the parsed top `requires`, from its numbers: `rw_req_of_requires` read backwards -/
theorem rw_requires_of_req (F : Nat) (c : Ctx) (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (R : RwTopReq v T tb) (gi0 : 0 < v "gInv") (giN : v "gInv" < v "N")
    (NW : v "N" < 2 ^ v "W") :
    SProp'.holds newDefs (F + 6) c newTop.requires := by
  have x (fu : Nat) (s : String) := valN_var newDefs fu c s (v s) (hv s)
  have xg (fu : Nat) (s : String) := valN_var ResourceProof.geDefs fu c s (v s) (hv s)
  have hG : 0 < v "gSep" := by have := R.cmG; omega
  have hN1 : 1 < v "N" := by have := R.g1; have := R.gN; omega
  have hpc := pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup (F + 4) c _ _
    (v "bits") (v "gSep") (x _ "bits") (x _ "gSep") hG
  have hp1 : 1 ≤ rwP v := Nat.div_pos (by have := R.bits; omega) hG
  have hpow2 := valN_pow newDefs (F + 6) c _ _ 2 _ (evalF_lit_any _ _ _ _)
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "bits") (x _ "cm"))
  obtain ⟨fp, fq, fpp, fqq, -, fN, fs⟩ := R.factors
  obtain ⟨-, -, -, -, hoffN⟩ := FormalRV.Shor.EkeraHastad.OffsetReduction.offset_of_factor_sum
      fp fq (v "ehD") (v "ehM") (v "N") fpp fqq fN R.odd fs
  have table := clause_of_table F c v hv T hT (by omega) R.bits hG
    (by have := R.nAeq; omega)
    (by rw [show 2 * v "nA" - (v "nA" + v "ehL") = v "ehM" by have := R.nAeq; omega]
        exact hoffN) R.table
  have phase := (ge_holds (F + 6) c phField).mpr
    (clause_of_phase (F + 1) (v "wExp") (v "wMul") (v "W") (v "numMults")
      (v "numWinMul") (v "tSize") c T tb (hv _) (hv _) (hv _) (hv _) (hv _) (hv _) hT hB R.phase)
  have guard := clause_of_period_guard newDefs (F + 6) c (v "nA") (v "ehD") (v "ehL") (v "g")
    (v "N") (hv _) (hv _) (hv _) (hv _) (hv _) (by omega) R.guard
  have hfields := fields_of_factorizationO (F + 4) (v "ehD") (v "ehM") (v "N") c (hv _) (hv _)
    (hv _) R.factors
  simp only [factorFieldsO, List.foldr, SProp'.holds] at hfields
  obtain ⟨h33, h34, h35, h36, h37, h38, h39, -⟩ := hfields
  have hmeas : SExpr.evalF newDefs (F + 6) c
      (.app "measLaChain" [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"]) =
      ((measLaChainN (v "wExp") (v "wMul") (v "W") (v "numMults") (v "numWinMul") : Nat) : ℂ) := by
    rw [ge_eval _ _ _]
    exact ResourceProof.measLaChain_value (F + 1) c _ _ _ _ _ _ _ _ _ _
      (fun f ↦ xg f "wExp") (fun f ↦ xg f "wMul") (fun f ↦ xg f "W") (fun f ↦ xg f "numMults")
      (fun f ↦ xg f "numWinMul")
  have hrw := slotWidth_value newDefs "regWidth" new_regWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 3) c _ _ _ (v "bits") (v "gSep") (v "pieceLen") (x _ "bits")
    (x _ "gSep") (x _ "pieceLen") hG
  have how := slotWidth_value newDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 3) c _ _ _ (v "bits") (v "gSep") (v "pieceLen") (x _ "bits")
    (x _ "gSep") (x _ "pieceLen") hG
  have hzs : SExpr.evalF newDefs (F + 6) c (.app "zoneStride" [.var "wExp", .var "wMul"]) =
      ((2 * (v "wExp" + v "wMul") + 2 ^ ((v "wExp" + v "wMul") / 2) +
        2 ^ ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2) : Nat) : ℂ) := by
    rw [ge_eval _ _ _]
    exact HoareSourceLayoutValue.zone_stride_value (F + 3) _ _ c _ _ (xg _ "wExp") (xg _ "wMul")
  unfold newTop
  simp only [SProp'.holds]
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "wExp") R.wE,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "numMults") R.nM,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "nA") R.nA,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "cm") R.cm,
    holds_lt _ _ _ _ _ _ _ (x _ "cm") (x _ "gSep") R.cmG,
    holds_eq _ _ _ _ _ _ _ (x _ "pieceLen") (evalF_add_nat _ _ _ _ _ _ _ (x _ "gSep") (x _ "cm"))
      R.piece,
    holds_le _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 4 _ (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ _ _ (x _ "ehB") (evalF_lit_any _ _ _ _))) (evalF_mul_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "numMults"))
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ hpc (x _ "numWinMul"))
          (evalF_lit_any _ _ _ _))))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "cm")) R.budget,
    ?_,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (x _ "N") (evalF_lit_any _ _ _ 2) (by decide))
      (evalF_lit_any _ _ _ _) R.odd,
    holds_lt _ _ _ _ _ _ _ (x _ "N") (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "bits"))
      R.Nbits,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (x _ "N") (x _ "Ninv")) hpow2 (Nat.two_pow_pos _))
      (evalF_lit_any _ _ _ _) R.inv,
    holds_lt _ _ _ _ _ _ _ (x _ "Ninv") hpow2 R.Ninv,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "g") R.g1,
    holds_lt _ _ _ _ _ _ _ (x _ "g") (x _ "N") R.gN,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "gInv") gi0,
    holds_lt _ _ _ _ _ _ _ (x _ "gInv") (x _ "N") giN,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (x _ "g") (x _ "gInv")) (x _ "N") (by omega))
      (evalF_lit_any _ _ _ _) (by rw [R.ginv, Nat.mod_eq_of_lt hN1]),
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "wMul") R.wM,
    holds_lt _ _ _ _ _ _ _ (x _ "N") (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "W")) NW,
    holds_eq _ _ _ _ _ _ _ (x _ "tSize") (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "wExp") (x _ "wMul"))) R.ts,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "numWinMul") R.nW,
    clause_of_tbound (F + 6) c v hv T hT R.tbound,
    table, phase,
    holds_eq _ _ _ _ _ _ _ (x _ "numWinMul")
      (ceilDiv_value newDefs new_ceilDiv_lookup (F + 5) c _ _ _ (v "wMul")
        (vwWidth_value (F + 1) c _ _ _ (v "bits") (v "gSep") (v "pieceLen") R.bits hG
          (x _ "bits") (x _ "gSep") (x _ "pieceLen")) (x _ "wMul") R.wM) R.nWc,
    holds_le _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehL") R.ehL,
    holds_le _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehM") R.ehM,
    holds_lt _ _ _ _ _ _ _ (x _ "ehD") (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "ehM"))
      R.ehD,
    holds_le _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "nA") R.nA5,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehA") R.ehA,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehR0") R.ehR0,
    holds_le _ _ _ _ _ _ _ (x _ "ehR0") (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "ehM"))
      R.ehR0M,
    holds_eq _ _ _ _ _ _ _ (x _ "nA") (evalF_add_nat _ _ _ _ _ _ _ (x _ "ehL") (x _ "ehM")) R.nAeq,
    holds_eq _ _ _ _ _ _ _ (x _ "numMults")
      (ceilDiv_value newDefs new_ceilDiv_lookup (F + 5) c _ _ (v "nA" + v "ehL") (v "wExp")
        (evalF_add_nat _ _ _ _ _ _ _ (x _ "nA") (x _ "ehL")) (x _ "wExp") R.wE) R.nMc,
    guard, h33, h34, h35, h36, h37, h38, h39,
    holds_eq _ _ _ _ _ _ _ (x _ "recSlots")
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hmeas
        (x _ "nA")) (x _ "ehL")) hrw) R.recS,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "ctrl") (evalF_lit_any _ _ _ _)) (x _ "recSlots")) (x _ "dim")
      R.fitR,
    ⟨holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "pBase") hrw) (x _ "wBase") R.pw,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "wBase") hrw) (x _ "outBase") R.wo,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "outBase") how) (x _ "addrZone") R.oz,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "addrZone") hzs) (x _ "expWire") R.zx,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "expWire")
        (evalF_mul_nat _ _ _ _ _ _ _ (x _ "numMults") (x _ "wExp"))) (x _ "ctrl") R.xc,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (x _ "outBase") (x _ "bits")) (x _ "cm")) (x _ "addBase") R.oa,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (x _ "addBase") (x _ "bits")) (x _ "cm")) (evalF_lit_any _ _ _ _))
        (x _ "ctrl") R.ac,
      holds_lt _ _ _ _ _ _ _ (x _ "ctrl") (x _ "dim") R.cd⟩,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "bits") R.bits,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "W") R.W0,
    holds_le _ _ _ _ _ _ _ (x _ "W") (evalF_mul_nat _ _ _ _ _ _ _ (x _ "gSep") hpc) R.WP⟩
  rcases R.wrap with h | h
  · exact Or.inl (holds_eq _ _ _ _ _ _ _ hpc (evalF_lit_any _ _ _ _) h)
  · exact Or.inr (holds_le _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ hpc (evalF_lit_any _ _ _ _) hp1) (x _ "gSep")) (x _ "cm"))
        (evalF_lit_any _ _ _ _))) (x _ "N") h)

end GERunway

#verify_clean GERunway.clause_of_table
#verify_clean GERunway.clause_of_phase
#verify_clean GERunway.clause_of_period_guard
#verify_clean GERunway.fields_of_factorization
#verify_clean GERunway.fields_of_factorizationO
#verify_clean GERunway.rw_requires_of_req
