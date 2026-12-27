import FormalRV.Audit.CainXu2026.Semantic.Readout.Outcomes.HoareSuccessConditions
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareTableRequires
import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareStraddledRecoverBound

/-!
# Cain–Xu reference table from the modular table clause

This module constrains the table used by the arithmetic reference by the modular table clause of Cain–Xu's
top row, read in Cain–Xu's own define table. `table_clause_of_top` extracts the authored equation;
`geTableValue` and the one-piece `geSourceWindow` are evaluated here (`window_value`, `table_value`), and
the straddled factor (`geFactor` over `geE1Word`/`geE2Word` and Ekerå's offset exponent `ehOffsetExp`) by
`HoareStraddledExponent.factorS_value`, in any define table carrying those bodies (`cx_straddle_defs`).
`table_entries_of_top` then gives every numeric table entry from the top row, with no table-law premise.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareSuccessTables
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.HoareTableRequires
open FormalRV.Audit.GidneyEkera2021.HoareStraddledExponent (StraddleDefs factorSN factorS_lt
  factorS_value)
open FormalRV.Audit.CainXu2026.HoareStraddledRecoverBound (tableValueSN)
open FormalRV.Audit.GidneyEkera2021.HoareWindowValue (sourceWindowN)
open ProgramProof (cxDefs cxTopReq)

/-- Extract the authored modular table equation before interpreting it numerically. -/
theorem table_clause_of_top (F : Nat) (c : Ctx)
    (htop : SProp'.holds cxDefs F c cxTopReq.requires) :
    SProp'.holds cxDefs F c modularTableClauseNE := by
  unfold cxTopReq at htop
  simp only [modularTableClauseNE, tableArgsNE, entryExpr, SProp'.holds] at htop ⊢
  repeat' first | assumption | obtain ⟨hfield, htop⟩ := htop

/-! ### CainXu's one-piece source window -/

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

/-! ### CainXu's table value -/

/-- CainXu's table carries the straddled factor's defines -/
theorem cx_straddle_defs : StraddleDefs cxDefs := ⟨rfl, rfl, rfl, rfl, rfl⟩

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

private theorem table_value (F : Nat) (c : Ctx) (args : List SExpr)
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
    apply factorS_value cxDefs cx_straddle_defs F c' _ N x y wExp nA nE m _ hN hnE hoff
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

/-! ### The table entries -/

/-- Decode a table entry from the clause read in CainXu's table. -/
private theorem table_entry_of_clause (F : Nat) (c : Ctx)
    (bits N g gInv wExp wMul gSep pieceLen nA ehL count windows tSize : Nat)
    (hparams : ["bits", "N", "g", "gInv", "wExp", "wMul", "gSep", "pieceLen",
        "nA", "ehL", "numMults", "numWinMul", "tSize"].map c.lookupVar =
      [(bits : ℂ), (N : ℂ), (g : ℂ), (gInv : ℂ), (wExp : ℂ), (wMul : ℂ), (gSep : ℂ),
        (pieceLen : ℂ), (nA : ℂ), (ehL : ℂ), (count : ℂ), (windows : ℂ), (tSize : ℂ)])
    (hN : 0 < N) (hg : 0 < gSep) (hp : 0 < pieceLen)
    (hnE : nA + ehL ≤ 2 * nA) (hoff : 2 ^ (2 * nA - (nA + ehL)) ≤ (N - 1) / 2)
    (T : Nat → Nat)
    (hT : ∀ i, c.lookupArr "T" i = (T i : ℂ))
    (hc : SProp'.holds cxDefs (F + 5) c modularTableClauseNE)
    (m pass k a : Nat) (hm : m < count) (hpass : pass < 2) (hk : k < windows)
    (ha : a < tSize) :
    T (((2 * m + pass) * windows + k) * tSize + a) =
      tableValueSN bits N g gInv wExp wMul gSep pieceLen nA (nA + ehL) m pass k a := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hparams
  obtain ⟨hbits, hNv, hgv, hgIv, hwe, hwm, hgs, hpl, hna, hel, hnm, hnw, hts⟩ := hparams
  simp only [modularTableClauseNE, SProp'.holds] at hc
  rw [evalF_var_any, hnm, toN_natCast] at hc
  specialize hc m hm
  simp only [evalF_lit_any, toN_natCast] at hc
  specialize hc pass hpass
  have hnwc : ((c.withVar "m" (m : ℂ)).withVar "pass" (pass : ℂ)).lookupVar "numWinMul" =
      (windows : ℂ) := by
    simpa only [lookupVar_withVar_ne _ "pass" "numWinMul" _ rfl,
      lookupVar_withVar_ne _ "m" "numWinMul" _ rfl] using! hnw
  rw [evalF_var_any, hnwc, toN_natCast] at hc
  specialize hc k hk
  have htsc : (((c.withVar "m" (m : ℂ)).withVar "pass" (pass : ℂ)).withVar "k"
      (k : ℂ)).lookupVar "tSize" = (tSize : ℂ) := by
    simpa only [lookupVar_withVar_ne _ "k" "tSize" _ rfl,
      lookupVar_withVar_ne _ "pass" "tSize" _ rfl, lookupVar_withVar_ne _ "m" "tSize" _ rfl]
      using! hts
  rw [evalF_var_any, htsc, toN_natCast] at hc
  specialize hc a ha
  let c' := (((c.withVar "m" (m : ℂ)).withVar "pass" (pass : ℂ)).withVar "k"
    (k : ℂ)).withVar "a" (a : ℂ)
  have hargs : tableArgsNE.map (SExpr.evalF cxDefs (F + 4) c') =
      [(bits : ℂ), (N : ℂ), (g : ℂ), (gInv : ℂ), (wExp : ℂ), (wMul : ℂ), (gSep : ℂ),
        (pieceLen : ℂ), (nA : ℂ), ((nA + ehL : Nat) : ℂ), (m : ℂ), (pass : ℂ), (k : ℂ),
        (a : ℂ)] := by
    simp [tableArgsNE, evalF_var_any, evalF_add_any, c', lookupVar_withVar_ne,
      lookupVar_withVar_shadows, hbits, hNv, hgv, hgIv, hwe, hwm, hgs, hpl, hna, hel]
  have hentry : SExpr.evalF cxDefs (F + 5) c' entryExpr =
      (((2 * m + pass) * windows + k) * tSize + a : Nat) := by
    simp only [entryExpr, evalF_add_any, evalF_mul_any, evalF_var_any, evalF_lit_any]
    simp [c', lookupVar_withVar_ne, lookupVar_withVar_shadows, hnw, hts]
  change toI (SExpr.evalF cxDefs (F + 5) c' (.idx "T" entryExpr)) =
    toI (SExpr.evalF cxDefs (F + 5) c' (.app "geTableValue" tableArgsNE)) at hc
  rw [table_value F c' tableArgsNE bits N g gInv wExp wMul gSep pieceLen nA (nA + ehL) m pass k
      a hN hg hp hnE hoff hargs,
    evalF_idx_any, valN_toN hentry, show c'.lookupArr "T" _ = _ from hT _, toI_natCast,
    toI_natCast] at hc
  exact_mod_cast hc

/-- Every numeric table entry follows from the actual top row, with no table-law premise. -/
theorem table_entries_of_top (F : Nat) (c : Ctx) (v : String → Nat) (T : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires) :
    ∀ j < v "numMults", ∀ pass < 2, ∀ k < v "numWinMul", ∀ a < v "tSize",
      T (((2 * j + pass) * v "numWinMul" + k) * v "tSize" + a) =
        tableValueSN (v "bits") (v "N") (v "g") (v "gInv") (v "wExp") (v "wMul") (v "gSep")
          (v "pieceLen") (v "nA") (v "nA" + v "ehL") j pass k a := by
  have hg := HoareModExpInputLayout.topGeometry_of_top F c v hv htop
  have hs := HoareSuccessConditions.scalars_of_top (F + 5) c v hv htop
  obtain ⟨hpp, hqq, -, hNpq, hD⟩ :=
    HoareSuccessConditions.factorization_of_top (F + 3) c v hv htop
  obtain ⟨-, -, -, -, hoffN⟩ := FormalRV.Shor.EkeraHastad.OffsetReduction.offset_of_factor_sum
    _ _ _ _ _ hpp hqq hNpq hs.modulus_odd hD
  have hfw := hs.first_word
  intro j hj pass hpass k hk a ha
  apply table_entry_of_clause F c _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simp only [List.map_cons, List.map_nil, hv])
    (by have := hs.modulus_gt_one; omega)
    (by have := hg.cm_positive; have := hg.padding; have := hg.gap; omega)
    (by have := hg.cm_positive; have := hg.padding; have := hg.piece; omega)
    (by omega)
    (by rw [show 2 * v "nA" - (v "nA" + v "ehL") = v "ehM" by omega]; exact hoffN)
    T hT (table_clause_of_top (F + 5) c htop) j pass k a hj hpass hk ha

#verify_clean cx_straddle_defs
#verify_clean table_entries_of_top
end FormalRV.Audit.CainXu2026.HoareSuccessTables
