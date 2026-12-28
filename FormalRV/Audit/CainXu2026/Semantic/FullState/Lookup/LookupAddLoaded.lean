import FormalRV.Audit.CainXu2026.Semantic.FullState.Lookup.LookupAdd
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedRow

/-!
# Cain–Xu `cxLaAt`: copy, copy, lookup-add, uncopy, uncopy

This module proves the full-state row of `cxLaAt` from its five calls' rows only: two window copies,
the lookup-add `cxLaRunwayAt`, and the two uncopies. It places the lookup output (`cx_lwBuild`,
`cx_zoneBase`), states the spec, decodes and encodes the `requires` (`LwFacts`, `lwx_geom`,
`lwx_req`), carries the clear band through the copies (`lwx_anz`), lowers the call (`lwx_lower`) and
checks the define table the row reads (`lwxDefs`, `lwx_agree`, `lwx_closed`, `lwx_values`). The row
is `lwx_parsedCall`, and `lwx_rowAction` is its marginal action read from the row alone.
-/

set_option autoImplicit false

/-! ## `cxLaAt`: copy, copy, lookup-add, uncopy, uncopy

CainXu's windowed lookup-add is GE2021's loaded lookup-add with the lookup output right after the
target register's pieces (`ob = tgtBase + P·L`) and the runway adder's ancilla band `anzBase`
clear on every word, as in `cxLaRunwayAt`. Its row is GE2021's `lw_chainV` at the precomposition
`v = clear anzBase`, the lookup-add entering through `lax_rowAction` and the four copies through
the transported `copyWindowTo` row. The row is checked on CainXu's own define table. -/

namespace FormalRV.Audit.CainXu2026.LookupAddLoaded

open FormalRV.Audit.CainXu2026 FormalRV.Audit.GidneyEkera2021 FormalRV.Audit.SharedGadgets
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.QParam.GateLang
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some arrAt)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.FullState (LWGeom LWLay lw_lay lwS laM laBuild lwBuild lwZbE lwZsE
  lwPreEc lwQEc lwHI lwBindsC lwZb_valueCD ZoneBaseDefs lwW_valueC lw_chainV lw_A3 cwBinds CWGeom
  UNLTable pprM readsAt_add readsAt_var testBit_cwN_out)
open FormalRV.Audit.GidneyEkera2021.FullState (lw_ev lwPreEc_valueD lwQEc_valueD lwHI_valueCD
  lwZs_valueC lwPc_valueCD cw_rowAction tbar_decode tbar_encode)
open FormalRV.Audit.SharedGadgets.SemanticProof (copyWindowN)
open FormalRV.Audit.CainXu2026.CxFixup (pfDefs)
open FormalRV.Audit.CainXu2026.CxFullLeaves (fuel_cast)
open FormalRV.Audit.CainXu2026.LookupAdd (LAGeom laPreN laQN anzE anzBinds anzE_value laxBinds
  RunFacts DecFit laxDefs laOwE cx_pfHolds)
open Matrix

/-! ### CainXu's lookup output: right after the target register's pieces -/

abbrev lwClrN (P L tg zb S ctrl z : Nat) : Nat :=
  FormalRV.Audit.SharedGadgets.FullState.lwClrN P L (tg + P * L) zb S ctrl z

abbrev lwPreN (P L tg zb S ctrl cb M z : Nat) : Nat :=
  FormalRV.Audit.SharedGadgets.FullState.lwPreN P L (tg + P * L) zb S ctrl cb M z

abbrev lwQN (P L g tg zb S ctrl eb ew sb k wE wM tOff : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  FullState.lwQN P L g tg (tg + P * L) zb S ctrl eb ew sb k wE wM tOff T z

abbrev lwX1 (P L tg zb ctrl cb eb ew wE wM W z : Nat) : Nat :=
  FormalRV.Audit.SharedGadgets.FullState.lwX1 P L (tg + P * L) zb ctrl cb eb ew wE wM W z

abbrev lwX2 (P L tg zb ctrl cb eb ew sb k wE wM W z : Nat) : Nat :=
  FormalRV.Audit.SharedGadgets.FullState.lwX2 P L (tg + P * L) zb ctrl cb eb ew sb k wE wM W z

/-- CainXu's table agrees with GE2021's on the loaded words' defines -/
theorem cx_lwBuild : DefAgreeOn FormalRV.Audit.GidneyEkera2021.FullState.newDefs
    FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs lwBuild := by
  intro nm hnm
  simp only [lwBuild, laBuild, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> rfl

/-- CainXu's table carries `zoneBase`, the one zone at `addrZone` -/
theorem cx_zoneBase : ZoneBaseDefs FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs := rfl

theorem cx_lwZb (F : Nat) (cc : Ctx)
    {dim wE wM W bits g L sb tg az eb ew k ctrl tv cb : Nat}
    (h : Binds cc (lwBindsC "ctrlIdx" dim wE wM W bits g L sb tg az eb ew k ctrl tv cb)) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4) cc lwZbE = (az : ℂ) := by
  exact lwZb_valueCD _ cx_zoneBase F cc h

theorem cx_lwZs (F : Nat) (cc : Ctx)
    {dim wE wM W bits g L sb tg az eb ew k ctrl tv cb : Nat}
    (h : Binds cc (lwBindsC "ctrlIdx" dim wE wM W bits g L sb tg az eb ew k ctrl tv cb)) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) cc lwZsE =
    (lwS wE wM : ℂ) := by
  rw [lw_ev _ cx_lwBuild _ _ (by simp [CallsWithin, SExpr.appsOf, lwZsE, lwBuild, laBuild]) cc]
  exact lwZs_valueC F cc h

/-! ### The spec -/

qparmspec_def sLWx from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "cxLaAt"

/-- the lookup output's base, as the source writes it -/
def lwObE : SExpr := (SExpr.var "tgtBase").add (FullState.laPcE.mul (.var "pieceLen"))

theorem lwx_binders : sLWx.binders = [("α", none)] := rfl
theorem lwx_assumes :
    sLWx.assumes = some { ket := fullKet (lwPreEc "ctrlIdx" lwObE laOwE anzE) } := rfl
theorem lwx_ensures :
    sLWx.ensures = some { ket := gapKet (.var "cb") lwHI (lwQEc "ctrlIdx" lwObE laOwE anzE) } :=
  rfl

abbrev lwxBinds (dim wE wM W bits g L lg sb tg anz az eb ew k ctrl tv cb : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("wMul", wM), ("W", W), ("bits", bits), ("gSep", g),
    ("pieceLen", L), ("lg", lg), ("srcBase", sb), ("tgtBase", tg), ("anzBase", anz),
    ("addrZone", az), ("eBase", eb), ("eWin", ew), ("k", k), ("ctrlIdx", ctrl), ("tOff", tv),
    ("cb", cb)]

theorem valN_max {de : DefEnv} {fu : Nat} {cc : Ctx} {a b : SExpr} {x y : Nat}
    (ha : SExpr.evalF de fu cc a = (x : ℂ)) (hb : SExpr.evalF de fu cc b = (y : ℂ)) :
    SExpr.evalF de fu cc (.max a b) = ((max x y : Nat) : ℂ) := by
  rw [evalF_max_any, ha, hb, Complex.natCast_re, Complex.natCast_re]
  by_cases h : x ≤ y
  · rw [ite_eq_left (by exact_mod_cast h), max_eq_right h]
  · rw [ite_eq_right (by exact_mod_cast h), max_eq_left (by omega)]

/-- the adder's own layout facts at this level, and the decoded lookup's: its copies of the
`wExp + wMul` address bits fit the register band (`DecFit`) -/
def LwFacts (wE wM bits g L lg sb tg anz az : Nat) : Prop :=
  2 < L ∧ 2 ^ lg ≤ L ∧ L < 2 * 2 ^ lg ∧
    max sb tg + (bits + g - 1) / g * (2 * L + 1) ≤ anz ∧
    anz + (bits + g - 1) / g * (2 * L + 1) ≤ az ∧ DecFit (wE + wM) bits g L

/-! ### The requires, decoded and encoded -/

section Req

variable {dim wE wM W bits g L lg sb tg anz az eb ew k ctrl tv cb : Nat}

theorem lwx_geom (F : Nat) (c : Ctx) {T tb : Nat → Nat}
    (hc : Binds c (lwxBinds dim wE wM W bits g L lg sb tg anz az eb ew k ctrl tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hr : SProp'.holds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4) c sLWx.requires) :
    LWGeom dim W bits g L sb tg az eb ew k ctrl cb wE wM ∧
      (∀ a, a < 2 ^ (wE + wM) → T (tv + a) < 2 ^ W) ∧
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) tv T tb ∧
      LwFacts wE wM bits g L lg sb tg anz az := by
  obtain ⟨h1, h2, h3, hfit, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25⟩ := hr
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu c' s x hs
  have hs : Binds c (lwBindsC "ctrlIdx" dim wE wM W bits g L sb tg az eb ew k ctrl tv cb) :=
    hc.mono (by simp)
  have hg := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) h15
  have hrw := regWidth_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    FormalRV.Audit.CainXu2026.CxFullLeaves.new_regWidth_lookup
    FormalRV.Audit.CainXu2026.CxFullLeaves.new_pieceCount_lookup
    FormalRV.Audit.CainXu2026.CxFullLeaves.new_ceilDiv_lookup (F + 1) c _ _ _ bits g L
    (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) hg
  have hzz := evalF_add_nat _ _ _ _ _ _ _ (cx_lwZb F c hs) (cx_lwZs (F + 1) c hs)
  have vL := v _ _ _ (hc.get "pieceLen" L) (F + 4)
  have vp := valN_pow FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4) c _ _ 2 lg
    (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "lg" lg) _)
  have hmx := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (valN_max (v _ _ _ (hc.get "srcBase" sb) _) (v _ _ _ (hc.get "tgtBase" tg) _)) hrw)
    (v _ _ _ (hc.get "anzBase" anz) _) h8
  have haz := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (v _ _ _ (hc.get "anzBase" anz) _) hrw) (v _ _ _ (hc.get "addrZone" az) _) h9
  have := Nat.le_max_left sb tg
  have := Nat.le_max_right sb tg
  have hL2 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vL h16
  refine ⟨⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wExp" wE) _) h1,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wMul" wM) _) h2,
    le_of_holds _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (v _ _ _ (hc.get "k" k) _) (evalF_lit_any _ _ _ _)) (v _ _ _ (hc.get "wMul" wM) _)) hrw h3,
    ?_, ?_,
    le_of_holds _ _ _ _ _ _ _ hzz (aff_value _ _ _ _ _ _ eb ew wE (hc.get "eBase" eb)
      (hc.get "eWin" ew) (hc.get "wExp" wE)) h6,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eBase" eb) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eWin" ew) _)
        (evalF_lit_any _ _ _ _)) (v _ _ _ (hc.get "wExp" wE) _)))
      (v _ _ _ (hc.get "ctrlIdx" ctrl) _) h7,
    by omega, by omega,
    le_of_holds _ _ _ _ _ _ _ hzz (v _ _ _ (hc.get "ctrlIdx" ctrl) _) h10,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "dim" dim) _)
      h11,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "cb" cb) _)
      h12,
    le_of_holds _ _ _ _ _ _ _ (lwHI_valueCD _ cx_lwBuild F c hs) (v _ _ _ (hc.get "dim" dim) _) h13,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) h14, hg,
    by omega,
    le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) vL h17,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) h20,
    le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _)
        (lwPc_valueCD _ cx_lwBuild (F + 2) c hs hg)) h21,
    eq_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "bits" bits) _) h22,
    eq_of_holds _ _ _ _ _ _ _ vL (v _ _ _ (hc.get "bits" bits) _) h23⟩, ?_,
    tbar_decode F c (hc.get "W" W) (readsAt_add (hc.get "wExp" wE) (hc.get "wMul" wM)
      (by decide) (by decide) (by decide) (by decide))
      (readsAt_var (hc.get "tOff" tv) (by decide) (by decide)) harrT harr
      ((cx_pfHolds (F + 4) c _ (by simp [SProp'.appsOf, SExpr.appsOf, FullState.tbarLaw,
        pfDefs])).mpr h25),
    hL2, le_of_holds _ _ _ _ _ _ _ vp vL h18,
    lt_of_holds _ _ _ _ _ _ _ vL (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) vp) h19,
      hmx, haz,
    le_of_holds _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (v _ _ _ (hc.get "wExp" wE) _) (v _ _ _ (hc.get "wMul" wM) _)) (evalF_lit_any _ _ _ _)))
      (evalF_lit_any _ _ _ _) Nat.one_le_two_pow) hrw hfit⟩
  · rcases h4 with h | h
    · exact Or.inl (le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (v _ _ _ (hc.get "srcBase" sb) _) hrw) (v _ _ _ (hc.get "tgtBase" tg) _) h)
    · exact Or.inr (le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (v _ _ _ (hc.get "tgtBase" tg) _) hrw) (v _ _ _ (hc.get "srcBase" sb) _) h)
  · intro i hi j hj
    have hci := hc.bind "i" (by simp) (i : ℂ)
    have e := h5 i (by rw [valN_toN (v _ _ _ (hc.get "wMul" wM) _)]; exact hi) j
      (by rw [valN_toN (v _ _ _ (hci.get "wMul" wM) _)]; exact hj)
    have hcj := hci.bind "j" (by simp) (j : ℂ)
    have hiv : ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).lookupVar "i" = (i : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    exact ne_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ sb k wM
      (hcj.get "srcBase" sb) (hcj.get "k" k) (hcj.get "wMul" wM)) (v _ _ _ hiv _))
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (cx_lwZb F _
        (hcj.mono (by simp) : Binds _ (lwBindsC "ctrlIdx" dim wE wM W bits g L sb tg az eb ew k
          ctrl tv cb)))
        (v _ _ _ (hcj.get "wExp" wE) _)) (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) e
  · intro a ha
    have hca := hc.bind "a" (by simp) (a : ℂ)
    have hwv : toN (SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4) c
      ((SExpr.lit 2).pow ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (lwW_valueC c hs _ _))
    have hx := (h24 a (by rw [hwv]; exact ha)).2
    have hidx : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4)
      (c.withVar "a" (a : ℂ))
        (.idx "T" ((SExpr.var "tOff").add (.var "a"))) = ((T (tv + a) : Nat) : ℂ) := by
      rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hca.get "tOff" tv) _)
        (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))]
      exact harrT _
    exact lt_of_holds _ _ _ _ _ _ _ hidx
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hca.get "W" W) _)) hx

theorem lwx_req (F : Nat) (c : Ctx) {T tb : Nat → Nat}
    (hc : Binds c (lwxBinds dim wE wM W bits g L lg sb tg anz az eb ew k ctrl tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : LWGeom dim W bits g L sb tg az eb ew k ctrl cb wE wM)
    (hTW : ∀ a, a < 2 ^ (wE + wM) → T (tv + a) < 2 ^ W)
    (hT : UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) tv T tb)
    (hR : LwFacts wE wM bits g L lg sb tg anz az) :
    SProp'.holds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4) c sLWx.requires := by
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu c' s x hs
  have hs : Binds c (lwBindsC "ctrlIdx" dim wE wM W bits g L sb tg az eb ew k ctrl tv cb) :=
    hc.mono (by simp)
  obtain ⟨hL2, hlo, hhi, hmx, haz, hfit⟩ := hR
  have hrw := regWidth_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    FormalRV.Audit.CainXu2026.CxFullLeaves.new_regWidth_lookup
    FormalRV.Audit.CainXu2026.CxFullLeaves.new_pieceCount_lookup
    FormalRV.Audit.CainXu2026.CxFullLeaves.new_ceilDiv_lookup (F + 1) c _ _ _ bits g L
    (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) G.hg
  have hzz := evalF_add_nat _ _ _ _ _ _ _ (cx_lwZb F c hs) (cx_lwZs (F + 1) c hs)
  have vL := v _ _ _ (hc.get "pieceLen" L) (F + 4)
  have vp := valN_pow FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4) c _ _ 2 lg
    (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "lg" lg) _)
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wExp" wE) _) G.hwE,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wMul" wM) _) G.hwM,
    holds_le _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (v _ _ _ (hc.get "k" k) _) (evalF_lit_any _ _ _ _)) (v _ _ _ (hc.get "wMul" wM) _)) hrw G.hkw,
    holds_le _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (v _ _ _ (hc.get "wExp" wE) _) (v _ _ _ (hc.get "wMul" wM) _)) (evalF_lit_any _ _ _ _)))
      (evalF_lit_any _ _ _ _) Nat.one_le_two_pow) hrw hfit,
    ?_, ?_,
    holds_le _ _ _ _ _ _ _ hzz (aff_value _ _ _ _ _ _ eb ew wE (hc.get "eBase" eb)
      (hc.get "eWin" ew) (hc.get "wExp" wE)) G.hze,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eBase" eb) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eWin" ew) _)
        (evalF_lit_any _ _ _ _)) (v _ _ _ (hc.get "wExp" wE) _)))
      (v _ _ _ (hc.get "ctrlIdx" ctrl) _) G.hec,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_max (v _ _ _ (hc.get "srcBase" sb) _) (v _ _ _ (hc.get "tgtBase" tg) _)) hrw)
      (v _ _ _ (hc.get "anzBase" anz) _) hmx,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "anzBase" anz) _) hrw)
      (v _ _ _ (hc.get "addrZone" az) _) haz,
    holds_le _ _ _ _ _ _ _ hzz (v _ _ _ (hc.get "ctrlIdx" ctrl) _) G.hzc,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "dim" dim) _)
      G.hcd,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "cb" cb) _)
      G.hcc,
    holds_le _ _ _ _ _ _ _ (lwHI_valueCD _ cx_lwBuild F c hs) (v _ _ _ (hc.get "dim" dim) _) G.hcbd,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) G.hb,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) G.hg,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vL hL2,
    holds_le _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) vL G.hgL,
    holds_le _ _ _ _ _ _ _ vp vL hlo,
    holds_lt _ _ _ _ _ _ _ vL (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) vp) hhi,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) G.hW,
    holds_le _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _)
        (lwPc_valueCD _ cx_lwBuild (F + 2) c hs G.hg))
      G.hWP,
    holds_eq _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "bits" bits) _) G.hgb,
    holds_eq _ _ _ _ _ _ _ vL (v _ _ _ (hc.get "bits" bits) _) G.hLb, ?_,
    (cx_pfHolds (F + 4) c _ (by simp [SProp'.appsOf, SExpr.appsOf, pfDefs])).mp
      (tbar_encode F c (hc.get "W" W) (readsAt_add (hc.get "wExp" wE) (hc.get "wMul" wM)
        (by decide) (by decide) (by decide) (by decide))
        (readsAt_var (hc.get "tOff" tv) (by decide) (by decide)) harrT harr hT)⟩
  · rcases G.hst with h | h
    · exact Or.inl (holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (v _ _ _ (hc.get "srcBase" sb) _) hrw) (v _ _ _ (hc.get "tgtBase" tg) _) h)
    · exact Or.inr (holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (v _ _ _ (hc.get "tgtBase" tg) _) hrw) (v _ _ _ (hc.get "srcBase" sb) _) h)
  · intro i hi j hj
    rw [valN_toN (v _ _ _ (hc.get "wMul" wM) _)] at hi
    have hci := hc.bind "i" (by simp) (i : ℂ)
    rw [valN_toN (v _ _ _ (hci.get "wMul" wM) _)] at hj
    have hcj := hci.bind "j" (by simp) (j : ℂ)
    have hiv : ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).lookupVar "i" = (i : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    exact holds_ne _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ sb k wM
      (hcj.get "srcBase" sb) (hcj.get "k" k) (hcj.get "wMul" wM)) (v _ _ _ hiv _))
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (cx_lwZb F _
        (hcj.mono (by simp) : Binds _ (lwBindsC "ctrlIdx" dim wE wM W bits g L sb tg az eb ew k
          ctrl tv cb)))
        (v _ _ _ (hcj.get "wExp" wE) _)) (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))
          (G.hdisj i hi j hj)
  · intro a ha
    have hca := hc.bind "a" (by simp) (a : ℂ)
    have hwv : toN (SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4) c
      ((SExpr.lit 2).pow ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (lwW_valueC c hs _ _))
    rw [hwv] at ha
    have hidx : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4)
      (c.withVar "a" (a : ℂ))
        (.idx "T" ((SExpr.var "tOff").add (.var "a"))) = ((T (tv + a) : Nat) : ℂ) := by
      rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hca.get "tOff" tv) _)
        (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))]
      exact harrT _
    exact ⟨holds_le _ _ _ _ _ 0 _ (evalF_lit_any _ _ _ _) hidx (Nat.zero_le _),
      holds_lt _ _ _ _ _ _ _ hidx
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hca.get "W" W) _)) (hTW a ha)⟩

end Req

/-! ### The clear band through the copies -/

/-- the two copies leave the runway adder's band clear -/
theorem lwx_anz {dim W bits g L sb tg anz az eb ew k ctrl cb wE wM : Nat}
    (G : LWGeom dim W bits g L sb tg az eb ew k ctrl cb wE wM)
    (hmx : max sb tg + (bits + g - 1) / g * (2 * L + 1) ≤ anz)
    (haz : anz + (bits + g - 1) / g * (2 * L + 1) ≤ az) (z : Nat) :
    setRegN (lwX2 ((bits + g - 1) / g) L tg az ctrl cb eb ew sb k wE wM W
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) anz
        ((bits + g - 1) / g * (2 * L + 1)) 0 =
      lwX2 ((bits + g - 1) / g) L tg az ctrl cb eb ew sb k wE wM W
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0) := by
  have LY := lw_lay G
  have ⟨hwE, hwM, GA, hze, hec, hsz, hst, hso⟩ := LY
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := GA
  have := Nat.le_max_left sb tg
  have := Nat.le_max_right sb tg
  have e : (bits + g - 1) / g * (2 * L + 1) =
      (bits + g - 1) / g * L + (bits + g - 1) / g * (L + 1) := by ring
  have e1 : (ew + 1) * wE = ew * wE + wE := by ring
  have e2 : (k + 1) * wM = k * wM + wM := by ring
  have := G.hkw
  apply setRegN_zero_self
  intro S hS
  simp (disch := omega) only [lwX2, FullState.lwX2, FormalRV.Audit.SharedGadgets.FullState.lwX1,
    FullState.lwPreN, FullState.lwClrN, testBit_cwN_out, testBit_setRegN_out,
    testBit_setRegN_in, Nat.zero_testBit]

/-! ### The lowering -/

theorem lwx_lower (dim wE wM W bits g L lg sb tg anz az eb ew k ctrl tv cb G : Nat)
    (aenv : ArrEnv) (env venv : VarEnv) (C1 C2 C3 C4 C5 : BaseCom dim)
    (h1 : (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 35) env (Circ.call "copyWindowTo"
      [GExpr.lit wE, GExpr.lit eb, GExpr.lit ew, GExpr.lit az]
        MapExpr.idM)).toBaseCom aenv dim venv 0 = some C1)
    (h2 : (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 34) env (Circ.call "copyWindowTo"
      [GExpr.lit wM, GExpr.lit sb, GExpr.lit k, GExpr.lit (az + wE)]
        MapExpr.idM)).toBaseCom aenv dim venv 0 = some C2)
    (h3 : (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 33) env (Circ.call "cxLaRunwayAt"
      [GExpr.lit (wE + wM), GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L, GExpr.lit lg,
        GExpr.lit az, GExpr.lit (az + (wE + wM)),
        GExpr.lit (az + 2 * (wE + wM)),
        GExpr.lit (az + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)), GExpr.lit tg,
        GExpr.lit anz, GExpr.lit ctrl, GExpr.lit tv, GExpr.lit cb] MapExpr.idM)).toBaseCom
        aenv dim venv 0 = some C3)
    (h4 : (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 32) env (Circ.call "copyWindowTo"
      [GExpr.lit wM, GExpr.lit sb, GExpr.lit k, GExpr.lit (az + wE)]
        MapExpr.idM)).toBaseCom aenv dim venv 0 = some C4)
    (h5 : (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 32) env (Circ.call "copyWindowTo"
      [GExpr.lit wE, GExpr.lit eb, GExpr.lit ew, GExpr.lit az]
        MapExpr.idM)).toBaseCom aenv dim venv 0 = some C5) :
    (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 37) env
      (Circ.call "cxLaAt"
        [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit sb, .lit tg, .lit anz,
          .lit az, .lit eb, .lit ew, .lit k, .lit ctrl, .lit tv, .lit cb] MapExpr.idM)).toBaseCom
        aenv dim venv 0 = some (Com.useq C1 (Com.useq C2 (Com.useq C3 (Com.useq C4 C5)))) := by
  have he : elabAt cxGadgets aenv (G + 6 * (wE + wM) + 37) env
      (Circ.call "cxLaAt"
        [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit sb, .lit tg, .lit anz,
          .lit az, .lit eb, .lit ew, .lit k, .lit ctrl, .lit tv, .lit cb] MapExpr.idM) =
      .seq (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 35) env (Circ.call "copyWindowTo"
        [GExpr.lit wE, GExpr.lit eb, GExpr.lit ew, GExpr.lit az] MapExpr.idM))
      (.seq (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 34) env (Circ.call "copyWindowTo"
        [GExpr.lit wM, GExpr.lit sb, GExpr.lit k, GExpr.lit (az + wE)]
          MapExpr.idM))
      (.seq (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 33) env (Circ.call "cxLaRunwayAt"
        [GExpr.lit (wE + wM), GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L, GExpr.lit lg,
          GExpr.lit az, GExpr.lit (az + (wE + wM)),
          GExpr.lit (az + 2 * (wE + wM)),
          GExpr.lit (az + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)), GExpr.lit tg,
          GExpr.lit anz, GExpr.lit ctrl, GExpr.lit tv, GExpr.lit cb] MapExpr.idM))
      (.seq (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 32) env (Circ.call "copyWindowTo"
        [GExpr.lit wM, GExpr.lit sb, GExpr.lit k, GExpr.lit (az + wE)]
          MapExpr.idM))
        (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 32) env (Circ.call "copyWindowTo"
          [GExpr.lit wE, GExpr.lit eb, GExpr.lit ew, GExpr.lit az]
            MapExpr.idM))))) := rfl
  rw [he]
  exact toBaseCom_seq_some aenv dim venv 0 _ _ _ _ h1
    (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ h2
      (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ h3
        (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ h4 h5)))

/-! ### The define table the row reads -/

def lwxDefs : List String := laxDefs ++ ["zoneStride"]

theorem lwx_agree : DefAgreeOn FormalRV.Audit.GidneyEkera2021.FullState.newDefs
    FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs lwxDefs := by
  intro nm hnm
  simp only [lwxDefs, laxDefs, pfDefs, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem lwx_closed : DefClosedOn FormalRV.Audit.GidneyEkera2021.FullState.newDefs lwxDefs := by
  intro nm hnm d hd
  simp only [lwxDefs, laxDefs, pfDefs, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (conv at hd => lhs; whnf) <;> cases hd <;> simp [SExpr.appsOf, lwxDefs, laxDefs, pfDefs]

/-! ### The parsed call and its row -/

/-- the row's values, at CainXu's table -/
theorem lwx_values (F : Nat) (c : Ctx)
    {dim wE wM W bits g L lg sb tg anz az eb ew k ctrl tv cb : Nat} {T : Nat → Nat}
    (hc : Binds c (lwxBinds dim wE wM W bits g L lg sb tg anz az eb ew k ctrl tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ)) (hg : 0 < g) (a : Nat → ℂ) (z : Nat) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 11)
    ((ampCtx c a).withVar "z" (z : ℂ)) (lwPreEc "ctrlIdx" lwObE laOwE anzE) =
      (lwPreN ((bits + g - 1) / g) L tg az (lwS wE wM) ctrl cb (laM (wE + wM) W)
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0) : ℂ) ∧
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 11)
    ((ampCtx c a).withVar "z" (z : ℂ)) (lwQEc "ctrlIdx" lwObE laOwE anzE) =
      (lwQN ((bits + g - 1) / g) L g tg az (lwS wE wM) ctrl eb ew sb k wE wM tv
        T (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0) : ℂ) ∧
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 11)
    ((ampCtx c a).withVar "z" (z : ℂ)) lwHI = ((cb + laM (wE + wM) W : Nat) : ℂ) := by
  have hx := hc.word (by simp) a z
  have hs : Binds ((ampCtx c a).withVar "z" (z : ℂ))
      (lwBindsC "ctrlIdx" dim wE wM W bits g L sb tg az eb ew k ctrl tv cb) := hx.mono (by simp)
  have hZ := anzE_value (bits := bits) (g := g) (L := L) (anz := anz) F _ (hx.mono (by simp))
    (wordVar c a z) hg
  have hPc := lwPc_valueCD _ cx_lwBuild (F + 5) _ hs hg
  have hOb : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4 + 3)
    ((ampCtx c a).withVar "z" (z : ℂ)) lwObE = ((tg + (bits + g - 1) / g * L : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hs.get "tgtBase" tg))
      (evalF_mul_nat _ _ _ _ _ _ _ hPc (valN_var _ _ _ _ _ (hs.get "pieceLen" L)))
  have hOw : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4 + 3)
    ((ampCtx c a).withVar "z" (z : ℂ)) laOwE = (((bits + g - 1) / g * (L + 1) : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ hPc
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hs.get "pieceLen" L))
      (evalF_lit_any _ _ _ _))
  exact ⟨fuel_cast (lwPreEc_valueD _ cx_zoneBase cx_lwBuild (F + 4) _ hs hZ hOb hOw) (by omega),
    fuel_cast (lwQEc_valueD _ cx_zoneBase cx_lwBuild (F + 4) _ hs harrT hZ hOb hOw hg) (by omega),
    fuel_cast (lwHI_valueCD _ cx_lwBuild (F + 7) _ hs) (by omega)⟩

/-- **`cxLaAt`, the parsed call and its row**, from its five calls' rows only. -/
theorem lwx_parsedCall
    (F G dim wE wM W bits g L lg sb tg anz az eb ew k ctrl tv cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (lwxBinds dim wE wM W bits g L lg sb tg anz az eb ew k ctrl tv cb))
    (aenv : ArrEnv) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 37) eenv
        (Circ.call "cxLaAt"
          [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit sb, .lit tg,
            .lit anz, .lit az, .lit eb, .lit ew, .lit k, .lit ctrl, .lit tv, .lit cb]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sLWx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 11) c dim C := by
  have b1 : Binds (bindCtx c (cwBinds dim wE eb ew az)) (cwBinds dim wE eb ew az) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have b2 : Binds (bindCtx c (cwBinds dim wM sb k (az + wE))) (cwBinds dim wM sb k (az + wE)) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have b3 : Binds (bindCtx c (laxBinds dim (wE + wM) W bits g L lg az (az + (wE + wM))
      (az + 2 * (wE + wM)) (az + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) tg anz ctrl tv cb))
      (laxBinds dim (wE + wM) W bits g L lg az (az + (wE + wM)) (az + 2 * (wE + wM))
        (az + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) tg anz ctrl tv cb) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C1, l1, r1⟩ := Transport.cw_parsedCall F (G + 6 * (wE + wM) + 32) dim wE eb ew az _ b1
    aenv eenv venv
  obtain ⟨C2, l2, r2⟩ := Transport.cw_parsedCall F (G + 6 * (wE + wM) + 31) dim wM sb k (az + wE)
    _ b2 aenv eenv venv
  obtain ⟨C3, l3, r3⟩ := LookupAdd.lax_parsedCall F G dim (wE + wM) W bits g L lg az
      (az + (wE + wM))
    (az + 2 * (wE + wM)) (az + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) tg anz ctrl tv cb T tb _ b3
    aenv hT htb harrT harr eenv venv
  obtain ⟨C4, l4, r4⟩ := Transport.cw_parsedCall F (G + 6 * (wE + wM) + 29) dim wM sb k (az + wE)
    _ b2 aenv eenv venv
  obtain ⟨C5, l5, r5⟩ := Transport.cw_parsedCall F (G + 6 * (wE + wM) + 29) dim wE eb ew az _ b1
    aenv eenv venv
  rw [show G + 6 * (wE + wM) + 32 + 3 = G + 6 * (wE + wM) + 35 by omega] at l1
  rw [show G + 6 * (wE + wM) + 31 + 3 = G + 6 * (wE + wM) + 34 by omega] at l2
  rw [show G + 6 * (wE + wM) + 29 + 3 = G + 6 * (wE + wM) + 32 by omega] at l4 l5
  refine ⟨_, lwx_lower dim wE wM W bits g L lg sb tg anz az eb ew k ctrl tv cb G aenv eenv venv
    C1 C2 C3 C4 C5 l1 l2 l3 l4 l5, ?_⟩
  by_cases hG : LWGeom dim W bits g L sb tg az eb ew k ctrl cb wE wM ∧
      (∀ a, a < 2 ^ (wE + wM) → T (tv + a) < 2 ^ W) ∧
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) tv T tb ∧
      LwFacts wE wM bits g L lg sb tg anz az
  · obtain ⟨G0, hTW, hTab, hL2, hlo, hhi, hmx, haz, hfit⟩ := hG
    have LY := lw_lay G0
    have ⟨hwE, hwM, GA, hze, hec, hsz, hst, hso⟩ := LY
    have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := GA
    have := Nat.two_pow_pos ((wE + wM) / 2)
    have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
    have := Nat.le_max_left sb tg
    have := Nat.le_max_right sb tg
    have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)
        + 2 ^ (wE + wM - (wE + wM) / 2) := rfl
    have hlw : wE ≤ lwS wE wM := by rw [hS]; omega
    have CG1 : CWGeom dim wE eb ew az :=
      ⟨hwE, fun i hi i2 hi2 ↦ by omega, by omega, by omega⟩
    have CG2 : CWGeom dim wM sb k (az + wE) :=
      ⟨hwM, fun i hi i2 hi2 ↦ G0.hdisj i hi i2 hi2, by omega, by omega⟩
    have back := fun (C : BaseCom dim) (w' yb j' ab' : Nat) (r : Block Transport.sCW
        FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * w' + 2)
        (bindCtx c (cwBinds dim w' yb j' ab')) dim C) ↦
      Transport.shared_back (b1 := FullState.newCW) (b2 := FormalRV.Audit.CainXu2026.Transport.sCW)
        ⟨rfl, rfl, rfl, rfl⟩ (by apps_ok Transport.sCW) (by apps_ok Transport.sCW) r
    have m1 := cw_rowAction F dim wE eb ew az _ b1 CG1 C1 (back C1 _ _ _ _ r1)
    have m2 := cw_rowAction F dim wM sb k (az + wE) _ b2 CG2 C2 (back C2 _ _ _ _ r2)
    have m3 := LookupAdd.lax_rowAction F dim (wE + wM) W bits g L lg az (az + (wE + wM))
      (az + 2 * (wE + wM)) (az + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) tg anz ctrl tv cb T tb _
      b3 harrT harr GA hTW hTab ⟨G0.hb, hL2, hlo, hhi, by omega, by omega⟩ hfit C3 r3
    have m4 := cw_rowAction F dim wM sb k (az + wE) _ b2 CG2 C4 (back C4 _ _ _ _ r4)
    have m5 := cw_rowAction F dim wE eb ew az _ b1 CG1 C5 (back C5 _ _ _ _ r5)
    have hanz := lwx_anz (W := W) G0 hmx haz
    exact block_of_gapState sLWx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 11) dim c _
      (lwPreEc "ctrlIdx" lwObE laOwE anzE) (.var "cb") lwHI (lwQEc "ctrlIdx" lwObE laOwE anzE)
      (fun z ↦ lwPreN ((bits + g - 1) / g) L tg az (lwS wE wM) ctrl cb (laM (wE + wM) W)
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
      (fun z ↦ lwQN ((bits + g - 1) / g) L g tg az (lwS wE wM) ctrl eb ew sb k wE wM tv T
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) cb (cb + laM (wE + wM) W)
      lwx_binders lwx_assumes lwx_ensures (hc.get "dim" dim) (by omega) hcbd
      (fun g' _ z ↦ (lwx_values F c hc harrT hg g' z).1)
      (fun g' _ z ↦ (lwx_values F c hc harrT hg g' z).2.1)
      (fun g' _ z ↦ valN_var _ _ _ _ _ ((hc.word (by simp) g' z).get "cb" cb))
      (fun g' _ z ↦ (lwx_values F c hc harrT hg g' z).2.2)
      (fun g' _ ↦ lw_chainV LY C1 C2 C3 C4 C5 m1 m2 _ _ m3 m4 m5
        (fun z ↦ setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)
        (fun z hz ↦ setRegN_lt hz (by omega))
        (fun z ↦ by rw [hanz z]; exact lw_A3 LY _)
        (fun z ↦ by rw [hanz z]; rfl) g')
  · exact block_of_not_req sLWx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 11) dim c _
      lwx_binders (fun g' hr ↦ hG (lwx_geom (F + 7) _ (hc.amp g') harrT harr hr))

/-- the `cxLaAt` row's marginal action, read from the row alone -/
theorem lwx_rowAction (F dim wE wM W bits g L lg sb tg anz az eb ew k ctrl tv cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (lwxBinds dim wE wM W bits g L lg sb tg anz az eb ew k ctrl tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : LWGeom dim W bits g L sb tg az eb ew k ctrl cb wE wM)
    (hTW : ∀ a, a < 2 ^ (wE + wM) → T (tv + a) < 2 ^ W)
    (hTab : UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) tv T tb)
    (hR : LwFacts wE wM bits g L lg sb tg anz az)
    (C : BaseCom dim) (hrow : Block sLWx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 11) c
    dim C) : MargAction C (fun z ↦ lwPreN ((bits + g - 1) / g) L tg az (lwS wE wM) ctrl cb
        (laM (wE + wM) W) (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
      (restWires dim (gapWires dim cb (cb + laM (wE + wM) W)))
      (fun z ↦ setRegN (lwQN ((bits + g - 1) / g) L g tg az (lwS wE wM) ctrl
        eb ew sb k wE wM tv T (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) cb
        (cb + laM (wE + wM) W - cb) 0) := by
  exact margAction_of_gapBlock sLWx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    (F + 11) dim c C
    (lwPreEc "ctrlIdx" lwObE laOwE anzE) (.var "cb") lwHI (lwQEc "ctrlIdx" lwObE laOwE anzE)
    (fun z ↦ lwPreN ((bits + g - 1) / g) L tg az (lwS wE wM) ctrl cb
      (laM (wE + wM) W) (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
    (fun z ↦ lwQN ((bits + g - 1) / g) L g tg az (lwS wE wM) ctrl eb ew sb k
      wE wM tv T (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) cb (cb + laM (wE + wM) W)
    lwx_binders lwx_assumes lwx_ensures (hc.get "dim" dim) (by omega) G.hcbd
    (fun g' _ z ↦ (lwx_values F c hc harrT G.hg g' z).1)
    (fun g' _ z ↦ (lwx_values F c hc harrT G.hg g' z).2.1)
    (fun g' _ z ↦ valN_var _ _ _ _ _ ((hc.word (by simp) g' z).get "cb" cb))
    (fun g' _ z ↦ (lwx_values F c hc harrT G.hg g' z).2.2)
    (fun g' ↦ lwx_req (F + 7) _ (hc.amp g') harrT harr G hTW hTab hR) hrow

#verify_clean valN_max
#verify_clean lwx_geom
#verify_clean lwx_req
#verify_clean lwx_anz
#verify_clean lwx_lower
#verify_clean lwx_agree
#verify_clean lwx_closed
#verify_clean cx_lwBuild
#verify_clean lwx_values
#verify_clean lwx_parsedCall
#verify_clean lwx_rowAction

end FormalRV.Audit.CainXu2026.LookupAddLoaded
