import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedChain

/-!
# The parsed row words of `gLaRwAtLoaded`

This module states the words of the parsed `gLaRwAtLoaded` row and their values: the `zoneStride` and
`zoneBase` defines (`new_zoneStride_lookup`, `ZoneBaseDefs`), the defines the loaded words read
(`lwBuild`, with `lw_ev` showing that a closed word reads the same in any table that agrees on them), and
the cleared, input and output words (`lwClrE`, `lwPreE`, `lwHI`) with their `_value` lemmas. The generic
words cover CainXu2026's source, which reaches the zone through `zoneBase`, as well as GE2021's single
zone at `addrZone` (`lwBinds`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### `gLaRwAtLoaded`: the parsed row, the parsed call and its action -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some arrAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets copyWindowN)
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr)
open GEWordContract
open Matrix

/-! #### `zoneStride` and `zoneBase` -/

def zsBody : SExpr :=
  (((SExpr.lit 2).mul ((SExpr.var "wExp").add (.var "wMul"))).add ((SExpr.lit 2).pow
    (.app "halfLo" [(SExpr.var "wExp").add (.var "wMul")]))).add ((SExpr.lit 2).pow
      (.app "halfHi" [(SExpr.var "wExp").add (.var "wMul")]))

def zbBody : SExpr := .var "addrZone"

theorem new_zoneStride_lookup : newDefs.find? (fun p => p.1 == "zoneStride") =
    some ("zoneStride", { params := ["wExp", "wMul"], body := zsBody }) := rfl

/-- a define table carrying `zoneBase` (CainXu2026's source: one zone for every window, at
`addrZone`, as in GE2021, whose source writes `addrZone` and has no `zoneBase`) -/
def ZoneBaseDefs (de : DefEnv) : Prop :=
  de.find? (fun p => p.1 == "zoneBase") =
    some ("zoneBase", { params := ["addrZone", "wExp", "wMul", "k"], body := zbBody })

theorem zs_value (F : Nat) (c : Ctx) (A B : SExpr) (a b : Nat)
    (hA : SExpr.evalF newDefs (F + 2) c A = (a : ℂ))
    (hB : SExpr.evalF newDefs (F + 2) c B = (b : ℂ)) :
    SExpr.evalF newDefs (F + 3) c (.app "zoneStride" [A, B]) = (lwS a b : ℂ) := by
  rw [evalF_app_any newDefs (F + 2) c "zoneStride" "zoneStride" _ _ new_zoneStride_lookup]
  simp only [List.map_cons, List.map_nil, hA, hB, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append, zsBody]
  set c' : Ctx := { c with vars := [("wExp", (a : ℂ)), ("wMul", (b : ℂ))] ++ c.vars }
  have vw : ∀ (de : DefEnv) (fu : Nat),
      SExpr.evalF de fu c' ((SExpr.var "wExp").add (.var "wMul")) = ((a + b : Nat) : ℂ) :=
    fun de fu ↦ evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
  exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vw _ _))
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (halfLo_newA (F + 1) c' _
      (appsOf_add2 "wExp" "wMul") (vw _ _))))
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (halfHi_newA (F + 1) c' _
      (appsOf_add2 "wExp" "wMul") (vw _ _)))


/-! #### The words' defines, in any table that agrees on them -/

/-- the defines the loaded words read besides the machine word they are given -/
def lwBuild : List String := laBuild ++ ["zoneStride"]

theorem lwBuild_closed : DefClosedOn newDefs lwBuild := by
  intro nm hnm d hd
  simp only [lwBuild, laBuild, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> (conv at hd => lhs; whnf) <;> cases hd <;>
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, lwBuild, laBuild]

theorem lwBuild_la {de : DefEnv} (hde : DefAgreeOn newDefs de lwBuild) :
    DefAgreeOn newDefs de laBuild :=
  fun nm h ↦ hde nm (List.mem_append_left _ h)

/-- a closed word reads the same in any table that agrees on `lwBuild` -/
theorem lw_ev (de : DefEnv) (hde : DefAgreeOn newDefs de lwBuild) (fuel : Nat) (e : SExpr)
    (he : FormalRV.QParamSpec.QParamSpec.DefCongr.CallsWithin lwBuild e) (cc : Ctx) :
    SExpr.evalF de fuel cc e = SExpr.evalF newDefs fuel cc e :=
  (evalF_defEnv_congr newDefs de lwBuild hde lwBuild_closed fuel e he cc).symm

/-- `zoneBase` in any table carrying it: the zone's base is `addrZone`, whichever window -/
theorem zb_valueD (de : DefEnv) (hzb : ZoneBaseDefs de)
    (F : Nat) (c : Ctx) (Z A B K : SExpr) (az a b k : Nat)
    (hZ : SExpr.evalF de (F + 3) c Z = (az : ℂ))
    (hA : SExpr.evalF de (F + 3) c A = (a : ℂ))
    (hB : SExpr.evalF de (F + 3) c B = (b : ℂ))
    (hK : SExpr.evalF de (F + 3) c K = (k : ℂ)) :
    SExpr.evalF de (F + 4) c (.app "zoneBase" [Z, A, B, K]) = (az : ℂ) := by
  rw [evalF_app_any de (F + 3) c "zoneBase" "zoneBase" _ _ hzb]
  simp only [List.map_cons, List.map_nil, hZ, hA, hB, hK, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append, zbBody]
  exact valN_var _ _ _ _ _ rfl

/-! #### The parsed row -/

def lwZbE : SExpr := .app "zoneBase" [.var "addrZone", .var "wExp", .var "wMul", .var "k"]
def lwZsE : SExpr := .app "zoneStride" [.var "wExp", .var "wMul"]
def lwWE : SExpr := (SExpr.var "wExp").add (.var "wMul")

/-- the cleared word: the lookup-output area `[Ob, Ob + Ow)`, the zone `[Zb, Zb + zoneStride)`,
the control read through `ctrlN` and the machine word given by `Z` -/
def lwClrZc (ctrlN : String) (Zb Ob Ow Z : SExpr) : SExpr :=
  .app "setReg" [.app "setReg" [.app "setReg" [Z, Ob, Ow, .lit 0], Zb, lwZsE, .lit 0],
    .var ctrlN, .lit 1, .lit 1]

def lwPreZc (ctrlN : String) (Zb Ob Ow Z : SExpr) : SExpr :=
  .app "setReg" [lwClrZc ctrlN Zb Ob Ow Z, .var "cb", .app "measLookupAdd" [lwWE, .var "W"],
    .lit 0]

/-- the zone through `zoneBase(addrZone, wExp, wMul, k)` (CainXu2026's source) -/
def lwPreEc (ctrlN : String) (Ob Ow Z : SExpr) : SExpr := lwPreZc ctrlN lwZbE Ob Ow Z

def lwIdxEc (Z : SExpr) : SExpr :=
  ((SExpr.var "tOff").add (.app "getReg" [Z,
    (SExpr.var "eBase").add ((SExpr.var "eWin").mul (.var "wExp")), .var "wExp"])).add
    (((SExpr.lit 2).pow (.var "wExp")).mul (.app "getReg" [Z,
      (SExpr.var "srcBase").add ((SExpr.var "k").mul (.var "wMul")), .var "wMul"]))

def lwQZc (ctrlN : String) (Zb Ob Ow Z : SExpr) : SExpr :=
  .app "setReg" [lwClrZc ctrlN Zb Ob Ow Z, .var "tgtBase", laPcE.mul (.var "pieceLen"),
    .app "runwayLookupAdd" [.var "bits", .var "gSep", .var "pieceLen",
      .app "getReg" [Z, .var "tgtBase", laPcE.mul (.var "pieceLen")], .idx "T" (lwIdxEc Z)]]

def lwQEc (ctrlN : String) (Ob Ow Z : SExpr) : SExpr := lwQZc ctrlN lwZbE Ob Ow Z

/-- GE2021's words: one zone, at `addrZone` -/
def lwClrE : SExpr := lwClrZc "ctrl" (.var "addrZone") laOutE laOutWE (.var "z")
def lwPreE : SExpr := lwPreZc "ctrl" (.var "addrZone") laOutE laOutWE (.var "z")
def lwHI : SExpr := (SExpr.var "cb").add (.app "measLookupAdd" [lwWE, .var "W"])

/-- the names the row's words read, the control through `ctrlN` -/
abbrev lwBindsC (ctrlN : String) (dim wE wM W bits g L sb tg az eb ew k ctrl tv cb : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("wMul", wM), ("W", W), ("bits", bits), ("gSep", g),
    ("pieceLen", L), ("srcBase", sb), ("tgtBase", tg), ("addrZone", az), ("eBase", eb),
    ("eWin", ew), ("k", k), (ctrlN, ctrl), ("tOff", tv), ("cb", cb)]

/-- GE2021's loaded row: its own names, with its lookup-output area -/
abbrev lwBinds (dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("wMul", wM), ("W", W), ("bits", bits), ("gSep", g),
    ("pieceLen", L), ("srcBase", sb), ("tgtBase", tg), ("outBase", ob), ("addrZone", az),
    ("eBase", eb), ("eWin", ew), ("m", m), ("k", k), ("ctrl", ctrl), ("tOff", tv), ("cb", cb)]

section LWValues

variable {dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb : Nat}

theorem lwBinds_sub {cc : Ctx}
    (h : Binds cc (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb)) :
    Binds cc (lwBindsC "ctrl" dim wE wM W bits g L sb tg az eb ew k ctrl tv cb) :=
  fun p hp ↦ h p (by
    simp only [lwBindsC, lwBinds, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    tauto)

section Generic

variable {ctrlN : String}

theorem lwW_valueC (cc : Ctx)
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb))
    (de : DefEnv) (fu : Nat) : SExpr.evalF de fu cc lwWE = ((wE + wM : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "wExp" wE))
    (valN_var _ _ _ _ _ (h.get "wMul" wM))

theorem lwPc_valueC (F : Nat) (cc : Ctx)
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb))
    (hg : 0 < g) :
    SExpr.evalF newDefs (F + 2) cc laPcE = (((bits + g - 1) / g : Nat) : ℂ) :=
  pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup F cc _ _ bits g
    (valN_var _ _ _ _ _ (h.get "bits" bits)) (valN_var _ _ _ _ _ (h.get "gSep" g)) hg

theorem lwZb_valueCD (de : DefEnv) (hzb : ZoneBaseDefs de)
    (F : Nat) (cc : Ctx)
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb)) :
    SExpr.evalF de (F + 4) cc lwZbE = (az : ℂ) :=
  zb_valueD de hzb F cc _ _ _ _ az wE wM k (valN_var _ _ _ _ _ (h.get "addrZone" az))
    (valN_var _ _ _ _ _ (h.get "wExp" wE)) (valN_var _ _ _ _ _ (h.get "wMul" wM))
    (valN_var _ _ _ _ _ (h.get "k" k))

theorem lwZs_valueC (F : Nat) (cc : Ctx)
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb)) :
    SExpr.evalF newDefs (F + 3) cc lwZsE = (lwS wE wM : ℂ) :=
  zs_value F cc _ _ wE wM (valN_var _ _ _ _ _ (h.get "wExp" wE))
    (valN_var _ _ _ _ _ (h.get "wMul" wM))

theorem lwM_valueC (F : Nat) (cc : Ctx)
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb)) :
    SExpr.evalF newDefs (F + 4) cc (.app "measLookupAdd" [lwWE, .var "W"]) =
      ((laM (wE + wM) W : Nat) : ℂ) :=
  measLookupAdd_newA F cc _ _ (appsOf_add2 "wExp" "wMul") (appsOf_var "W")
    (fun f ↦ lwW_valueC cc h _ f)
    (fun f ↦ valN_var _ _ _ _ _ (h.get "W" W))

/-- the cleared word's value, the zone at `Zb` and `Z` read at any fuel from `F` on, in any table
that agrees on the words' defines -/
theorem lwClrZc_valueD (de : DefEnv) (hde : DefAgreeOn newDefs de lwBuild) (F : Nat) (cc : Ctx)
    {Zb Ob Ow Z : SExpr} {z ob zb : Nat}
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF de fu cc Z = (z : ℂ))
    (hOb : SExpr.evalF de (F + 3) cc Ob = (ob : ℂ))
    (hOw : SExpr.evalF de (F + 3) cc Ow = (((bits + g - 1) / g * (L + 1) : Nat) : ℂ))
    (hzb : SExpr.evalF de (F + 4) cc Zb = (zb : ℂ)) :
    SExpr.evalF de (F + 6) cc (lwClrZc ctrlN Zb Ob Ow Z) =
      (lwClrN ((bits + g - 1) / g) L ob zb (lwS wE wM) ctrl z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var de fu cc s x hs
  have hs := (hde _ (by simp [lwBuild, laBuild])).symm.trans new_setReg_lookup
  have hzs : SExpr.evalF de (F + 4) cc lwZsE = (lwS wE wM : ℂ) := by
    rw [lw_ev de hde _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.CallsWithin,
      FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, lwZsE, lwBuild, laBuild]) cc]
    exact lwZs_valueC (F + 1) cc h
  exact setReg_value de hs (F + 5) cc _ _ _ _ _ ctrl 1 1
    (setReg_value de hs (F + 4) cc _ _ _ _ _ zb (lwS wE wM) 0
      (setReg_value de hs (F + 3) cc _ _ _ _ z _ _ 0 (hZ _ (by omega)) hOb hOw
        (evalF_lit_any _ _ _ _)) hzb hzs (evalF_lit_any _ _ _ _))
    (v _ _ (h.get ctrlN ctrl) _) (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)

theorem lwM_valueCD (de : DefEnv) (hde : DefAgreeOn newDefs de lwBuild) (F : Nat) (cc : Ctx)
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb)) :
    SExpr.evalF de (F + 4) cc (.app "measLookupAdd" [lwWE, .var "W"]) =
      ((laM (wE + wM) W : Nat) : ℂ) := by
  rw [lw_ev de hde _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.CallsWithin,
    FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, lwWE, lwBuild, laBuild]) cc]
  exact lwM_valueC F cc h

theorem lwPc_valueCD (de : DefEnv) (hde : DefAgreeOn newDefs de lwBuild) (F : Nat) (cc : Ctx)
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb))
    (hg : 0 < g) :
    SExpr.evalF de (F + 2) cc laPcE = (((bits + g - 1) / g : Nat) : ℂ) := by
  rw [lw_ev de hde _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.CallsWithin,
    FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, laPcE, lwBuild, laBuild]) cc]
  exact lwPc_valueC F cc h hg

theorem lwPreZc_valueD (de : DefEnv) (hde : DefAgreeOn newDefs de lwBuild) (F : Nat) (cc : Ctx)
    {Zb Ob Ow Z : SExpr} {z ob zb : Nat}
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF de fu cc Z = (z : ℂ))
    (hOb : SExpr.evalF de (F + 3) cc Ob = (ob : ℂ))
    (hOw : SExpr.evalF de (F + 3) cc Ow = (((bits + g - 1) / g * (L + 1) : Nat) : ℂ))
    (hzb : SExpr.evalF de (F + 4) cc Zb = (zb : ℂ)) :
    SExpr.evalF de (F + 7) cc (lwPreZc ctrlN Zb Ob Ow Z) =
      (lwPreN ((bits + g - 1) / g) L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W) z : ℂ) :=
  setReg_value de ((hde _ (by simp [lwBuild, laBuild])).symm.trans new_setReg_lookup) (F + 6)
    cc _ _ _ _ _ cb (laM (wE + wM) W) 0 (lwClrZc_valueD de hde F cc h hZ hOb hOw hzb)
    (valN_var _ _ _ _ _ (h.get "cb" cb)) (lwM_valueCD de hde (F + 2) cc h) (evalF_lit_any _ _ _ _)

theorem lwPreEc_valueD (de : DefEnv) (hzb : ZoneBaseDefs de) (hde : DefAgreeOn newDefs de lwBuild)
    (F : Nat) (cc : Ctx) {Ob Ow Z : SExpr} {z ob : Nat}
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF de fu cc Z = (z : ℂ))
    (hOb : SExpr.evalF de (F + 3) cc Ob = (ob : ℂ))
    (hOw : SExpr.evalF de (F + 3) cc Ow = (((bits + g - 1) / g * (L + 1) : Nat) : ℂ)) :
    SExpr.evalF de (F + 7) cc (lwPreEc ctrlN Ob Ow Z) =
      (lwPreN ((bits + g - 1) / g) L ob az (lwS wE wM) ctrl cb
        (laM (wE + wM) W) z : ℂ) :=
  lwPreZc_valueD de hde F cc h hZ hOb hOw (lwZb_valueCD de hzb F cc h)

theorem lwHI_valueCD (de : DefEnv) (hde : DefAgreeOn newDefs de lwBuild) (F : Nat) (cc : Ctx)
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb)) :
    SExpr.evalF de (F + 4) cc lwHI = ((cb + laM (wE + wM) W : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "cb" cb)) (lwM_valueCD de hde F cc h)

/-- the cleared word's value, the zone at `Zb` and `Z` read at any fuel from `F` on -/
theorem lwClrZc_value (F : Nat) (cc : Ctx) {Zb Ob Ow Z : SExpr} {z ob zb : Nat}
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF newDefs fu cc Z = (z : ℂ))
    (hOb : SExpr.evalF newDefs (F + 3) cc Ob = (ob : ℂ))
    (hOw : SExpr.evalF newDefs (F + 3) cc Ow = (((bits + g - 1) / g * (L + 1) : Nat) : ℂ))
    (hzb : SExpr.evalF newDefs (F + 4) cc Zb = (zb : ℂ)) :
    SExpr.evalF newDefs (F + 6) cc (lwClrZc ctrlN Zb Ob Ow Z) =
      (lwClrN ((bits + g - 1) / g) L ob zb (lwS wE wM) ctrl z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  exact setReg_value newDefs new_setReg_lookup (F + 5) cc _ _ _ _ _ ctrl 1 1
    (setReg_value newDefs new_setReg_lookup (F + 4) cc _ _ _ _ _ zb (lwS wE wM) 0
      (setReg_value newDefs new_setReg_lookup (F + 3) cc _ _ _ _ z _ _ 0 (hZ _ (by omega))
        hOb hOw (evalF_lit_any _ _ _ _))
      hzb (lwZs_valueC (F + 1) cc h) (evalF_lit_any _ _ _ _))
    (v _ _ (h.get ctrlN ctrl) _) (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)

theorem lwPreZc_value (F : Nat) (cc : Ctx) {Zb Ob Ow Z : SExpr} {z ob zb : Nat}
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF newDefs fu cc Z = (z : ℂ))
    (hOb : SExpr.evalF newDefs (F + 3) cc Ob = (ob : ℂ))
    (hOw : SExpr.evalF newDefs (F + 3) cc Ow = (((bits + g - 1) / g * (L + 1) : Nat) : ℂ))
    (hzb : SExpr.evalF newDefs (F + 4) cc Zb = (zb : ℂ)) :
    SExpr.evalF newDefs (F + 7) cc (lwPreZc ctrlN Zb Ob Ow Z) =
      (lwPreN ((bits + g - 1) / g) L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W) z : ℂ) :=
  setReg_value newDefs new_setReg_lookup (F + 6) cc _ _ _ _ _ cb (laM (wE + wM) W) 0
    (lwClrZc_value F cc h hZ hOb hOw hzb) (valN_var _ _ _ _ _ (h.get "cb" cb))
    (lwM_valueC (F + 2) cc h)
    (evalF_lit_any _ _ _ _)

theorem lwQZc_valueD (de : DefEnv) (hde : DefAgreeOn newDefs de lwBuild) (F : Nat) (cc : Ctx)
    {Zb Ob Ow Z : SExpr} {z ob zb : Nat} {T : Nat → Nat}
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF de fu cc Z = (z : ℂ))
    (hOb : SExpr.evalF de (F + 3) cc Ob = (ob : ℂ))
    (hOw : SExpr.evalF de (F + 3) cc Ow = (((bits + g - 1) / g * (L + 1) : Nat) : ℂ))
    (hzb : SExpr.evalF de (F + 4) cc Zb = (zb : ℂ)) (hg : 0 < g) :
    SExpr.evalF de (F + 7) cc (lwQZc ctrlN Zb Ob Ow Z) =
      (lwQN ((bits + g - 1) / g) L g tg ob zb (lwS wE wM) ctrl eb ew sb k wE wM tv T z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var de fu cc s x hs
  have hgr := (hde _ (by simp [lwBuild, laBuild])).symm.trans new_getReg_lookup
  have hsr := (hde _ (by simp [lwBuild, laBuild])).symm.trans new_setReg_lookup
  have hT : SExpr.evalF de (F + 5) cc (.idx "T" (lwIdxEc Z)) =
      ((T (tv + getRegN z (eb + ew * wE) wE + 2 ^ wE * getRegN z (sb + k * wM) wM) : Nat) :
        ℂ) := by
    rw [evalF_idx_any]
    unfold lwIdxEc
    rw [valN_toN (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (v _ _ (h.get "tOff" tv) _)
      (getReg_value de hgr (F + 4) cc _ _ _ z (eb + ew * wE) wE
        (hZ _ (by omega))
        (aff_value _ _ _ _ _ _ eb ew wE (h.get "eBase" eb) (h.get "eWin" ew) (h.get "wExp" wE))
        (v _ _ (h.get "wExp" wE) _)))
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (v _ _ (h.get "wExp" wE) _))
        (getReg_value de hgr (F + 4) cc _ _ _ z (sb + k * wM) wM
          (hZ _ (by omega))
          (aff_value _ _ _ _ _ _ sb k wM (h.get "srcBase" sb) (h.get "k" k) (h.get "wMul" wM))
          (v _ _ (h.get "wMul" wM) _))))]
    exact harrT _
  exact setReg_value de hsr (F + 6) cc _ _ _ _ _ tg _ _
    (lwClrZc_valueD de hde F cc h hZ hOb hOw hzb) (v _ _ (h.get "tgtBase" tg) _)
    (evalF_mul_nat _ _ _ _ _ _ _ (lwPc_valueCD de hde (F + 4) cc h hg)
      (v _ _ (h.get "pieceLen" L) _))
    (rla_valueD de (lwBuild_la hde) (F + 3) cc _ _ _ _ _ bits g L _ _ hg
      (v _ _ (h.get "bits" bits) _) (v _ _ (h.get "gSep" g) _) (v _ _ (h.get "pieceLen" L) _)
      (getReg_value de hgr (F + 4) cc _ _ _ z tg _ (hZ _ (by omega))
        (v _ _ (h.get "tgtBase" tg) _)
        (evalF_mul_nat _ _ _ _ _ _ _ (lwPc_valueCD de hde (F + 2) cc h hg)
          (v _ _ (h.get "pieceLen" L) _))) hT)

theorem lwQEc_valueD (de : DefEnv) (hzb : ZoneBaseDefs de) (hde : DefAgreeOn newDefs de lwBuild)
    (F : Nat) (cc : Ctx) {Ob Ow Z : SExpr} {z ob : Nat} {T : Nat → Nat}
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF de fu cc Z = (z : ℂ))
    (hOb : SExpr.evalF de (F + 3) cc Ob = (ob : ℂ))
    (hOw : SExpr.evalF de (F + 3) cc Ow = (((bits + g - 1) / g * (L + 1) : Nat) : ℂ))
    (hg : 0 < g) :
    SExpr.evalF de (F + 7) cc (lwQEc ctrlN Ob Ow Z) =
      (lwQN ((bits + g - 1) / g) L g tg ob az (lwS wE wM) ctrl eb ew sb k wE
        wM tv T z : ℂ) :=
  lwQZc_valueD de hde F cc h harrT hZ hOb hOw (lwZb_valueCD de hzb F cc h) hg

theorem lwHI_valueC (F : Nat) (cc : Ctx)
    (h : Binds cc (lwBindsC ctrlN dim wE wM W bits g L sb tg az eb ew k ctrl tv cb)) :
    SExpr.evalF newDefs (F + 4) cc lwHI = ((cb + laM (wE + wM) W : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "cb" cb)) (lwM_valueC F cc h)

end Generic

theorem lwW_value (cc : Ctx)
    (h : Binds cc (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb)) (de : DefEnv)
    (fu : Nat) : SExpr.evalF de fu cc lwWE = ((wE + wM : Nat) : ℂ) :=
  lwW_valueC cc (lwBinds_sub h) de fu

theorem lwPc_value (F : Nat) (cc : Ctx)
    (h : Binds cc (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb)) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 2) cc laPcE = (((bits + g - 1) / g : Nat) : ℂ) :=
  lwPc_valueC F cc (lwBinds_sub h) hg

theorem lwZs_value (F : Nat) (cc : Ctx)
    (h : Binds cc (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb)) :
    SExpr.evalF newDefs (F + 3) cc lwZsE = (lwS wE wM : ℂ) :=
  lwZs_valueC F cc (lwBinds_sub h)

/-- GE2021's lookup-output area, `outBase` and `outWidth(bits, gSep, pieceLen)` -/
theorem lwOut_value (F : Nat) (cc : Ctx)
    (h : Binds cc (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb)) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 3) cc laOutE = (ob : ℂ) ∧
      SExpr.evalF newDefs (F + 3) cc laOutWE = (((bits + g - 1) / g * (L + 1) : Nat) : ℂ) :=
  ⟨valN_var _ _ _ _ _ (h.get "outBase" ob),
    slotWidth_value newDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
      new_ceilDiv_lookup F cc _ _ _ bits g L (valN_var _ _ _ _ _ (h.get "bits" bits))
      (valN_var _ _ _ _ _ (h.get "gSep" g)) (valN_var _ _ _ _ _ (h.get "pieceLen" L)) hg⟩

theorem lwClrE_value (F : Nat) (cc : Ctx) {z : Nat}
    (h : Binds cc (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 6) cc lwClrE =
      (lwClrN ((bits + g - 1) / g) L ob az (lwS wE wM) ctrl z : ℂ) :=
  lwClrZc_value F cc (lwBinds_sub h) (fun _ _ ↦ valN_var _ _ _ _ _ hz)
    (lwOut_value F cc h hg).1 (lwOut_value F cc h hg).2 (valN_var _ _ _ _ _ (h.get "addrZone" az))

theorem lwPreE_value (F : Nat) (cc : Ctx) {z : Nat}
    (h : Binds cc (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 7) cc lwPreE =
      (lwPreN ((bits + g - 1) / g) L ob az (lwS wE wM) ctrl cb (laM (wE + wM) W) z : ℂ) :=
  lwPreZc_value F cc (lwBinds_sub h) (fun _ _ ↦ valN_var _ _ _ _ _ hz)
    (lwOut_value F cc h hg).1 (lwOut_value F cc h hg).2 (valN_var _ _ _ _ _ (h.get "addrZone" az))

theorem lwHI_value (F : Nat) (cc : Ctx)
    (h : Binds cc (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb)) :
    SExpr.evalF newDefs (F + 4) cc lwHI = ((cb + laM (wE + wM) W : Nat) : ℂ) :=
  lwHI_valueC F cc (lwBinds_sub h)

end LWValues

#verify_clean lwBinds_sub
#verify_clean lwBuild_closed
#verify_clean lwClrZc_valueD
#verify_clean lwPreZc_valueD
#verify_clean lwQZc_valueD
#verify_clean lwPreEc_valueD
#verify_clean lwQEc_valueD
#verify_clean lwHI_valueCD

#verify_clean zb_valueD

end GEFullStatePilot
