import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MultiplyAddWords

/-!
# The parsed row words of `gMultiplyAddRwLoaded`

This module states the words of the `gMultiplyAddRwLoaded` row. Canonical-table defines are called with
their argument values (`app_lits`, `ge_call`); the row's words are the target, source and cleared words
(`maTgE`, `maSrE`, `maClrEc`), the input and output (`maPreEc`, `maQEc`, `maHI`) and the binding lists
(`maBinds`, `maBindsC`, `zoneBindsC`). It also proves `GEWordContract.Binds.mono`: a context binding a
list binds every sublist.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### `gMultiplyAddRwLoaded`: the parsed row -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs)
open GEWordContract
open Matrix

/-! #### Canonical-table defines, called with their argument values -/

/-- an application depends only on its arguments' values -/
theorem app_lits (de : DefEnv) (f : Nat) (c : Ctx) (nm : String) (args : List SExpr)
    (vs : List Nat) (h : args.map (SExpr.evalF de f c) = vs.map (fun v ↦ ((v : Nat) : ℂ))) :
    SExpr.evalF de (f + 1) c (.app nm args) =
      SExpr.evalF de (f + 1) c (.app nm (vs.map SExpr.lit)) := by
  have hl : (vs.map SExpr.lit).map (SExpr.evalF de f c) = vs.map (fun v ↦ ((v : Nat) : ℂ)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun v _ ↦ evalF_lit_any de f c v)
  rw [FormalRV.QParamSpec.QParamSpec.DefCongr.evalF_app_unfold,
    FormalRV.QParamSpec.QParamSpec.DefCongr.evalF_app_unfold, h, hl]

/-- a define both tables share, over a closed name set, at literal arguments -/
theorem ge_call (S : List String) (hag : DefAgreeOn geDefs newDefs S)
    (hcl : DefClosedOn geDefs S) {nm : String} (hnm : nm ∈ S) (f : Nat) (c : Ctx)
    (args : List SExpr) (vs : List Nat)
    (h : args.map (SExpr.evalF newDefs f c) = vs.map (fun v ↦ ((v : Nat) : ℂ))) :
    SExpr.evalF newDefs (f + 1) c (.app nm args) =
      SExpr.evalF geDefs (f + 1) c (.app nm (vs.map SExpr.lit)) := by
  rw [app_lits newDefs f c nm args vs h]
  refine (evalF_defEnv_congr geDefs newDefs S hag hcl (f + 1) _ ?_ c).symm
  intro x hx
  simp only [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, List.map_map,
    List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact hnm
  · simp [Function.comp_def, FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf] at hx

/-! #### The parsed row -/

def maTgE : SExpr :=
  (SExpr.var "pBase").add (((((SExpr.var "m").add (.var "pass")).add (.lit 1)).mod (.lit 2)).mul
    ((SExpr.var "wBase").sub (.var "pBase")))

def maSrE : SExpr :=
  (SExpr.var "pBase").add ((((SExpr.var "m").add (.var "pass")).mod (.lit 2)).mul
    ((SExpr.var "wBase").sub (.var "pBase")))

def maNZE : SExpr := (SExpr.var "numWinMul").mul (.app "zoneStride" [.var "wExp", .var "wMul"])
def maNRE : SExpr := (SExpr.var "numWinMul").mul (.app "measLookupAdd" [lwWE, .var "W"])

/-- the cleared word, the control read through `ctrlN` and the machine word given by `Z` -/
def maClrEc (ctrlN : String) (Z : SExpr) : SExpr :=
  .app "setReg" [.app "setReg" [.app "setReg" [.app "setReg" [Z,
    (SExpr.var "pBase").add (.var "bits"), (SExpr.var "bits").add (.lit 1), .lit 0],
    (SExpr.var "wBase").add (.var "bits"), (SExpr.var "bits").add (.lit 1), .lit 0],
    .var "addrZone", maNZE, .lit 0], .var ctrlN, .lit 1, .lit 1]

def maPreEc (ctrlN : String) (Z : SExpr) : SExpr :=
  .app "setReg" [maClrEc ctrlN Z, .var "cb", maNRE, .lit 0]

def maGpsArgsc (Z : SExpr) : List SExpr :=
  [.var "wExp", .var "wMul", .app "getReg" [Z, maSrE, .var "bits"],
    .app "getReg" [Z, (SExpr.var "eBase").add ((SExpr.var "eWin").mul (.var "wExp")),
      .var "wExp"], .var "m", .var "pass", .var "numWinMul", .var "tSize"]

def maValEc (Z : SExpr) : SExpr :=
  ((SExpr.app "getReg" [Z, maTgE, .var "bits"]).add (.app "gePassSum" (maGpsArgsc Z))).mod
    ((SExpr.lit 2).pow (.var "bits"))

def maQEc (ctrlN : String) (Z : SExpr) : SExpr :=
  .app "setReg" [maClrEc ctrlN Z, maTgE, .var "bits", maValEc Z]

def maHI : SExpr := (SExpr.var "cb").add maNRE

abbrev maBinds (dim wE wM W bits g L pb wb az eb ew m pass nWin nW tSize ctrl cb : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("wMul", wM), ("W", W), ("bits", bits), ("gSep", g),
    ("pieceLen", L), ("pBase", pb), ("wBase", wb), ("addrZone", az), ("eBase", eb),
    ("eWin", ew), ("m", m), ("pass", pass), ("numWin", nWin), ("numWinMul", nW),
    ("tSize", tSize), ("ctrl", ctrl), ("cb", cb)]

/-- the names the row's words read, the control through `ctrlN` -/
abbrev maBindsC (ctrlN : String) (dim wE wM W bits g L pb wb az eb ew m pass nW tSize ctrl cb :
    Nat) : List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("wMul", wM), ("W", W), ("bits", bits), ("gSep", g),
    ("pieceLen", L), ("pBase", pb), ("wBase", wb), ("addrZone", az), ("eBase", eb),
    ("eWin", ew), ("m", m), ("pass", pass), ("numWinMul", nW), ("tSize", tSize),
    (ctrlN, ctrl), ("cb", cb)]

/-- a context binding a list binds every sublist -/
theorem _root_.GEWordContract.Binds.mono {c : Ctx} {xs ys : List (String × Nat)} (h : Binds c ys)
    (hs : ∀ p ∈ xs, p ∈ ys) : Binds c xs :=
  fun p hp ↦ h p (hs p hp)

/-- the lookups the clears and the zone size read -/
abbrev zoneBindsC (ctrlN : String) (wE wM bits pb wb az nW ctrl : Nat) : List (String × Nat) :=
  [("wExp", wE), ("wMul", wM), ("bits", bits), ("pBase", pb), ("wBase", wb), ("addrZone", az),
    ("numWinMul", nW), (ctrlN, ctrl)]

section MAValues

variable {dim wE wM W bits g L pb wb az eb ew m pass nWin nW tSize ctrl cb : Nat}

theorem maBinds_sub {cc : Ctx}
    (h : Binds cc (maBinds dim wE wM W bits g L pb wb az eb ew m pass nWin nW tSize ctrl cb)) :
    Binds cc (maBindsC "ctrl" dim wE wM W bits g L pb wb az eb ew m pass nW tSize ctrl cb) :=
  h.mono (by simp)

section Generic

variable {ctrlN : String}

theorem maTg_valueC (fu : Nat) (cc : Ctx)
    (h : Binds cc (maBindsC ctrlN dim wE wM W bits g L pb wb az eb ew m pass nW tSize ctrl cb))
    (hpw : pb ≤ wb) :
    SExpr.evalF newDefs fu cc maTgE = ((pb + ((m + pass + 1) % 2) * (wb - pb) : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "pBase" pb)) (evalF_mul_nat _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (h.get "m" m)) (valN_var _ _ _ _ _ (h.get "pass" pass)))
      (evalF_lit_any _ _ _ _)) (evalF_lit_any _ _ _ _) (by norm_num))
    (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "wBase" wb))
      (valN_var _ _ _ _ _ (h.get "pBase" pb)) hpw))

theorem maSr_valueC (fu : Nat) (cc : Ctx)
    (h : Binds cc (maBindsC ctrlN dim wE wM W bits g L pb wb az eb ew m pass nW tSize ctrl cb))
    (hpw : pb ≤ wb) :
    SExpr.evalF newDefs fu cc maSrE = ((pb + ((m + pass) % 2) * (wb - pb) : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "pBase" pb)) (evalF_mul_nat _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (h.get "m" m)) (valN_var _ _ _ _ _ (h.get "pass" pass)))
      (evalF_lit_any _ _ _ _) (by norm_num))
    (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "wBase" wb))
      (valN_var _ _ _ _ _ (h.get "pBase" pb)) hpw))

theorem maW_value (cc : Ctx) (hE : cc.lookupVar "wExp" = (wE : ℂ))
    (hM : cc.lookupVar "wMul" = (wM : ℂ)) (de : DefEnv) (fu : Nat) :
    SExpr.evalF de fu cc lwWE = ((wE + wM : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hE) (valN_var _ _ _ _ _ hM)

theorem maNZ_value (F : Nat) (cc : Ctx) (hn : cc.lookupVar "numWinMul" = (nW : ℂ))
    (hE : cc.lookupVar "wExp" = (wE : ℂ)) (hM : cc.lookupVar "wMul" = (wM : ℂ)) :
    SExpr.evalF newDefs (F + 3) cc maNZE = ((nW * lwS wE wM : Nat) : ℂ) :=
  evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hn)
    (zs_value F cc _ _ wE wM (valN_var _ _ _ _ _ hE) (valN_var _ _ _ _ _ hM))

theorem maNR_valueC (F : Nat) (cc : Ctx)
    (h : Binds cc (maBindsC ctrlN dim wE wM W bits g L pb wb az eb ew m pass nW tSize ctrl cb)) :
    SExpr.evalF newDefs (F + 4) cc maNRE = ((nW * laM (wE + wM) W : Nat) : ℂ) :=
  evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "numWinMul" nW))
    (measLookupAdd_newA F cc _ _ (appsOf_add2 "wExp" "wMul") (appsOf_var "W")
      (fun f ↦ maW_value cc (h.get "wExp" wE) (h.get "wMul" wM) _ f)
      (fun f ↦ valN_var _ _ _ _ _ (h.get "W" W)))

theorem maNZ_valueD (de : DefEnv) (hde : DefAgreeOn newDefs de lwBuild) (F : Nat) (cc : Ctx)
    (hn : cc.lookupVar "numWinMul" = (nW : ℂ)) (hE : cc.lookupVar "wExp" = (wE : ℂ))
    (hM : cc.lookupVar "wMul" = (wM : ℂ)) :
    SExpr.evalF de (F + 3) cc maNZE = ((nW * lwS wE wM : Nat) : ℂ) := by
  rw [lw_ev de hde _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.CallsWithin,
    FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, maNZE, lwBuild, laBuild]) cc]
  exact maNZ_value F cc hn hE hM

theorem maNR_valueCD (de : DefEnv) (hde : DefAgreeOn newDefs de lwBuild) (F : Nat) (cc : Ctx)
    (h : Binds cc (maBindsC ctrlN dim wE wM W bits g L pb wb az eb ew m pass nW tSize ctrl cb)) :
    SExpr.evalF de (F + 4) cc maNRE = ((nW * laM (wE + wM) W : Nat) : ℂ) := by
  rw [lw_ev de hde _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.CallsWithin,
    FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, maNRE, lwWE, lwBuild, laBuild]) cc]
  exact maNR_valueC F cc h

/-- the cleared word's value, `Z` read at any fuel from `F` on, in any table that agrees on the
words' defines -/
theorem maClrEc_valueD (de : DefEnv) (hde : DefAgreeOn newDefs de lwBuild) (F : Nat) (cc : Ctx)
    {Z : SExpr} {z : Nat} (h : Binds cc (zoneBindsC ctrlN wE wM bits pb wb az nW ctrl))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF de fu cc Z = (z : ℂ)) :
    SExpr.evalF de (F + 6) cc (maClrEc ctrlN Z) =
      (maClrN bits pb wb az (nW * lwS wE wM) ctrl z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var de fu cc s x hs
  have hs := (hde _ (by simp [lwBuild, laBuild])).symm.trans new_setReg_lookup
  exact setReg_value de hs (F + 5) cc _ _ _ _ _ ctrl 1 1
    (setReg_value de hs (F + 4) cc _ _ _ _ _ az (nW * lwS wE wM) 0
      (setReg_value de hs (F + 3) cc _ _ _ _ _ (wb + bits) (bits + 1) 0
        (setReg_value de hs (F + 2) cc _ _ _ _ z (pb + bits) (bits + 1) 0
          (hZ _ (by omega)) (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (h.get "pBase" pb) _)
            (v _ _ (h.get "bits" bits) _))
          (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (h.get "bits" bits) _) (evalF_lit_any _ _ _ _))
          (evalF_lit_any _ _ _ _))
        (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (h.get "wBase" wb) _) (v _ _ (h.get "bits" bits) _))
        (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (h.get "bits" bits) _) (evalF_lit_any _ _ _ _))
        (evalF_lit_any _ _ _ _))
      (v _ _ (h.get "addrZone" az) _) (maNZ_valueD de hde (F + 1) cc (h.get "numWinMul" nW)
        (h.get "wExp" wE) (h.get "wMul" wM)) (evalF_lit_any _ _ _ _))
    (v _ _ (h.get ctrlN ctrl) _) (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)

theorem maPreEc_valueD (de : DefEnv) (hde : DefAgreeOn newDefs de lwBuild) (F : Nat) (cc : Ctx)
    {Z : SExpr} {z : Nat}
    (h : Binds cc (maBindsC ctrlN dim wE wM W bits g L pb wb az eb ew m pass nW tSize ctrl cb))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF de fu cc Z = (z : ℂ)) :
    SExpr.evalF de (F + 7) cc (maPreEc ctrlN Z) =
      (maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W) z : ℂ) :=
  setReg_value de ((hde _ (by simp [lwBuild, laBuild])).symm.trans new_setReg_lookup) (F + 6)
    cc _ _ _ _ _ cb (nW * laM (wE + wM) W) 0 (maClrEc_valueD de hde F cc (h.mono (by simp)) hZ)
    (valN_var _ _ _ _ _ (h.get "cb" cb)) (maNR_valueCD de hde (F + 2) cc h) (evalF_lit_any _ _ _ _)

theorem maHI_valueCD (de : DefEnv) (hde : DefAgreeOn newDefs de lwBuild) (F : Nat) (cc : Ctx)
    (h : Binds cc (maBindsC ctrlN dim wE wM W bits g L pb wb az eb ew m pass nW tSize ctrl cb)) :
    SExpr.evalF de (F + 4) cc maHI = ((cb + nW * laM (wE + wM) W : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "cb" cb)) (maNR_valueCD de hde F cc h)

theorem maHI_valueC (F : Nat) (cc : Ctx)
    (h : Binds cc (maBindsC ctrlN dim wE wM W bits g L pb wb az eb ew m pass nW tSize ctrl cb)) :
    SExpr.evalF newDefs (F + 4) cc maHI = ((cb + nW * laM (wE + wM) W : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "cb" cb)) (maNR_valueC F cc h)

end Generic

theorem maTg_value (fu : Nat) (cc : Ctx)
    (h : Binds cc (maBinds dim wE wM W bits g L pb wb az eb ew m pass nWin nW tSize ctrl cb))
    (hpw : pb ≤ wb) :
    SExpr.evalF newDefs fu cc maTgE = ((pb + ((m + pass + 1) % 2) * (wb - pb) : Nat) : ℂ) :=
  maTg_valueC fu cc (maBinds_sub h) hpw

theorem maSr_value (fu : Nat) (cc : Ctx)
    (h : Binds cc (maBinds dim wE wM W bits g L pb wb az eb ew m pass nWin nW tSize ctrl cb))
    (hpw : pb ≤ wb) :
    SExpr.evalF newDefs fu cc maSrE = ((pb + ((m + pass) % 2) * (wb - pb) : Nat) : ℂ) :=
  maSr_valueC fu cc (maBinds_sub h) hpw

end MAValues

#verify_clean maBinds_sub
#verify_clean maClrEc_valueD
#verify_clean maPreEc_valueD
#verify_clean maHI_valueCD

end GEFullStatePilot
