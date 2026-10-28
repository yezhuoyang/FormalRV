import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LookupAddChain

/-!
# The parsed row of `gLaRunwayAt`

This module parses the `gLaRunwayAt` gadget of `GE2021.prog` (`newLA`) and states its row. It reads the
lookup-add's record count through the source's own evaluation lemma (`measLookupAdd_new`), pins the
`runwayLookupAdd` define (`new_rla_lookup`) and the defines the words read (`laBuild`, `la_ev`), and
defines the cleared, input and output words (`laClrE`, `laPreE`, `laQE`) with the row's binders, assumes
and ensures (`la_binders`, `la_assumes`, `la_ensures`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### `gLaRunwayAt`: the parsed row, the parsed call and its action -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr)
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some arrAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets geDefs)
open GEWordContract
open Matrix

qparmspec_def newLA from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gLaRunwayAt"

/-! #### The record count, read through the source's own evaluation lemma -/

def laNames : List String :=
  ["measLookupAdd", "measQROM", "measUnlookup", "measPPRelease", "toffPP", "halfLo", "halfHi"]

def geMLABody : SExpr :=
  .add (.app "measQROM" [.var "w"]) (.app "measUnlookup" [.var "W", .var "w"])

def geMQBody : SExpr := .sub (.pow (.lit 2) (.var "d")) (.lit 1)

def geMUBody : SExpr :=
  .add (.add (.var "W") (.app "measPPRelease" [.app "halfLo" [.var "w"]]))
    (.app "measPPRelease" [.app "halfHi" [.var "w"]])

def geMPBody : SExpr := .app "toffPP" [.var "k"]

def geTPBody : SExpr := .sub (.sub (.pow (.lit 2) (.var "k")) (.var "k")) (.lit 1)

theorem ge_measLookupAdd_lookup : geDefs.find? (fun p => p.1 == "measLookupAdd") =
    some ("measLookupAdd", { params := ["w", "W"], body := geMLABody }) := rfl

theorem ge_measQROM_lookup : geDefs.find? (fun p => p.1 == "measQROM") =
    some ("measQROM", { params := ["d"], body := geMQBody }) := rfl

theorem ge_measUnlookup_lookup : geDefs.find? (fun p => p.1 == "measUnlookup") =
    some ("measUnlookup", { params := ["W", "w"], body := geMUBody }) := rfl

theorem ge_measPPRelease_lookup : geDefs.find? (fun p => p.1 == "measPPRelease") =
    some ("measPPRelease", { params := ["k"], body := geMPBody }) := rfl

theorem ge_toffPP_lookup : geDefs.find? (fun p => p.1 == "toffPP") =
    some ("toffPP", { params := ["k"], body := geTPBody }) := rfl

theorem la_agree : DefAgreeOn geDefs newDefs laNames := by
  intro nm hnm
  simp only [laNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem la_closed : DefClosedOn geDefs laNames := by
  intro nm hnm d hd x hx
  simp only [laNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ge_measLookupAdd_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, geMLABody, laNames]
  · rw [ge_measQROM_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, geMQBody]
  · rw [ge_measUnlookup_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, geMUBody, laNames]
  · rw [ge_measPPRelease_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, geMPBody, laNames]
  · rw [ge_toffPP_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, geTPBody]
  · rw [ge_halfLo_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf]
  · rw [ge_halfHi_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf]

/-- the lookup-add's record count at any argument expressions that call no define -/
theorem measLookupAdd_newA (F : Nat) (cc : Ctx) (A B : SExpr) {w W : Nat}
    (hsA : FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf A = [])
    (hsB : FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf B = [])
    (hA : ∀ f, SExpr.evalF geDefs f cc A = (w : ℂ))
    (hB : ∀ f, SExpr.evalF geDefs f cc B = (W : ℂ)) :
    SExpr.evalF newDefs (F + 4) cc (.app "measLookupAdd" [A, B]) = ((laM w W : Nat) : ℂ) := by
  rw [(evalF_defEnv_congr geDefs newDefs laNames la_agree la_closed (F + 4) _
    (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.CallsWithin,
      FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, hsA, hsB, laNames]) cc).symm]
  exact FormalRV.Audit.GidneyEkera2021.ResourceProof.measLookupAdd_value F cc _ _ w W hA hB

theorem measLookupAdd_new (F : Nat) (cc : Ctx) {w W : Nat} (hw : cc.lookupVar "w" = (w : ℂ))
    (hW : cc.lookupVar "W" = (W : ℂ)) :
    SExpr.evalF newDefs (F + 4) cc (.app "measLookupAdd" [.var "w", .var "W"]) =
      ((laM w W : Nat) : ℂ) :=
  measLookupAdd_newA F cc _ _ (appsOf_var "w") (appsOf_var "W") (fun _ ↦ valN_var _ _ _ _ _ hw)
    (fun _ ↦ valN_var _ _ _ _ _ hW)

/-! #### `runwayLookupAdd` -/

def rlaTerm : SExpr :=
  SExpr.mul (SExpr.mod (SExpr.add
      (SExpr.mod (SExpr.fdiv (.var "x")
          (SExpr.pow (.lit 2) (SExpr.mul (.var "p") (.var "pieceLen"))))
        (SExpr.pow (.lit 2) (.var "pieceLen")))
      (SExpr.mod (SExpr.fdiv (.var "y") (SExpr.pow (.lit 2) (SExpr.mul (.var "p") (.var "gSep"))))
        (SExpr.pow (.lit 2) (.var "gSep"))))
    (SExpr.pow (.lit 2) (.var "pieceLen")))
    (SExpr.pow (.lit 2) (SExpr.mul (.var "p") (.var "pieceLen")))

def rlaBody : SExpr := .sum "p" (.app "pieceCount" [.var "bits", .var "gSep"]) rlaTerm

def rlaParams : List String := ["bits", "gSep", "pieceLen", "x", "y"]

theorem new_rla_lookup : newDefs.find? (fun p => p.1 == "runwayLookupAdd") =
    some ("runwayLookupAdd", { params := rlaParams, body := rlaBody }) := rfl

/-! #### The words' defines, in any table that agrees on them -/

/-- the defines the lookup-add's words read besides the machine word they are given -/
def laBuild : List String :=
  ["setReg", "getReg", "ceilDiv", "pieceCount", "halfLo", "halfHi", "runwayLookupAdd",
    "measQROM", "toffPP", "measPPRelease", "measUnlookup", "measLookupAdd"]

theorem laBuild_closed : DefClosedOn newDefs laBuild := by
  intro nm hnm d hd
  simp only [laBuild, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (conv at hd => lhs; whnf) <;> cases hd <;>
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, laBuild]

/-- a closed word reads the same in any table that agrees on `laBuild` -/
theorem la_ev (de : DefEnv) (hde : DefAgreeOn newDefs de laBuild) (fuel : Nat) (e : SExpr)
    (he : FormalRV.QParamSpec.QParamSpec.DefCongr.CallsWithin laBuild e) (cc : Ctx) :
    SExpr.evalF de fuel cc e = SExpr.evalF newDefs fuel cc e :=
  (evalF_defEnv_congr newDefs de laBuild hde laBuild_closed fuel e he cc).symm

theorem rla_valueD (de : DefEnv) (hde : DefAgreeOn newDefs de laBuild) (F : Nat) (c : Ctx)
    (A1 A2 A3 A4 A5 : SExpr) (bits g L x y : Nat)
    (hg : 0 < g) (h1 : SExpr.evalF de (F + 2) c A1 = (bits : ℂ))
    (h2 : SExpr.evalF de (F + 2) c A2 = (g : ℂ))
    (h3 : SExpr.evalF de (F + 2) c A3 = (L : ℂ))
    (h4 : SExpr.evalF de (F + 2) c A4 = (x : ℂ))
    (h5 : SExpr.evalF de (F + 2) c A5 = (y : ℂ)) :
    SExpr.evalF de (F + 3) c (.app "runwayLookupAdd" [A1, A2, A3, A4, A5]) =
      (rlaN ((bits + g - 1) / g) L g x y : ℂ) := by
  rw [evalF_app_any de (F + 2) c "runwayLookupAdd" "runwayLookupAdd" _ _
    ((hde _ (by simp [laBuild])).symm.trans new_rla_lookup)]
  simp only [List.map_cons, List.map_nil, h1, h2, h3, h4, h5, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append, rlaParams, rlaBody]
  set c' : Ctx := { c with vars := [("bits", (bits : ℂ)), ("gSep", (g : ℂ)),
    ("pieceLen", (L : ℂ)), ("x", (x : ℂ)), ("y", (y : ℂ))] ++ c.vars }
  refine (evalF_sum_nat de (F + 2) c' "p" _ _ ((bits + g - 1) / g)
    (fun p ↦ ((x / 2 ^ (p * L)) % 2 ^ L + (y / 2 ^ (p * g)) % 2 ^ g) % 2 ^ L * 2 ^ (p * L))
    (valN_toN (pieceCount_value de ((hde _ (by simp [laBuild])).symm.trans new_pieceCount_lookup)
      ((hde _ (by simp [laBuild])).symm.trans new_ceilDiv_lookup) F c' _ _ bits g
      (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) hg)) (fun p _ ↦ ?_)).trans rfl
  have vr : ∀ (s : String) (v : Nat), (c'.withVar "p" (p : ℂ)).lookupVar s = (v : ℂ) →
      SExpr.evalF de (F + 2) (c'.withVar "p" (p : ℂ)) (.var s) = (v : ℂ) :=
    fun s v h ↦ valN_var _ _ _ _ _ h
  have hp := vr "p" p (lookupVar_withVar_shadows _ _ _)
  have hL := vr "pieceLen" L (lk_ne _ (by decide) rfl)
  have hgg := vr "gSep" g (lk_ne _ (by decide) rfl)
  have p2 : ∀ (e : SExpr) (k : Nat),
      SExpr.evalF de (F + 2) (c'.withVar "p" (p : ℂ)) e = (k : ℂ) →
      SExpr.evalF de (F + 2) (c'.withVar "p" (p : ℂ)) ((SExpr.lit 2).pow e) =
        ((2 ^ k : Nat) : ℂ) :=
    fun e k hk ↦ valN_pow _ _ _ _ _ 2 k (evalF_lit_any _ _ _ _) hk
  exact evalF_mul_nat _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_mod _ _ _ _ _ _ _ (valN_fdiv _ _ _ _ _ _ _ (vr "x" x (lk_ne _ (by decide) rfl))
        (p2 _ _ (evalF_mul_nat _ _ _ _ _ _ _ hp hL)) (Nat.two_pow_pos _)) (p2 _ _ hL)
        (Nat.two_pow_pos _))
      (valN_mod _ _ _ _ _ _ _ (valN_fdiv _ _ _ _ _ _ _ (vr "y" y (lk_ne _ (by decide) rfl))
        (p2 _ _ (evalF_mul_nat _ _ _ _ _ _ _ hp hgg)) (Nat.two_pow_pos _)) (p2 _ _ hgg)
        (Nat.two_pow_pos _)))
      (p2 _ _ hL) (Nat.two_pow_pos _))
    (p2 _ _ (evalF_mul_nat _ _ _ _ _ _ _ hp hL))

/-! #### The parsed row -/

def laPcE : SExpr := .app "pieceCount" [.var "bits", .var "gSep"]

/-- the cleared word: the lookup-output area `[Ob, Ob + Ow)`, the control read through `ctrlN`
and the machine word given by `Z` -/
def laClrEc (ctrlN : String) (Ob Ow Z : SExpr) : SExpr :=
  .app "setReg" [.app "setReg" [.app "setReg" [.app "setReg" [.app "setReg" [Z, Ob, Ow, .lit 0],
    .var "ancBase", .var "w", .lit 0],
    .var "ppLow", (SExpr.lit 2).pow (.app "halfLo" [.var "w"]), .lit 0],
    .var "ppHigh", (SExpr.lit 2).pow (.app "halfHi" [.var "w"]), .lit 0], .var ctrlN, .lit 1,
    .lit 1]

def laPreEc (ctrlN : String) (Ob Ow Z : SExpr) : SExpr :=
  .app "setReg" [laClrEc ctrlN Ob Ow Z, .var "cb", .app "measLookupAdd" [.var "w", .var "W"],
    .lit 0]

def laQEc (ctrlN : String) (Ob Ow Z : SExpr) : SExpr :=
  .app "setReg" [laClrEc ctrlN Ob Ow Z, .var "runBase", laPcE.mul (.var "pieceLen"),
    .app "runwayLookupAdd" [.var "bits", .var "gSep", .var "pieceLen",
      .app "getReg" [Z, .var "runBase", laPcE.mul (.var "pieceLen")],
      .idx "T" ((SExpr.var "tOff").add (.app "getReg" [Z, .var "addrBase", .var "w"]))]]

/-- GE2021's lookup-output area: `outBase`, `outWidth(bits, gSep, pieceLen)` wide -/
def laOutE : SExpr := .var "outBase"
def laOutWE : SExpr := .app "outWidth" [.var "bits", .var "gSep", .var "pieceLen"]

def laClrE : SExpr := laClrEc "ctrl" laOutE laOutWE (.var "z")
def laPreE : SExpr := laPreEc "ctrl" laOutE laOutWE (.var "z")
def laQE : SExpr := laQEc "ctrl" laOutE laOutWE (.var "z")

def laHI : SExpr := (SExpr.var "cb").add (.app "measLookupAdd" [.var "w", .var "W"])

theorem la_binders : newLA.binders = [("α", none)] := rfl
theorem la_assumes : newLA.assumes = some { ket := fullKet laPreE } := rfl
theorem la_ensures : newLA.ensures = some { ket := gapKet (.var "cb") laHI laQE } := rfl

abbrev laBindsN (ctrlN : String) (dim w W bits g L ab anc pl ph rb ctrl tv cb : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("w", w), ("W", W), ("bits", bits), ("gSep", g), ("pieceLen", L),
    ("addrBase", ab), ("ancBase", anc), ("ppLow", pl), ("ppHigh", ph), ("runBase", rb),
    (ctrlN, ctrl), ("tOff", tv), ("cb", cb)]

/-- GE2021's row also names its lookup-output area -/
abbrev laBinds (dim w W bits g L ab anc pl ph rb ob ctrl tv cb : Nat) : List (String × Nat) :=
  laBindsN "ctrl" dim w W bits g L ab anc pl ph rb ctrl tv cb ++ [("outBase", ob)]

theorem laBinds_sub {cc : Ctx} {dim w W bits g L ab anc pl ph rb ob ctrl tv cb : Nat}
    (h : Binds cc (laBinds dim w W bits g L ab anc pl ph rb ob ctrl tv cb)) :
    Binds cc (laBindsN "ctrl" dim w W bits g L ab anc pl ph rb ctrl tv cb) :=
  fun p hp ↦ h p (List.mem_append_left _ hp)

/-- the control's name is none of the row's other names, nor a name its words bind -/
def LAName (ctrlN : String) : Prop :=
  ctrlN ∉ ["dim", "w", "W", "bits", "gSep", "pieceLen", "addrBase", "ancBase", "ppLow",
    "ppHigh", "runBase", "tOff", "cb", "z", "a", "i", "lo", "p", "x", "y"]

theorem laName_ctrl : LAName "ctrl" := by
  unfold LAName; decide

theorem laBindsN_nodup {ctrlN : String} (hN : LAName ctrlN)
    (dim w W bits g L ab anc pl ph rb ctrl tv cb : Nat) :
    ((laBindsN ctrlN dim w W bits g L ab anc pl ph rb ctrl tv cb).map Prod.fst).Nodup := by
  unfold LAName at hN
  simp only [laBindsN, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, List.nodup_nil, or_false] at hN ⊢
  simp only [eq_comm (b := ctrlN)] at hN ⊢
  simp_all (config := { decide := true })

theorem laPc_valueD (de : DefEnv) (hde : DefAgreeOn newDefs de laBuild) (F : Nat) (cc : Ctx)
    {ctrlN : String} {dim w W bits g L ab anc pl ph rb ctrl tv cb : Nat}
    (h : Binds cc (laBindsN ctrlN dim w W bits g L ab anc pl ph rb ctrl tv cb)) (hg : 0 < g) :
    SExpr.evalF de (F + 2) cc laPcE = (((bits + g - 1) / g : Nat) : ℂ) :=
  pieceCount_value de ((hde _ (by simp [laBuild])).symm.trans new_pieceCount_lookup)
    ((hde _ (by simp [laBuild])).symm.trans new_ceilDiv_lookup) F cc _ _ bits g
    (valN_var _ _ _ _ _ (h.get "bits" bits)) (valN_var _ _ _ _ _ (h.get "gSep" g)) hg

theorem laPc_value (F : Nat) (cc : Ctx) {ctrlN : String}
    {dim w W bits g L ab anc pl ph rb ctrl tv cb : Nat}
    (h : Binds cc (laBindsN ctrlN dim w W bits g L ab anc pl ph rb ctrl tv cb)) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 2) cc laPcE = (((bits + g - 1) / g : Nat) : ℂ) :=
  laPc_valueD newDefs (fun _ _ ↦ rfl) F cc h hg

/-- the cleared word's value, `Z` read at any fuel from `F` on, in any table that agrees on the
words' defines -/
theorem laClrEc_valueD (de : DefEnv) (hde : DefAgreeOn newDefs de laBuild) (F : Nat) (cc : Ctx)
    {ctrlN : String} {Ob Ow Z : SExpr}
    {dim w W bits g L ab anc pl ph rb ob ctrl tv cb z : Nat}
    (h : Binds cc (laBindsN ctrlN dim w W bits g L ab anc pl ph rb ctrl tv cb))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF de fu cc Z = (z : ℂ))
    (hOb : SExpr.evalF de (F + 2) cc Ob = (ob : ℂ))
    (hOw : SExpr.evalF de (F + 2) cc Ow = (((bits + g - 1) / g * (L + 1) : Nat) : ℂ)) :
    SExpr.evalF de (F + 7) cc (laClrEc ctrlN Ob Ow Z) =
      (laClrN ((bits + g - 1) / g) L ob w anc pl ph ctrl z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var de fu cc s x hs
  have hs := (hde _ (by simp [laBuild])).symm.trans new_setReg_lookup
  have hlo : SExpr.evalF de (F + 4) cc (.app "halfLo" [.var "w"]) = ((w / 2 : Nat) : ℂ) := by
    rw [la_ev de hde _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.CallsWithin,
      FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, laBuild]) cc]
    exact halfLo_new (F + 3) cc (h.get "w" w)
  have hhi : SExpr.evalF de (F + 5) cc (.app "halfHi" [.var "w"]) = ((w - w / 2 : Nat) : ℂ) := by
    rw [la_ev de hde _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.CallsWithin,
      FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, laBuild]) cc]
    exact halfHi_new (F + 4) cc (h.get "w" w)
  exact setReg_value de hs (F + 6) cc _ _ _ _ _ ctrl 1 1
    (setReg_value de hs (F + 5) cc _ _ _ _ _ ph (2 ^ (w - w / 2)) 0
      (setReg_value de hs (F + 4) cc _ _ _ _ _ pl (2 ^ (w / 2)) 0
        (setReg_value de hs (F + 3) cc _ _ _ _ _ anc w 0
          (setReg_value de hs (F + 2) cc _ _ _ _ z _ _ 0
            (hZ _ (by omega)) hOb hOw (evalF_lit_any _ _ _ _))
          (v _ _ (h.get "ancBase" anc) _) (v _ _ (h.get "w" w) _) (evalF_lit_any _ _ _ _))
        (v _ _ (h.get "ppLow" pl) _)
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) hlo)
        (evalF_lit_any _ _ _ _))
      (v _ _ (h.get "ppHigh" ph) _)
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) hhi)
      (evalF_lit_any _ _ _ _))
    (v _ _ (h.get ctrlN ctrl) _) (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)

theorem laPreEc_valueD (de : DefEnv) (hde : DefAgreeOn newDefs de laBuild) (F : Nat) (cc : Ctx)
    {ctrlN : String} {Ob Ow Z : SExpr}
    {dim w W bits g L ab anc pl ph rb ob ctrl tv cb z : Nat}
    (h : Binds cc (laBindsN ctrlN dim w W bits g L ab anc pl ph rb ctrl tv cb))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF de fu cc Z = (z : ℂ))
    (hOb : SExpr.evalF de (F + 2) cc Ob = (ob : ℂ))
    (hOw : SExpr.evalF de (F + 2) cc Ow = (((bits + g - 1) / g * (L + 1) : Nat) : ℂ)) :
    SExpr.evalF de (F + 8) cc (laPreEc ctrlN Ob Ow Z) =
      (laPreN ((bits + g - 1) / g) L ob w anc pl ph ctrl cb W z : ℂ) := by
  have hm : SExpr.evalF de (F + 7) cc (.app "measLookupAdd" [.var "w", .var "W"]) =
      ((laM w W : Nat) : ℂ) := by
    rw [la_ev de hde _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.CallsWithin,
      FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, laBuild]) cc]
    exact measLookupAdd_new (F + 3) cc (h.get "w" w) (h.get "W" W)
  exact setReg_value de ((hde _ (by simp [laBuild])).symm.trans new_setReg_lookup) (F + 7) cc
    _ _ _ _ _ cb (laM w W) 0 (laClrEc_valueD de hde F cc h hZ hOb hOw)
    (valN_var _ _ _ _ _ (h.get "cb" cb)) hm (evalF_lit_any _ _ _ _)

theorem laPreEc_value (F : Nat) (cc : Ctx) {ctrlN : String} {Ob Ow Z : SExpr}
    {dim w W bits g L ab anc pl ph rb ob ctrl tv cb z : Nat}
    (h : Binds cc (laBindsN ctrlN dim w W bits g L ab anc pl ph rb ctrl tv cb))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF newDefs fu cc Z = (z : ℂ))
    (hOb : SExpr.evalF newDefs (F + 2) cc Ob = (ob : ℂ))
    (hOw : SExpr.evalF newDefs (F + 2) cc Ow = (((bits + g - 1) / g * (L + 1) : Nat) : ℂ)) :
    SExpr.evalF newDefs (F + 8) cc (laPreEc ctrlN Ob Ow Z) =
      (laPreN ((bits + g - 1) / g) L ob w anc pl ph ctrl cb W z : ℂ) :=
  laPreEc_valueD newDefs (fun _ _ ↦ rfl) F cc h hZ hOb hOw

theorem laQEc_valueD (de : DefEnv) (hde : DefAgreeOn newDefs de laBuild) (F : Nat) (cc : Ctx)
    {ctrlN : String} {Ob Ow Z : SExpr}
    {dim w W bits g L ab anc pl ph rb ob ctrl tv cb z : Nat} {T : Nat → Nat}
    (h : Binds cc (laBindsN ctrlN dim w W bits g L ab anc pl ph rb ctrl tv cb))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF de fu cc Z = (z : ℂ))
    (hOb : SExpr.evalF de (F + 2) cc Ob = (ob : ℂ))
    (hOw : SExpr.evalF de (F + 2) cc Ow = (((bits + g - 1) / g * (L + 1) : Nat) : ℂ))
    (hg : 0 < g) :
    SExpr.evalF de (F + 8) cc (laQEc ctrlN Ob Ow Z) =
      (laQN ((bits + g - 1) / g) L g rb ob w ab anc pl ph ctrl tv T z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var de fu cc s x hs
  have hgr := (hde _ (by simp [laBuild])).symm.trans new_getReg_lookup
  have hPL := evalF_mul_nat _ _ _ _ _ _ _ (laPc_valueD de hde (F + 3) cc h hg)
    (v _ _ (h.get "pieceLen" L) _)
  have hT : SExpr.evalF de (F + 6) cc (.idx "T" ((SExpr.var "tOff").add
      (.app "getReg" [Z, .var "addrBase", .var "w"]))) =
      ((T (tv + getRegN z ab w) : Nat) : ℂ) := by
    rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (h.get "tOff" tv) _)
      (getReg_value de hgr (F + 5) cc _ _ _ z ab w (hZ _ (by omega))
        (v _ _ (h.get "addrBase" ab) _) (v _ _ (h.get "w" w) _)))]
    exact harrT _
  exact setReg_value de ((hde _ (by simp [laBuild])).symm.trans new_setReg_lookup) (F + 7) cc
    _ _ _ _ _ rb _ _ (laClrEc_valueD de hde F cc h hZ hOb hOw) (v _ _ (h.get "runBase" rb) _)
    (evalF_mul_nat _ _ _ _ _ _ _ (laPc_valueD de hde (F + 5) cc h hg) (v _ _ (h.get "pieceLen" L) _))
    (rla_valueD de hde (F + 4) cc _ _ _ _ _ bits g L _ _ hg (v _ _ (h.get "bits" bits) _)
      (v _ _ (h.get "gSep" g) _) (v _ _ (h.get "pieceLen" L) _)
      (getReg_value de hgr (F + 5) cc _ _ _ z rb _ (hZ _ (by omega))
        (v _ _ (h.get "runBase" rb) _) hPL) hT)

theorem laQEc_value (F : Nat) (cc : Ctx) {ctrlN : String} {Ob Ow Z : SExpr}
    {dim w W bits g L ab anc pl ph rb ob ctrl tv cb z : Nat} {T : Nat → Nat}
    (h : Binds cc (laBindsN ctrlN dim w W bits g L ab anc pl ph rb ctrl tv cb))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF newDefs fu cc Z = (z : ℂ))
    (hOb : SExpr.evalF newDefs (F + 2) cc Ob = (ob : ℂ))
    (hOw : SExpr.evalF newDefs (F + 2) cc Ow = (((bits + g - 1) / g * (L + 1) : Nat) : ℂ))
    (hg : 0 < g) :
    SExpr.evalF newDefs (F + 8) cc (laQEc ctrlN Ob Ow Z) =
      (laQN ((bits + g - 1) / g) L g rb ob w ab anc pl ph ctrl tv T z : ℂ) :=
  laQEc_valueD newDefs (fun _ _ ↦ rfl) F cc h harrT hZ hOb hOw hg

/-- GE2021's output area: `outBase`, and `outWidth` one fuel deeper than a product -/
theorem laOut_value (F : Nat) (cc : Ctx) {dim w W bits g L ab anc pl ph rb ob ctrl tv cb : Nat}
    (h : Binds cc (laBinds dim w W bits g L ab anc pl ph rb ob ctrl tv cb)) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 3) cc laOutE = (ob : ℂ) ∧
      SExpr.evalF newDefs (F + 3) cc laOutWE = (((bits + g - 1) / g * (L + 1) : Nat) : ℂ) :=
  ⟨valN_var _ _ _ _ _ (h.get "outBase" ob),
    slotWidth_value newDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
      new_ceilDiv_lookup F cc _ _ _ bits g L (valN_var _ _ _ _ _ (h.get "bits" bits))
      (valN_var _ _ _ _ _ (h.get "gSep" g)) (valN_var _ _ _ _ _ (h.get "pieceLen" L)) hg⟩

theorem laPreE_value (F : Nat) (cc : Ctx)
    {dim w W bits g L ab anc pl ph rb ob ctrl tv cb z : Nat}
    (h : Binds cc (laBinds dim w W bits g L ab anc pl ph rb ob ctrl tv cb))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 9) cc laPreE =
      (laPreN ((bits + g - 1) / g) L ob w anc pl ph ctrl cb W z : ℂ) :=
  laPreEc_value (F + 1) cc (laBinds_sub h) (fun _ _ ↦ valN_var _ _ _ _ _ hz)
    (laOut_value F cc h hg).1 (laOut_value F cc h hg).2

theorem laQE_value (F : Nat) (cc : Ctx)
    {dim w W bits g L ab anc pl ph rb ob ctrl tv cb z : Nat} {T : Nat → Nat}
    (h : Binds cc (laBinds dim w W bits g L ab anc pl ph rb ob ctrl tv cb))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hg : 0 < g) :
    SExpr.evalF newDefs (F + 9) cc laQE =
      (laQN ((bits + g - 1) / g) L g rb ob w ab anc pl ph ctrl tv T z : ℂ) :=
  laQEc_value (F + 1) cc (laBinds_sub h) harrT (fun _ _ ↦ valN_var _ _ _ _ _ hz)
    (laOut_value F cc h hg).1 (laOut_value F cc h hg).2 hg

theorem laHI_valueD (de : DefEnv) (hde : DefAgreeOn newDefs de laBuild) (F : Nat) (cc : Ctx)
    {ctrlN : String} {dim w W bits g L ab anc pl ph rb ctrl tv cb : Nat}
    (h : Binds cc (laBindsN ctrlN dim w W bits g L ab anc pl ph rb ctrl tv cb)) :
    SExpr.evalF de (F + 4) cc laHI = ((cb + laM w W : Nat) : ℂ) := by
  rw [la_ev de hde _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.CallsWithin,
    FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, laHI, laBuild]) cc]
  exact evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "cb" cb))
    (measLookupAdd_new F cc (h.get "w" w) (h.get "W" W))

theorem laHI_value (F : Nat) (cc : Ctx) {ctrlN : String}
    {dim w W bits g L ab anc pl ph rb ctrl tv cb : Nat}
    (h : Binds cc (laBindsN ctrlN dim w W bits g L ab anc pl ph rb ctrl tv cb)) :
    SExpr.evalF newDefs (F + 4) cc laHI = ((cb + laM w W : Nat) : ℂ) :=
  laHI_valueD newDefs (fun _ _ ↦ rfl) F cc h

#verify_clean laName_ctrl
#verify_clean laBindsN_nodup
#verify_clean laBuild_closed
#verify_clean laClrEc_valueD
#verify_clean laPreEc_valueD
#verify_clean laQEc_valueD
#verify_clean laHI_valueD

#verify_clean measLookupAdd_new
#verify_clean rla_valueD

end GEFullStatePilot
