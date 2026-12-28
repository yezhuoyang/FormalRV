import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareForwardSource
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareReverseCells
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.QParamSpec.Hoare.DefinitionTransport
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareRelClassCore
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.PlacedWords
import FormalRV.Examples.MeasAdder.ShiftedLedger

/-!
# Relation-class rows of the measured reverse cells

This module proves the rows of the three measured reverse cells of Gidney's adder (`ReverseCell`):
`∀ s < 2 . ∀α`, the words of relation class `s` with a clean record `|0⟩_q[cb]` go to the released
words, the record unnamed after. `gidneyMeasFirstRev` and `gidneyMeasInteriorRev`, which the adder
calls, carry placed rows (`∀ base < dim .` first; `placed_row`, `parsedP`): data wires move by
`base`, the record `cb` stays absolute. The last cell's row is `block`, bound to the parsed gadget
by `parsed`. Each row is proved from the cell's own gates (`CX`s, then `H`, the measurement, and the
conditional `X`/`CZ`/`X`/`X` correction): on two words of one class the correction's phase cancels
the `X`-basis readout's sign (`HoareRelClassCore.relCom_pair_cls`). The naive row over all words is
false: on words of different classes the record branch keeps a relative sign, so their coherence is
lost.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareReverseSource

open FormalRV.Audit.Shared FormalRV.Audit.SharedGadgets
open scoped Matrix
open FormalRV.Core FormalRV.Core.BaseCom FormalRV.QParam
open FormalRV.QParam.GateLang
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisMeasChain
open FormalRV.Examples.MeasAdder FormalRV.Examples.MeasAdder.Spec
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.QParamSpec.Basis (mix)
open HoareReverseCells
open HoareRelClassCore
open FormalRV.Audit.Shared.WordContract (ampCtx)
open ResourceProof (gDefs gGadgets)
open FormalRV.Audit.Gidney2025.PlacedWords

qparmspec_def firstRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gidneyMeasFirstRev"
qparmspec_def interiorRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gidneyMeasInteriorRev"
qparmspec_def lastRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gidneyMeasLastRev"

inductive ReverseCell where
  | first | interior | last
  deriving DecidableEq

def row : ReverseCell → SpecBlock
  | .first => firstRow
  | .interior => interiorRow
  | .last => lastRow

def width (k : ReverseCell) (i : Nat) : Nat :=
  match k with | .first => 5 | .interior => 3*i+5 | .last => 3*i+3

def widthExpr : ReverseCell → SExpr
  | .first => .lit 5
  | .interior => .add (.mul (.lit 3) (.var "i")) (.lit 5)
  | .last => .add (.mul (.lit 3) (.var "i")) (.lit 3)

/-- the released value `E` of the row's `ensures` -/
def valueExpr : ReverseCell → SExpr
  | .first => .app "vMFirst" [.var "z"]
  | .interior => .app "vMInt" [.var "i", .var "z"]
  | .last => .app "vMLast" [.var "i", .var "z"]

/-- the class expression `relCls(…)` of the row's amplitude -/
def clsExpr : ReverseCell → SExpr
  | .first => .app "relCls" [.lit 2, .lit 0, .lit 1, .var "z"]
  | .interior | .last => .app "relCls"
      [.add (.mul (.lit 3) (.var "i")) (.lit 2), .mul (.lit 3) (.var "i"),
        .add (.mul (.lit 3) (.var "i")) (.lit 1),
        .app "cxV" [.add (.mul (.lit 3) (.sub (.var "i") (.lit 1))) (.lit 2),
          .add (.mul (.lit 3) (.var "i")) (.lit 2), .var "z"]]

def word (k : ReverseCell) (i : Nat) : Nat → Nat :=
  match k with | .first => vMFirstNat | .interior => vMIntNat i | .last => vMLastNat i

def action (k : ReverseCell) (i : Nat) : (Nat → Bool) → Nat → Bool :=
  match k with | .first => vMFirst | .interior => vMInt i | .last => vMLast i

/-- the relation class of a word at the cell -/
def clsVal (k : ReverseCell) (i z : Nat) : Nat :=
  match k with
  | .first => clsN 2 0 1 z
  | .interior | .last => clsN (3*i+2) (3*i) (3*i+1) (cxNat (3*(i-1)+2) (3*i+2) z)

def context (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := [("dim", (v "dim" : ℂ)), ("i", (v "i" : ℂ)),
      ("cb", (v "cb" : ℂ))] ++ c.vars }

def Geometry (k : ReverseCell) (v : String → Nat) : Prop :=
  (k = .first ∨ 1 ≤ v "i") ∧ width k (v "i") ≤ v "cb" ∧ v "cb" < v "dim"

def names : List String := ["bit", "flip", "xorInto", "cxV", "relV",
  "vMFirst", "vMInt", "vMLast"]

theorem definitions_agree : DefAgreeOn maDefs gDefs names := by
  intro name hn
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem definitions_closed : DefClosedOn maDefs names := by
  intro name hn d hd x hx
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold maDefs at hd
    simp at hd
    subst d
    simp_all [SExpr.appsOf, names] <;> aesop

theorem geometry_of_requires_at (k : ReverseCell) (hk : k = .last) (F : Nat) (c : Ctx)
    (v : String → Nat)
    (hd : c.lookupVar "dim" = (v "dim" : ℂ)) (hi : c.lookupVar "i" = (v "i" : ℂ))
    (hcb : c.lookupVar "cb" = (v "cb" : ℂ))
    (hr : SProp'.holds gDefs F c (row k).requires) : Geometry k v := by
  subst hk
  unfold row lastRow at hr
  all_goals
    simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any,
      evalF_add_any, evalF_mul_any, hd, hi, hcb,
      ← Nat.cast_mul, ← Nat.cast_add, toI_natCast] at hr
    norm_num at hr
    norm_cast at hr
    simpa [Geometry, width] using hr

theorem requires_of_geometry_at (k : ReverseCell) (hk : k = .last) (F : Nat) (c : Ctx)
    (v : String → Nat)
    (hd : c.lookupVar "dim" = (v "dim" : ℂ)) (hi : c.lookupVar "i" = (v "i" : ℂ))
    (hcb : c.lookupVar "cb" = (v "cb" : ℂ))
    (h : Geometry k v) : SProp'.holds gDefs F c (row k).requires := by
  subst hk
  unfold row lastRow
  all_goals
    simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any,
      evalF_add_any, evalF_mul_any, hd, hi, hcb,
      ← Nat.cast_mul, ← Nat.cast_add, toI_natCast]
    norm_num
    exact_mod_cast (by simpa [Geometry, width] using h)

theorem context_dim (c : Ctx) (v : String → Nat) :
    (context c v).lookupVar "dim" = (v "dim" : ℂ) := by
  simp [context, Ctx.lookupVar]
theorem context_i (c : Ctx) (v : String → Nat) :
    (context c v).lookupVar "i" = (v "i" : ℂ) := by
  simp [context, Ctx.lookupVar]
theorem context_cb (c : Ctx) (v : String → Nat) :
    (context c v).lookupVar "cb" = (v "cb" : ℂ) := by
  simp [context, Ctx.lookupVar]

theorem geometry_of_requires (k : ReverseCell) (hk : k = .last) (F : Nat) (c : Ctx)
    (v : String → Nat)
    (hr : SProp'.holds gDefs F (context c v) (row k).requires) : Geometry k v :=
  geometry_of_requires_at k hk F _ v (context_dim c v) (context_i c v) (context_cb c v) hr

theorem requires_of_geometry (k : ReverseCell) (hk : k = .last) (F : Nat) (c : Ctx)
    (v : String → Nat)
    (h : Geometry k v) : SProp'.holds gDefs F (context c v) (row k).requires :=
  requires_of_geometry_at k hk F _ v (context_dim c v) (context_i c v) (context_cb c v) h

theorem word_value (k : ReverseCell) (F : Nat) (c : Ctx) (i x : Nat)
    (hi : c.lookupVar "i" = (i : ℂ)) (hx : c.lookupVar "z" = (x : ℂ))
    (hk : k = .first ∨ 1 ≤ i) :
    SExpr.evalF gDefs (F+8) c (valueExpr k) = (word k i x : ℂ) := by
  rw [← evalF_defEnv_congr maDefs gDefs names definitions_agree definitions_closed
    (F+8) (valueExpr k) (by cases k <;> simp [CallsWithin, valueExpr, SExpr.appsOf, names]) c]
  cases k with
  | first => exact ma_vMFirst_value (F+1) c _ x (valN_var _ _ _ _ _ hx)
  | interior =>
    exact ma_vMInt_value F c _ _ i x (valN_var _ _ _ _ _ hi)
      (valN_var _ _ _ _ _ hx) (by simpa using hk)
  | last =>
    exact ma_vMLast_value (F+2) c _ _ i x (valN_var _ _ _ _ _ hi)
      (valN_var _ _ _ _ _ hx) (by simpa using hk)

/-! ### The class expression, evaluated -/

def relClsBody : SExpr :=
  (SExpr.app "bit" [.var "x", .var "a"]).xor
    ((SExpr.app "bit" [.var "x", .var "q0"]).mul
      ((SExpr.lit 1).sub (SExpr.app "bit" [.var "x", .var "q1"])))

theorem relCls_lookup : gDefs.find? (fun p ↦ p.1 == "relCls") =
    some ("relCls", { params := ["a", "q0", "q1", "x"], body := relClsBody }) := rfl

theorem bit_agree : DefAgreeOn maDefs gDefs ["bit"] := by
  intro name hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  subst hn; rfl

theorem bit_closed : DefClosedOn maDefs ["bit"] := by
  intro name hn d hd x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  subst hn
  unfold maDefs at hd
  simp at hd
  subst d
  simp [SExpr.appsOf] at hx

theorem bit_var_value (F : Nat) (c : Ctx) (xn kn : String) (x k : Nat)
    (hx : c.lookupVar xn = (x : ℂ)) (hk : c.lookupVar kn = (k : ℂ)) :
    SExpr.evalF gDefs (F+1) c (.app "bit" [.var xn, .var kn]) =
      ((if Nat.testBit x k then 1 else 0 : Nat) : ℂ) := by
  rw [← evalF_defEnv_congr maDefs gDefs ["bit"] bit_agree bit_closed (F+1) _
    (by simp [CallsWithin, SExpr.appsOf]) c]
  exact ma_bit_value F c _ _ x k (valN_var _ _ _ _ _ hx) (valN_var _ _ _ _ _ hk)

theorem relCls_value (F : Nat) (c : Ctx) (A Q0 Q1 X : SExpr) (a q0 q1 x : Nat)
    (ha : SExpr.evalF gDefs (F+1) c A = (a : ℂ))
    (hq0 : SExpr.evalF gDefs (F+1) c Q0 = (q0 : ℂ))
    (hq1 : SExpr.evalF gDefs (F+1) c Q1 = (q1 : ℂ))
    (hx : SExpr.evalF gDefs (F+1) c X = (x : ℂ)) :
    SExpr.evalF gDefs (F+2) c (.app "relCls" [A, Q0, Q1, X]) =
      (clsN a q0 q1 x : ℂ) := by
  rw [evalF_app_any gDefs (F+1) c "relCls" "relCls" _ _ relCls_lookup]
  simp only [List.map_cons, List.map_nil, ha, hq0, hq1, hx, List.zip_cons_cons,
    List.zip_nil_right]
  set c' : Ctx := { c with vars := [("a", (a : ℂ)), ("q0", (q0 : ℂ)), ("q1", (q1 : ℂ)),
    ("x", (x : ℂ))] ++ c.vars } with hc'
  have lx : c'.lookupVar "x" = (x : ℂ) := by simp [hc', Ctx.lookupVar]
  have la : c'.lookupVar "a" = (a : ℂ) := by simp [hc', Ctx.lookupVar]
  have l0 : c'.lookupVar "q0" = (q0 : ℂ) := by simp [hc', Ctx.lookupVar]
  have l1 : c'.lookupVar "q1" = (q1 : ℂ) := by simp [hc', Ctx.lookupVar]
  have b1 := bit_var_value F c' "x" "q1" x q1 lx l1
  have hle : (if Nat.testBit x q1 then 1 else 0 : Nat) ≤ 1 := by split <;> omega
  rw [relClsBody, valN_xor _ _ _ _ _ _ _ (bit_var_value F c' "x" "a" x a lx la)
    (evalF_mul_nat _ _ _ _ _ _ _ (bit_var_value F c' "x" "q0" x q0 lx l0)
      (valN_sub _ _ _ _ _ 1 _ (evalF_lit_any _ _ _ _) b1 hle))]
  unfold clsN clsL
  cases Nat.testBit x a <;> cases Nat.testBit x q0 <;> cases Nat.testBit x q1 <;> rfl

theorem cls_value (k : ReverseCell) (F : Nat) (c : Ctx) (i z : Nat)
    (hi : c.lookupVar "i" = (i : ℂ)) (hz : c.lookupVar "z" = (z : ℂ))
    (hk : k = .first ∨ 1 ≤ i) :
    SExpr.evalF gDefs (F+8) c (clsExpr k) = (clsVal k i z : ℂ) := by
  have vi := fun f ↦ valN_var gDefs f c "i" i hi
  have vz := fun f ↦ valN_var gDefs f c "z" z hz
  have v3 := fun f ↦ evalF_mul_nat gDefs f c (.lit 3) (.var "i") 3 i (evalF_lit_any _ _ _ _) (vi f)
  cases k with
  | first =>
    exact relCls_value (F+6) c _ _ _ _ 2 0 1 z (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)
      (evalF_lit_any _ _ _ _) (vz _)
  | interior | last =>
    have hi1 : 1 ≤ i := by simpa using hk
    have hcx : SExpr.evalF gDefs (F+7) c (.app "cxV"
        [.add (.mul (.lit 3) (.sub (.var "i") (.lit 1))) (.lit 2),
          .add (.mul (.lit 3) (.var "i")) (.lit 2), .var "z"]) =
        (cxNat (3*(i-1)+2) (3*i+2) z : ℂ) := by
      rw [← evalF_defEnv_congr maDefs gDefs names definitions_agree
        definitions_closed (F+7) _ (by simp [CallsWithin, SExpr.appsOf, names]) c]
      exact ma_cxV_value (F+3) c _ _ _ _ _ z
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
          (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hi) (evalF_lit_any _ _ _ _) hi1))
          (evalF_lit_any _ _ _ _))
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
          (valN_var _ _ _ _ _ hi)) (evalF_lit_any _ _ _ _))
        (valN_var _ _ _ _ _ hz)
    exact relCls_value (F+6) c _ _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (v3 _) (evalF_lit_any _ _ _ _)) (v3 _)
      (evalF_add_nat _ _ _ _ _ _ _ (v3 _) (evalF_lit_any _ _ _ _)) hcx

/-! ### The cells' commands and their action on pairs of labels -/

noncomputable def command (k : ReverseCell) (v : String → Nat) : BaseCom (v "dim") :=
  match k with
  | .first => maFirstRevCom (v "dim") (v "cb")
  | .interior => maIntRevCom (v "dim") (v "i") (v "cb")
  | .last => maLastRevCom (v "dim") (v "i") (v "cb")

/-- the cell's `CX`s before its release -/
def pre (k : ReverseCell) (i : Nat) (f : Nat → Bool) : Nat → Bool :=
  match k with
  | .first => cxA 2 3 (cxA 2 4 f)
  | .interior => cxA (3*(i-1)+2) (3*i+2) (cxA (3*i+2) (3*(i+1)) (cxA (3*i+2) (3*(i+1)+1) f))
  | .last => cxA (3*(i-1)+2) (3*i+2) f

def relW (k : ReverseCell) (i : Nat) : Nat := match k with | .first => 2 | _ => 3*i+2
def q0W (k : ReverseCell) (i : Nat) : Nat := match k with | .first => 0 | _ => 3*i
def q1W (k : ReverseCell) (i : Nat) : Nat := match k with | .first => 1 | _ => 3*i+1

theorem action_eq (k : ReverseCell) (i : Nat) (f : Nat → Bool) :
    action k i f = relA (relW k i) (pre k i f) := by
  cases k <;> rfl

/-- one cell on a pair of labels of the same relation class with a clean record -/
theorem cell_pair (k : ReverseCell) (v : String → Nat) (h : Geometry k v) (f g : Nat → Bool)
    (hfr : f (v "cb") = false) (hgr : g (v "cb") = false)
    (hcls : clsL (relW k (v "i")) (q0W k (v "i")) (q1W k (v "i")) (pre k (v "i") f) =
      clsL (relW k (v "i")) (q0W k (v "i")) (q1W k (v "i")) (pre k (v "i") g)) :
    c_eval (command k v) (outerOf (v "dim") f g) =
      (1 / 2 : ℂ) • mix (v "dim") [v "cb"]
        (outerOf (v "dim") (action k (v "i") f) (action k (v "i") g)) := by
  obtain ⟨hk, hw, hd⟩ := h
  rw [action_eq, action_eq]
  cases k with
  | first =>
    simp only [width] at hw
    simp only [command, maFirstRevCom, c_eval_useq]
    rw [HoareAddNoCarryCoherent.cnot_pair _ _ _ (by omega) (by omega) (by omega),
      HoareAddNoCarryCoherent.cnot_pair _ _ _ (by omega) (by omega) (by omega)]
    exact relCom_pair_cls _ 0 1 2 _ (by omega) (by omega) (by omega) hd (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) _ _
      (by simp (disch := omega) only [cxA, update_neq]; exact hfr)
      (by simp (disch := omega) only [cxA, update_neq]; exact hgr) hcls
  | interior =>
    have hi : 1 ≤ v "i" := by simpa using hk
    simp only [width] at hw
    simp only [command, maIntRevCom, c_eval_useq]
    rw [HoareAddNoCarryCoherent.cnot_pair _ _ _ (by omega) (by omega) (by omega),
      HoareAddNoCarryCoherent.cnot_pair _ _ _ (by omega) (by omega) (by omega),
      HoareAddNoCarryCoherent.cnot_pair _ _ _ (by omega) (by omega) (by omega)]
    exact relCom_pair_cls _ _ _ _ _ (by omega) (by omega) (by omega) hd (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) _ _
      (by simp (disch := omega) only [cxA, update_neq]; exact hfr)
      (by simp (disch := omega) only [cxA, update_neq]; exact hgr) hcls
  | last =>
    have hi : 1 ≤ v "i" := by simpa using hk
    simp only [width] at hw
    simp only [command, maLastRevCom, c_eval_useq]
    rw [HoareAddNoCarryCoherent.cnot_pair _ _ _ (by omega) (by omega) (by omega)]
    exact relCom_pair_cls _ _ _ _ _ (by omega) (by omega) (by omega) hd (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) _ _
      (by simp (disch := omega) only [cxA, update_neq]; exact hfr)
      (by simp (disch := omega) only [cxA, update_neq]; exact hgr) hcls

/-! ### Words of a class, through the cell -/

theorem testBit_word (k : ReverseCell) (i z : Nat) :
    Nat.testBit (word k i z) = action k i (Nat.testBit z) := by
  cases k <;> simp only [word, action, vMFirstNat, vMIntNat, vMLastNat, vMFirst, vMInt, vMLast,
    testBit_relNat_fun, testBit_cxNat_fun]

theorem action_local (k : ReverseCell) (i : Nat) :
    WindowLocal (fun q ↦ q < width k i) (action k i) := by
  cases k
  · exact first_local
  · exact interior_local i
  · exact last_local i

/-- the class the cell reads, on any label -/
theorem cls_pre (k : ReverseCell) (i : Nat) (hk : k = .first ∨ 1 ≤ i) (f : Nat → Bool) :
    clsL (relW k i) (q0W k i) (q1W k i) (pre k i f) =
      match k with
      | .first => clsL 2 0 1 f
      | _ => clsL (3*i+2) (3*i) (3*i+1) (cxA (3*(i-1)+2) (3*i+2) f) := by
  cases k with
  | first => simp (disch := omega) only [clsL, pre, relW, q0W, q1W, cxA, update_neq]
  | interior =>
    have hi : 1 ≤ i := by simpa using hk
    simp (disch := omega) only [clsL, pre, relW, q0W, q1W, cxA, update_neq,
      FormalRV.Audit.Shared.ConstCarry.update_at]
  | last => rfl

theorem clsVal_eq (k : ReverseCell) (i z : Nat) :
    clsVal k i z = if (match k with
      | .first => clsL 2 0 1 (Nat.testBit z)
      | _ => clsL (3*i+2) (3*i) (3*i+1) (cxA (3*(i-1)+2) (3*i+2) (Nat.testBit z)))
      then 1 else 0 := by
  cases k <;> simp only [clsVal, clsN, testBit_cxNat_fun]

/-- the class a word's cleared-record label presents to the cell is the word's class -/
theorem cls_clr (k : ReverseCell) (i cb z : Nat) (hk : k = .first ∨ 1 ≤ i) (hw : width k i ≤ cb) :
    clsL (relW k i) (q0W k i) (q1W k i) (pre k i (Nat.testBit (clr1 cb z))) =
      clsL (relW k i) (q0W k i) (q1W k i) (pre k i (Nat.testBit z)) := by
  rw [cls_pre k i hk, cls_pre k i hk]
  cases k with
  | first =>
    simp only [width] at hw
    simp (disch := omega) only [clsL, testBit_clr1, ite_eq_right]
  | interior =>
    have hi : 1 ≤ i := by simpa using hk
    simp only [width] at hw
    simp (disch := omega) only [clsL, cxA, update_neq, FormalRV.Audit.Shared.ConstCarry.update_at,
      testBit_clr1, ite_eq_right]
  | last =>
    have hi : 1 ≤ i := by simpa using hk
    simp only [width] at hw
    simp (disch := omega) only [clsL, cxA, update_neq, FormalRV.Audit.Shared.ConstCarry.update_at,
      testBit_clr1, ite_eq_right]

theorem ite10_inj {a b : Bool} (h : (if a then 1 else 0 : Nat) = if b then 1 else 0) : a = b := by
  cases a <;> cases b <;> simp_all

theorem clsL_of_clsVal (k : ReverseCell) (i z z' : Nat) (hk : k = .first ∨ 1 ≤ i)
    (h : clsVal k i z = clsVal k i z') :
    clsL (relW k i) (q0W k i) (q1W k i) (pre k i (Nat.testBit z)) =
      clsL (relW k i) (q0W k i) (q1W k i) (pre k i (Nat.testBit z')) := by
  rw [cls_pre k i hk, cls_pre k i hk]
  rw [clsVal_eq, clsVal_eq] at h
  cases k <;> exact ite10_inj h

/-- the cell's released label of a word with a cleared record is the row's output word -/
theorem action_word (k : ReverseCell) (dim i cb z : Nat) (hw : width k i ≤ cb) :
    f_to_vec dim (action k i (Nat.testBit (clr1 cb z))) = WordContract.word dim
      (joinW cb (word k i z) z) := by
  apply f_to_vec_congr
  intro q _
  have hl := action_local k i
  rw [testBit_joinW, testBit_word]
  by_cases hq : q < width k i
  · rw [ite_eq_left (by omega), hl.1 _ (Nat.testBit z) (fun r hr ↦ by
      rw [testBit_clr1, ite_eq_right (by omega)]) q hq]
  · rw [hl.2 _ q hq, testBit_clr1]
    by_cases hqc : q < cb
    · rw [ite_eq_left hqc, ite_eq_right (by omega), hl.2 _ q hq]
    · rw [ite_eq_right hqc]

theorem record_clean (cb z : Nat) :
    (Nat.testBit (clr1 cb z)) cb = false := by
  rw [testBit_clr1, ite_eq_left rfl]

/-- the pair action of a cell on the words of one class, as the relation-class row needs -/
theorem cell_pairs (k : ReverseCell) (v : String → Nat) (h : Geometry k v) (s : Nat) :
    ∀ z z', z < 2 ^ v "dim" → z' < 2 ^ v "dim" → clsVal k (v "i") z = s →
      clsVal k (v "i") z' = s →
      forgetRest (v "dim") [v "cb"] (c_eval (command k v)
        (FormalRV.Audit.Shared.WordContract.word (v "dim") (clr1 (v "cb") z) *
          (FormalRV.Audit.Shared.WordContract.word (v "dim") (clr1 (v "cb") z'))ᴴ)) =
      forgetRest (v "dim") [v "cb"]
        (FormalRV.Audit.Shared.WordContract.word (v "dim") (joinW (v "cb") (word k (v "i") z) z) *
          (WordContract.word (v "dim") (joinW (v "cb") (word k (v "i") z') z'))ᴴ) := by
  intro z z' _ _ hc hc'
  have hcls := clsL_of_clsVal k (v "i") z z' h.1 (hc.trans hc'.symm)
  rw [FormalRV.Audit.SharedGadgets.WordContract.word_outer, cell_pair k v h _ _ (record_clean _ z)
    (record_clean _ z') (by rw [cls_clr k _ _ z h.1 h.2.1,
      cls_clr k _ _ z' h.1 h.2.1]; exact hcls)]
  have hmix := FormalRV.QParamSpec.BasisMixedEventDistance.forgetRest_normalized_mix (v "dim")
    [v "cb"] [v "cb"] (fun w hw ↦ hw)
    (outerOf (v "dim") (action k (v "i") (Nat.testBit (clr1 (v "cb") z)))
      (action k (v "i") (Nat.testBit (clr1 (v "cb") z'))))
  rw [List.length_singleton, pow_one] at hmix
  rw [hmix]
  unfold outerOf
  rw [action_word k _ _ _ z h.2.1, action_word k _ _ _ z' h.2.1]

/-! ### The row -/

theorem source_fields (k : ReverseCell) (hk : k = .last) :
    (row k).binders = [("s", some (.lit 2)), ("α", none)] ∧
      (row k).assumes = some { ket := clsKet (clsExpr k) inWriter } ∧
      (row k).ensures = some { ket := clsKet (clsExpr k) (outWriter (valueExpr k)) } := by
  subst hk
  exact ⟨rfl, rfl, rfl⟩

/-- The relation-class row of the unplaced last cell, from its own gates. -/
theorem block (k : ReverseCell) (hk : k = .last) (F : Nat) (c : Ctx) (v : String → Nat) :
    Block (row k) gDefs (F+8) (context c v) (v "dim") (command k v) := by
  unfold Block
  rw [(source_fields k hk).1]
  intro s hs g hr
  have hs2 : s < 2 := by rwa [valN_toN (evalF_lit_any _ _ _ _)] at hs
  let cc : Ctx := ampCtx ((context c v).withVar "s" (s : ℂ)) g
  change SProp'.holds _ _ cc _ at hr
  have lk : ∀ (nm : String), nm ≠ "s" → cc.lookupVar nm = (context c v).lookupVar nm :=
    fun nm hnm ↦ lookupVar_withVar_ne' _ _ _ _ (Ne.symm hnm)
  have hd : cc.lookupVar "dim" = (v "dim" : ℂ) := by rw [lk _ (by decide)]; exact context_dim c v
  have hcb : cc.lookupVar "cb" = (v "cb" : ℂ) := by rw [lk _ (by decide)]; exact context_cb c v
  have hi : cc.lookupVar "i" = (v "i" : ℂ) := by rw [lk _ (by decide)]; exact context_i c v
  have hG : Geometry k v := geometry_of_requires_at k hk (F+8) cc v hd hi hcb hr
  have hsv : cc.lookupVar "s" = (s : ℂ) := lookupVar_withVar_shadows _ _ _
  have hzi : ∀ z : Nat, (cc.withVar "z" (z : ℂ)).lookupVar "i" = (v "i" : ℂ) := fun z ↦ by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hi
  have hzz : ∀ z : Nat, (cc.withVar "z" (z : ℂ)).lookupVar "z" = (z : ℂ) := fun z ↦
    lookupVar_withVar_shadows _ _ _
  exact blockAt_of_clsPairs (row k) gDefs (F+8) (v "dim") cc (command k v)
    (clsExpr k) (valueExpr k) (v "cb") s (clsVal k (v "i")) (word k (v "i"))
    (source_fields k hk).2.1 (source_fields k hk).2.2 hd hcb hsv hG.2.2 hs2
    (fun z ↦ by cases k <;> exact clsN_lt _ _ _ _)
    (fun z ↦ cls_value k F _ (v "i") z (hzi z) (hzz z) hG.1)
    (fun z ↦ word_value k F _ (v "i") z (hzi z) (hzz z) hG.1)
    (cell_pairs k v hG s)

/-! ### What a caller reads from the row -/

/-- The row alone gives the cell's pair action on the words of each class. -/
theorem row_pairs (k : ReverseCell) (hk : k = .last) (F : Nat) (c : Ctx)
    (v : String → Nat)
    (C : BaseCom (v "dim")) (hG : Geometry k v)
    (hrow : Block (row k) gDefs (F+8) (context c v) (v "dim") C) (s : Nat)
    (hs : s < 2) :
    ∀ z z', z < 2 ^ v "dim" → z' < 2 ^ v "dim" → clsVal k (v "i") z = s →
      clsVal k (v "i") z' = s →
      forgetRest (v "dim") [v "cb"] (c_eval C
        (FormalRV.Audit.Shared.WordContract.word (v "dim") (clr1 (v "cb") z) *
          (FormalRV.Audit.Shared.WordContract.word (v "dim") (clr1 (v "cb") z'))ᴴ)) =
      forgetRest (v "dim") [v "cb"]
        (FormalRV.Audit.Shared.WordContract.word (v "dim") (joinW (v "cb") (word k (v "i") z) z) *
          (WordContract.word (v "dim") (joinW (v "cb") (word k (v "i") z') z'))ᴴ) := by
  unfold Block at hrow
  rw [(source_fields k hk).1] at hrow
  have hrow' := hrow s (by rw [valN_toN (evalF_lit_any _ _ _ _)]; exact hs)
  let c0 : Ctx := (context c v).withVar "s" (s : ℂ)
  have lk : ∀ (nm : String), nm ≠ "s" → c0.lookupVar nm = (context c v).lookupVar nm :=
    fun nm hnm ↦ lookupVar_withVar_ne' _ _ _ _ (Ne.symm hnm)
  have hd : c0.lookupVar "dim" = (v "dim" : ℂ) := by rw [lk _ (by decide)]; exact context_dim c v
  have hcb : c0.lookupVar "cb" = (v "cb" : ℂ) := by rw [lk _ (by decide)]; exact context_cb c v
  have hi : c0.lookupVar "i" = (v "i" : ℂ) := by rw [lk _ (by decide)]; exact context_i c v
  have hzi : ∀ (g : Nat → ℂ) (z : Nat),
      ((ampCtx c0 g).withVar "z" (z : ℂ)).lookupVar "i" = (v "i" : ℂ) := fun g z ↦ by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hi
  have hzz : ∀ (g : Nat → ℂ) (z : Nat),
      ((ampCtx c0 g).withVar "z" (z : ℂ)).lookupVar "z" = (z : ℂ) := fun g z ↦
    lookupVar_withVar_shadows _ _ _
  have hreq : ∀ g : Nat → ℂ,
      SProp'.holds gDefs (F+8) (ampCtx c0 g) (row k).requires := fun g ↦
    requires_of_geometry_at k hk (F+8) (ampCtx c0 g) v hd hi hcb hG
  exact clsPairs_of_blockAt (row k) gDefs (F+8) (v "dim") c0 C (clsExpr k)
    (valueExpr k) (v "cb") s (clsVal k (v "i")) (word k (v "i")) (source_fields k hk).2.1
    (source_fields k hk).2.2 hd hcb (lookupVar_withVar_shadows _ _ _) hG.2.2
    (fun g z ↦ cls_value k F _ (v "i") z (hzi g z) (hzz g z) hG.1)
    (fun g z ↦ word_value k F _ (v "i") z (hzi g z) (hzz g z) hG.1)
    (fun g ↦ hrow' g (hreq g))

def call (k : ReverseCell) (v : String → Nat) : Circ :=
  match k with
  | .first => .call "gidneyMeasFirstRev" [.lit (v "cb")] .idM
  | .interior => .call "gidneyMeasInteriorRev" [.lit (v "i"), .lit (v "cb")] .idM
  | .last => .call "gidneyMeasLastRev" [.lit (v "i"), .lit (v "cb")] .idM

def elabDepth : ReverseCell → Nat
  | .first => 11 | .interior => 12 | .last => 10

/-- The actual source call lowers to the cell's command. -/
theorem lower (k : ReverseCell) (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (h : Geometry k v) :
    (elabAt gGadgets aenv (G + elabDepth k) env (call k v)).toBaseCom aenv (v "dim") env 0 =
      some (command k v) := by
  cases k with
  | first => rfl
  | interior =>
    show _ = some (maIntRevCom (v "dim") (v "i") (v "cb"))
    rw [← maIntRevComAt_zero]
    rfl
  | last =>
    have hi : v "i" ≠ 0 := by have := h.1; simp at this; omega
    show _ = some (maLastRevCom (v "dim") (v "i") (v "cb"))
    rw [← maLastRevComAt_zero]
    obtain ⟨j, hj⟩ : ∃ j, v "i" = j + 1 := ⟨v "i" - 1, by omega⟩
    simp only [call, elabDepth, hj]
    rfl

/-- The existing measured action is tied to the source's actual elaborated calls. -/
theorem lower_mixture (k : ReverseCell) (G : Nat) (v : String → Nat)
    (aenv : ArrEnv) (env : VarEnv) (h : Geometry k v) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + elabDepth k) env (call k v)).toBaseCom aenv (v "dim") env 0 =
        some C ∧ ∀ f, f (v "cb") = false → c_eval C (pureOf (v "dim") f) =
          bandMix (v "dim") (v "cb") 1 (action k (v "i") f) := by
  have he : ((elabAt gGadgets aenv (G + elabDepth k) env (call k v)).toBaseCom
      aenv (v "dim") env 0).map c_eval =
      ((elabAt genv aenv (G + elabDepth k) env (call k v)).toBaseCom
        aenv (v "dim") env 0).map c_eval := by
    cases k with
    | first => rfl
    | interior => rfl
    | last =>
      have hi : v "i" ≠ 0 := by have := h.1; simp at this; omega
      cases hv : v "i" with
      | zero => exact (hi hv).elim
      | succ i => simp only [call, elabDepth, hv]; rfl
  have hm : MxL (v "dim") env aenv (v "cb") 1
      (elabAt genv aenv (G + elabDepth k) env (call k v)) (action k (v "i")) := by
    cases k with
    | first =>
      exact MxL_gidneyMeasFirstRev env env G _ _ rfl _ rfl
        (by simpa [Geometry, width] using! h.2.1) (by have := h.2; simp [width] at *; omega) h.2.2
    | interior =>
      exact MxL_gidneyMeasInteriorRev env env G _ _ _ rfl _ _ rfl rfl
        (by have := h.1; simp at this; omega)
        (by have := h.2.1; simp [width] at this; omega)
        (by have := h.2; simp [width] at this; omega) h.2.2
    | last =>
      exact MxL_gidneyMeasLastRev env env G _ _ _ rfl _ _ rfl rfl
        (by have := h.1; simp at this; omega)
        (by have := h.2.1; simp [width] at this; omega)
        (by have := h.2; simp [width] at this; omega) h.2.2
  obtain ⟨C, hC, hm⟩ := hm
  rw [hC] at he
  cases hs : (elabAt gGadgets aenv (G + elabDepth k) env (call k v)).toBaseCom
      aenv (v "dim") env 0 with
  | none => simp [hs] at he
  | some D =>
    have hd : c_eval D = c_eval C := by simpa only [hs, Option.map_some, Option.some.injEq] using he
    refine ⟨D, rfl, fun f hf ↦ ?_⟩
    rw [hd]
    apply hm f
    intro i hi
    have hi0 : i = 0 := by omega
    simpa only [hi0, Nat.add_zero] using hf

/-- The unplaced last cell's source row is a universal Hoare contract for its parsed gadget. -/
theorem parsed (k : ReverseCell) (hk : k = .last) (F G : Nat) (c : Ctx) (v : String → Nat)
    (aenv : ArrEnv) (env : VarEnv)
    (hr : SProp'.holds gDefs (F+8) (context c v) (row k).requires) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + elabDepth k) env (call k v)).toBaseCom aenv (v "dim") env 0 =
        some C ∧ Block (row k) gDefs (F+8) (context c v) (v "dim") C := by
  have h := geometry_of_requires k hk _ c v hr
  exact ⟨command k v, lower k G v aenv env h, block k hk F c v⟩

theorem source_coverage (k : ReverseCell) :
    (row k).assumes.isSome = true ∧ (row k).ensures.isSome = true ∧
      ∃ d, GadgetEnv.find gGadgets (row k).unit = some d ∧
        (row k).unit = d.name ∧ d.body.callsWellFormed [] = true := by
  cases k <;> exact ⟨rfl, rfl, _, rfl, rfl, rfl⟩

/-! ### The placed rows of the cells the adder calls -/

/-- `z` read above the placement -/
def zS : SExpr := (SExpr.var "z").shr (.var "base")

def clsExprP : ReverseCell → SExpr
  | .first => .app "relCls" [.lit 2, .lit 0, .lit 1, zS]
  | .interior | .last => .app "relCls"
      [.add (.mul (.lit 3) (.var "i")) (.lit 2), .mul (.lit 3) (.var "i"),
        .add (.mul (.lit 3) (.var "i")) (.lit 1),
        .app "cxV" [.add (.mul (.lit 3) (.sub (.var "i") (.lit 1))) (.lit 2),
          .add (.mul (.lit 3) (.var "i")) (.lit 2), zS]]

def valueExprP : ReverseCell → SExpr
  | .first => placedE "vMFirst" []
  | .interior => placedE "vMInt" [.var "i"]
  | .last => placedE "vMLast" [.var "i"]

def restB : List (String × Option SExpr) := [("s", some (.lit 2)), ("α", none)]

theorem source_fields_P (k : ReverseCell) (hk : k ≠ .last) :
    (row k).binders = ("base", some (.var "dim")) :: restB ∧
      (row k).assumes = some { ket := clsKet (clsExprP k) inWriter } ∧
      (row k).ensures = some { ket := clsKet (clsExprP k) (outWriter (valueExprP k)) } := by
  cases k
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact absurd rfl hk

/-! ### The cells at a placement -/

noncomputable def commandAt (k : ReverseCell) (v : String → Nat) (off : Nat) :
    BaseCom (v "dim") :=
  match k with
  | .first => maFirstRevComAt (v "dim") off (v "cb")
  | .interior => maIntRevComAt (v "dim") off (v "i") (v "cb")
  | .last => maLastRevComAt (v "dim") off (v "i") (v "cb")

def GeometryAt (k : ReverseCell) (off : Nat) (v : String → Nat) : Prop :=
  (k = .first ∨ 1 ≤ v "i") ∧ off + width k (v "i") ≤ v "cb" ∧ v "cb" < v "dim"

/-- the cell's `CX`s before its release, at the placement -/
def preAt (off : Nat) (k : ReverseCell) (i : Nat) (f : Nat → Bool) : Nat → Bool :=
  match k with
  | .first => cxA (off+2) (off+3) (cxA (off+2) (off+4) f)
  | .interior => cxA (off+(3*(i-1)+2)) (off+(3*i+2))
      (cxA (off+(3*i+2)) (off+3*(i+1)) (cxA (off+(3*i+2)) (off+(3*(i+1)+1)) f))
  | .last => cxA (off+(3*(i-1)+2)) (off+(3*i+2)) f

theorem preAt_eq (off : Nat) (k : ReverseCell) (i : Nat) (f : Nat → Bool) :
    preAt off k i f = shiftMap off (pre k i) f := by
  cases k with
  | first =>
    show _ = shiftMap off (fun f ↦ cxA 2 3 (cxA 2 4 f)) f
    rw [shiftMap_comp off (cxA 2 4) (cxA 2 3), ← cxA_shift, ← cxA_shift]
    simp only [preAt, Nat.add_comm]
  | interior =>
    show _ = shiftMap off (fun f ↦ cxA (3*(i-1)+2) (3*i+2)
      (cxA (3*i+2) (3*(i+1)) (cxA (3*i+2) (3*(i+1)+1) f))) f
    rw [shiftMap_comp off (cxA (3*i+2) (3*(i+1)+1))
        (fun f ↦ cxA (3*(i-1)+2) (3*i+2) (cxA (3*i+2) (3*(i+1)) f)),
      shiftMap_comp off (cxA (3*i+2) (3*(i+1))) (cxA (3*(i-1)+2) (3*i+2)),
      ← cxA_shift, ← cxA_shift, ← cxA_shift]
    simp only [preAt, Nat.add_comm]
  | last =>
    show _ = shiftMap off (cxA (3*(i-1)+2) (3*i+2)) f
    rw [← cxA_shift]
    simp only [preAt, Nat.add_comm]

theorem clsL_shift (off A Q0 Q1 : Nat) (F : (Nat → Bool) → Nat → Bool) (f : Nat → Bool) :
    clsL (off + A) (off + Q0) (off + Q1) (shiftMap off F f) =
      clsL A Q0 Q1 (F (fun j ↦ f (j + off))) := by
  unfold clsL
  rw [Nat.add_comm off A, Nat.add_comm off Q0, Nat.add_comm off Q1, shiftMap_at, shiftMap_at,
    shiftMap_at]

theorem down_clr (off cb z : Nat) (h : off ≤ cb) :
    (fun j ↦ Nat.testBit (clr1 cb z) (j + off)) = Nat.testBit (clr1 (cb - off) (z / 2 ^ off)) := by
  funext j
  rw [testBit_clr1, testBit_clr1, Nat.testBit_div_two_pow]
  by_cases hj : j + off = cb
  · rw [ite_eq_left hj, ite_eq_left (by omega)]
  · rw [ite_eq_right hj, ite_eq_right (by omega)]

/-- one cell at its placement on a pair of labels of the same relation class -/
theorem cell_pair_at (k : ReverseCell) (hk : k ≠ .last) (v : String → Nat) (off : Nat)
    (h : GeometryAt k off v) (f g : Nat → Bool)
    (hfr : f (v "cb") = false) (hgr : g (v "cb") = false)
    (hcls : clsL (off + relW k (v "i")) (off + q0W k (v "i")) (off + q1W k (v "i"))
        (preAt off k (v "i") f) =
      clsL (off + relW k (v "i")) (off + q0W k (v "i")) (off + q1W k (v "i"))
        (preAt off k (v "i") g)) :
    c_eval (commandAt k v off) (outerOf (v "dim") f g) =
      (1 / 2 : ℂ) • mix (v "dim") [v "cb"]
        (outerOf (v "dim") (shiftMap off (action k (v "i")) f)
          (shiftMap off (action k (v "i")) g)) := by
  obtain ⟨hk1, hw, hd⟩ := h
  cases k with
  | first =>
    simp only [width] at hw
    show _ = (1 / 2 : ℂ) • mix (v "dim") [v "cb"]
      (outerOf (v "dim") (shiftMap off vMFirst f) (shiftMap off vMFirst g))
    rw [vMFirst_shift]
    simp only [commandAt, maFirstRevComAt, c_eval_useq]
    rw [HoareAddNoCarryCoherent.cnot_pair _ _ _ (by omega) (by omega) (by omega),
      HoareAddNoCarryCoherent.cnot_pair _ _ _ (by omega) (by omega) (by omega)]
    exact relCom_pair_cls _ (off+0) (off+1) (off+2) _ (by omega) (by omega) (by omega) hd
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ _
      (by simp (disch := omega) only [cxA, update_neq]; exact hfr)
      (by simp (disch := omega) only [cxA, update_neq]; exact hgr) hcls
  | interior =>
    have hi : 1 ≤ v "i" := by simpa using hk1
    simp only [width] at hw
    show _ = (1 / 2 : ℂ) • mix (v "dim") [v "cb"]
      (outerOf (v "dim") (shiftMap off (vMInt (v "i")) f) (shiftMap off (vMInt (v "i")) g))
    rw [vMInt_shift]
    simp only [commandAt, maIntRevComAt, c_eval_useq]
    rw [HoareAddNoCarryCoherent.cnot_pair _ _ _ (by omega) (by omega) (by omega),
      HoareAddNoCarryCoherent.cnot_pair _ _ _ (by omega) (by omega) (by omega),
      HoareAddNoCarryCoherent.cnot_pair _ _ _ (by omega) (by omega) (by omega)]
    exact relCom_pair_cls _ _ _ _ _ (by omega) (by omega) (by omega) hd (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) _ _
      (by simp (disch := omega) only [cxA, update_neq]; exact hfr)
      (by simp (disch := omega) only [cxA, update_neq]; exact hgr) hcls
  | last => exact absurd rfl hk

/-- the unshifted cell's released bits of a word with a cleared record -/
theorem action_bits (k : ReverseCell) (i cb x q : Nat) (hw : width k i ≤ cb) :
    action k i (Nat.testBit (clr1 cb x)) q = (joinW cb (word k i x) x).testBit q := by
  have hl := action_local k i
  rw [testBit_joinW, testBit_word]
  by_cases hq : q < width k i
  · rw [ite_eq_left (by omega), hl.1 _ (Nat.testBit x) (fun r hr ↦ by
      rw [testBit_clr1, ite_eq_right (by omega)]) q hq]
  · rw [hl.2 _ q hq, testBit_clr1]
    by_cases hqc : q < cb
    · rw [ite_eq_left hqc, ite_eq_right (by omega), hl.2 _ q hq]
    · rw [ite_eq_right hqc]

/-- the placed cell's released label of a word with a cleared record is the row's output word -/
theorem action_word_at (k : ReverseCell) (dim i cb off z : Nat) (hw : off + width k i ≤ cb) :
    f_to_vec dim (shiftMap off (action k i) (Nat.testBit (clr1 cb z))) =
      FormalRV.Audit.Shared.WordContract.word dim (joinW cb (placeW off (word k i) z) z) := by
  apply f_to_vec_congr
  intro q _
  rw [testBit_joinW, testBit_placeW]
  by_cases hq : off ≤ q
  · obtain ⟨j, rfl⟩ : ∃ j, q = j + off := ⟨q - off, by omega⟩
    rw [shiftMap_at, down_clr off cb z (by omega), action_bits k i (cb - off) _ j (by omega),
      testBit_joinW, Nat.add_sub_cancel, Nat.testBit_div_two_pow]
    by_cases h1 : j + off < cb
    · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right h1]
      by_cases h2 : j + off = cb
      · rw [ite_eq_left (by omega), ite_eq_left h2]
      · rw [ite_eq_right (by omega), ite_eq_right h2]
  · rw [shiftMap_below _ _ _ q (by omega), testBit_clr1, ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega)]

/-- the pair action of a placed cell on the words of one class -/
theorem cell_pairs_at (k : ReverseCell) (hk : k ≠ .last) (v : String → Nat) (off : Nat)
    (h : GeometryAt k off v) (s : Nat) :
    ∀ z z', z < 2 ^ v "dim" → z' < 2 ^ v "dim" → clsVal k (v "i") (z / 2 ^ off) = s →
      clsVal k (v "i") (z' / 2 ^ off) = s →
      forgetRest (v "dim") [v "cb"] (c_eval (commandAt k v off)
        (FormalRV.Audit.Shared.WordContract.word (v "dim") (clr1 (v "cb") z) *
          (FormalRV.Audit.Shared.WordContract.word (v "dim") (clr1 (v "cb") z'))ᴴ)) =
      forgetRest (v "dim") [v "cb"]
        (WordContract.word (v "dim") (joinW (v "cb") (placeW off (word k (v "i")) z) z) *
          (FormalRV.Audit.Shared.WordContract.word (v "dim")
            (joinW (v "cb") (placeW off (word k (v "i")) z') z'))ᴴ) := by
  intro z z' _ _ hc hc'
  have hcls := clsL_of_clsVal k (v "i") _ _ h.1 (hc.trans hc'.symm)
  have hwc : width k (v "i") ≤ v "cb" - off := by have := h.2.1; omega
  have hcl (x : Nat) : clsL (off + relW k (v "i")) (off + q0W k (v "i")) (off + q1W k (v "i"))
      (preAt off k (v "i") (Nat.testBit (clr1 (v "cb") x))) =
      clsL (relW k (v "i")) (q0W k (v "i")) (q1W k (v "i"))
        (pre k (v "i") (Nat.testBit (x / 2 ^ off))) := by
    rw [preAt_eq, clsL_shift, down_clr off _ x (by have := h.2.1; omega),
      cls_clr k _ _ _ h.1 hwc]
  rw [WordContract.word_outer, cell_pair_at k hk v off h _ _ (record_clean _ z)
    (record_clean _ z') (by rw [hcl z, hcl z']; exact hcls)]
  have hmix := FormalRV.QParamSpec.BasisMixedEventDistance.forgetRest_normalized_mix (v "dim")
    [v "cb"] [v "cb"] (fun w hw ↦ hw)
    (outerOf (v "dim") (shiftMap off (action k (v "i")) (Nat.testBit (clr1 (v "cb") z)))
      (shiftMap off (action k (v "i")) (Nat.testBit (clr1 (v "cb") z'))))
  rw [List.length_singleton, pow_one] at hmix
  rw [hmix]
  unfold outerOf
  rw [action_word_at k _ _ _ off z h.2.1, action_word_at k _ _ _ off z' h.2.1]

/-! ### The placed row -/

theorem geometry_of_requires_P (k : ReverseCell) (hk : k ≠ .last) (F : Nat) (c : Ctx)
    (v : String → Nat) (off : Nat)
    (hd : c.lookupVar "dim" = (v "dim" : ℂ)) (hi : c.lookupVar "i" = (v "i" : ℂ))
    (hcb : c.lookupVar "cb" = (v "cb" : ℂ)) (hb : c.lookupVar "base" = (off : ℂ))
    (hr : SProp'.holds gDefs F c (row k).requires) : GeometryAt k off v := by
  cases k with
  | first =>
    unfold row firstRow at hr
    simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any,
      evalF_add_any, hd, hcb, hb,
      ← Nat.cast_add, toI_natCast] at hr
    norm_num at hr
    norm_cast at hr
    simpa [GeometryAt, width] using hr
  | interior =>
    unfold row interiorRow at hr
    simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any,
      evalF_add_any, evalF_mul_any, hd, hi, hcb, hb,
      ← Nat.cast_mul, ← Nat.cast_add, toI_natCast] at hr
    norm_num at hr
    norm_cast at hr
    obtain ⟨h1, h2, h3⟩ := hr
    exact ⟨Or.inr h1, by simp only [width]; omega, h3⟩
  | last => exact absurd rfl hk

theorem cls_value_P (k : ReverseCell) (hk : k ≠ .last) (F : Nat) (c : Ctx) (i off z : Nat)
    (hi : c.lookupVar "i" = (i : ℂ)) (hb : c.lookupVar "base" = (off : ℂ))
    (hz : c.lookupVar "z" = (z : ℂ)) (hk1 : k = .first ∨ 1 ≤ i) :
    SExpr.evalF gDefs (F+8) c (clsExprP k) = (clsVal k i (z / 2 ^ off) : ℂ) := by
  have vx (de : DefEnv) (f : Nat) : SExpr.evalF de f c zS = ((z / 2 ^ off : Nat) : ℂ) :=
    valN_shr _ _ _ _ _ z off (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ hb)
  have vi := fun f ↦ valN_var gDefs f c "i" i hi
  have v3 := fun f ↦ evalF_mul_nat gDefs f c (.lit 3) (.var "i") 3 i (evalF_lit_any _ _ _ _) (vi f)
  cases k with
  | first =>
    exact relCls_value (F+6) c _ _ _ _ 2 0 1 _ (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)
      (evalF_lit_any _ _ _ _) (vx _ _)
  | interior =>
    have hi1 : 1 ≤ i := by simpa using hk1
    have hcx : SExpr.evalF gDefs (F+7) c (.app "cxV"
        [.add (.mul (.lit 3) (.sub (.var "i") (.lit 1))) (.lit 2),
          .add (.mul (.lit 3) (.var "i")) (.lit 2), zS]) =
        (cxNat (3*(i-1)+2) (3*i+2) (z / 2 ^ off) : ℂ) := by
      rw [← evalF_defEnv_congr maDefs gDefs names definitions_agree
        definitions_closed (F+7) _ (by simp [CallsWithin, SExpr.appsOf, names, zS]) c]
      exact ma_cxV_value (F+3) c _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
          (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hi) (evalF_lit_any _ _ _ _) hi1))
          (evalF_lit_any _ _ _ _))
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
          (valN_var _ _ _ _ _ hi)) (evalF_lit_any _ _ _ _))
        (vx _ _)
    exact relCls_value (F+6) c _ _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (v3 _) (evalF_lit_any _ _ _ _)) (v3 _)
      (evalF_add_nat _ _ _ _ _ _ _ (v3 _) (evalF_lit_any _ _ _ _)) hcx
  | last => exact absurd rfl hk

theorem word_value_P (k : ReverseCell) (hk : k ≠ .last) (F : Nat) (c : Ctx) (a : Nat → ℂ)
    (i off z : Nat) (hi : c.lookupVar "i" = (i : ℂ)) (hb : c.lookupVar "base" = (off : ℂ))
    (hk1 : k = .first ∨ 1 ≤ i) :
    SExpr.evalF gDefs (F+8) ((ampCtx c a).withVar "z" (z : ℂ)) (valueExprP k) =
      (placeW off (word k i) z : ℂ) := by
  rw [← evalF_defEnv_congr maDefs gDefs names definitions_agree definitions_closed
    (F+8) (valueExprP k)
    (by cases k <;> simp [CallsWithin, valueExprP, placedE, SExpr.appsOf, names]) _]
  cases k with
  | first =>
    exact placed_value (F+8) c a off z "vMFirst" [] vMFirstNat hb
      (ma_vMFirst_value (F+1) _ _ _ (shr_value _ c a off z hb))
  | interior =>
    exact placed_value (F+8) c a off z "vMInt" [.var "i"]
      (vMIntNat i) hb
      (ma_vMInt_value F _ _ _ i _ (HoareForwardSource.var_value _ _ c a z "i" i (by decide) hi)
        (shr_value _ c a off z hb) (by simpa using hk1))
  | last => exact absurd rfl hk

/-- The placed relation-class row of each measured reverse cell the adder calls, from its
own gates at the placement. -/
theorem placed_row (k : ReverseCell) (hk : k ≠ .last) (F : Nat) (c : Ctx) (v : String → Nat) :
    PlacedRow (row k) gDefs (F+8) (context c v) (v "dim")
      (commandAt k v) := by
  apply placedRow_of_blocks (row k) gDefs (F+8) _ (v "dim") restB (source_fields_P k hk).1
  intro off _
  unfold Block
  intro s hs g hr
  have hs2 : s < 2 := by rwa [valN_toN (evalF_lit_any _ _ _ _)] at hs
  let c0 : Ctx := (context c v).withVar "base" (off : ℂ)
  let cc : Ctx := ampCtx (c0.withVar "s" (s : ℂ)) g
  change SProp'.holds _ _ cc _ at hr
  have lk : ∀ (nm : String), nm ≠ "s" → nm ≠ "base" →
      cc.lookupVar nm = (context c v).lookupVar nm := fun nm h1 h2 ↦ by
    show (c0.withVar "s" (s : ℂ)).lookupVar nm = _
    rw [lookupVar_withVar_ne' _ _ _ _ (Ne.symm h1), lookupVar_withVar_ne' _ _ _ _ (Ne.symm h2)]
  have hd : cc.lookupVar "dim" = (v "dim" : ℂ) := by
    rw [lk _ (by decide) (by decide)]; exact context_dim c v
  have hcb : cc.lookupVar "cb" = (v "cb" : ℂ) := by
    rw [lk _ (by decide) (by decide)]; exact context_cb c v
  have hi : cc.lookupVar "i" = (v "i" : ℂ) := by
    rw [lk _ (by decide) (by decide)]; exact context_i c v
  have hb : cc.lookupVar "base" = (off : ℂ) := by
    show (c0.withVar "s" (s : ℂ)).lookupVar "base" = _
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]
    exact lookupVar_withVar_shadows _ _ _
  have hG : GeometryAt k off v := geometry_of_requires_P k hk (F+8) cc v off hd hi hcb hb hr
  have hsv : cc.lookupVar "s" = (s : ℂ) := lookupVar_withVar_shadows _ _ _
  have hzi : ∀ z : Nat, (cc.withVar "z" (z : ℂ)).lookupVar "i" = (v "i" : ℂ) := fun z ↦ by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hi
  have hzb : ∀ z : Nat, (cc.withVar "z" (z : ℂ)).lookupVar "base" = (off : ℂ) := fun z ↦ by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hb
  have hzz : ∀ z : Nat, (cc.withVar "z" (z : ℂ)).lookupVar "z" = (z : ℂ) := fun z ↦
    lookupVar_withVar_shadows _ _ _
  have hb0 : (c0.withVar "s" (s : ℂ)).lookupVar "base" = (off : ℂ) := hb
  have hi0 : (c0.withVar "s" (s : ℂ)).lookupVar "i" = (v "i" : ℂ) := hi
  exact blockAt_of_clsPairs { row k with binders := restB } gDefs (F+8) (v "dim") cc
    (commandAt k v off) (clsExprP k) (valueExprP k) (v "cb") s
    (fun z ↦ clsVal k (v "i") (z / 2 ^ off)) (placeW off (word k (v "i")))
    (source_fields_P k hk).2.1 (source_fields_P k hk).2.2 hd hcb hsv hG.2.2 hs2
    (fun z ↦ by cases k <;> exact clsN_lt _ _ _ _)
    (fun z ↦ cls_value_P k hk F _ (v "i") off z (hzi z) (hzb z) (hzz z) hG.1)
    (fun z ↦ word_value_P k hk F _ g (v "i") off z hi0 hb0 hG.1)
    (cell_pairs_at k hk v off hG s)

theorem requires_of_geometry_P (k : ReverseCell) (hk : k ≠ .last) (F : Nat) (c : Ctx)
    (v : String → Nat) (off : Nat)
    (hd : c.lookupVar "dim" = (v "dim" : ℂ)) (hi : c.lookupVar "i" = (v "i" : ℂ))
    (hcb : c.lookupVar "cb" = (v "cb" : ℂ)) (hb : c.lookupVar "base" = (off : ℂ))
    (h : GeometryAt k off v) : SProp'.holds gDefs F c (row k).requires := by
  obtain ⟨h1, h2, h3⟩ := h
  cases k with
  | first =>
    simp only [width] at h2
    exact ⟨holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hb)
        (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ hcb) h2,
      holds_lt _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hcb) (valN_var _ _ _ _ _ hd) h3⟩
  | interior =>
    have hi1 : 1 ≤ v "i" := by simpa using h1
    simp only [width] at h2
    exact ⟨holds_le _ _ _ _ _ 1 _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hi) hi1,
      holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (valN_var _ _ _ _ _ hb) (evalF_mul_nat _ _ _ _ _ 3 _ (evalF_lit_any _ _ _ _)
          (valN_var _ _ _ _ _ hi))) (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ hcb) (by omega),
      holds_lt _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hcb) (valN_var _ _ _ _ _ hd) h3⟩
  | last => exact absurd rfl hk

/-- The placed row alone gives the placed cell's pair action on the words of each class. -/
theorem row_pairsP (k : ReverseCell) (hk : k ≠ .last) (F : Nat) (c : Ctx) (v : String → Nat)
    (off : Nat) (hoff : off < v "dim") (C : Nat → BaseCom (v "dim")) (hG : GeometryAt k off v)
    (hrow : PlacedRow (row k) gDefs (F+8) (context c v) (v "dim") C) (s : Nat) (hs : s < 2) :
    ∀ z z', z < 2 ^ v "dim" → z' < 2 ^ v "dim" → clsVal k (v "i") (z / 2 ^ off) = s →
      clsVal k (v "i") (z' / 2 ^ off) = s →
      forgetRest (v "dim") [v "cb"] (c_eval (C off)
        (FormalRV.Audit.Shared.WordContract.word (v "dim") (clr1 (v "cb") z) *
          (FormalRV.Audit.Shared.WordContract.word (v "dim") (clr1 (v "cb") z'))ᴴ)) =
      forgetRest (v "dim") [v "cb"]
        (WordContract.word (v "dim") (joinW (v "cb") (placeW off (word k (v "i")) z) z) *
          (FormalRV.Audit.Shared.WordContract.word (v "dim")
            (joinW (v "cb") (placeW off (word k (v "i")) z') z'))ᴴ) := by
  have hb := block_of_placedRow (row k) gDefs (F+8) (context c v) (v "dim") restB
    (source_fields_P k hk).1 C hrow off hoff
  unfold Block at hb
  have hb' := hb s (by rw [valN_toN (evalF_lit_any _ _ _ _)]; exact hs)
  let c0 : Ctx := ((context c v).withVar "base" (off : ℂ)).withVar "s" (s : ℂ)
  have lk : ∀ (nm : String), nm ≠ "s" → nm ≠ "base" →
      c0.lookupVar nm = (context c v).lookupVar nm := fun nm h1 h2 ↦ by
    show (((context c v).withVar "base" (off : ℂ)).withVar "s" (s : ℂ)).lookupVar nm = _
    rw [lookupVar_withVar_ne' _ _ _ _ (Ne.symm h1), lookupVar_withVar_ne' _ _ _ _ (Ne.symm h2)]
  have hd : c0.lookupVar "dim" = (v "dim" : ℂ) := by
    rw [lk _ (by decide) (by decide)]; exact context_dim c v
  have hcb : c0.lookupVar "cb" = (v "cb" : ℂ) := by
    rw [lk _ (by decide) (by decide)]; exact context_cb c v
  have hi : c0.lookupVar "i" = (v "i" : ℂ) := by
    rw [lk _ (by decide) (by decide)]; exact context_i c v
  have hb0 : c0.lookupVar "base" = (off : ℂ) := by
    show (((context c v).withVar "base" (off : ℂ)).withVar "s" (s : ℂ)).lookupVar "base" = _
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]
    exact lookupVar_withVar_shadows _ _ _
  exact clsPairs_of_blockAt { row k with binders := restB } gDefs (F+8) (v "dim") c0 (C off)
    (clsExprP k) (valueExprP k) (v "cb") s (fun z ↦ clsVal k (v "i") (z / 2 ^ off))
    (placeW off (word k (v "i"))) (source_fields_P k hk).2.1 (source_fields_P k hk).2.2 hd hcb
    (lookupVar_withVar_shadows _ _ _) hG.2.2
    (fun g z ↦ cls_value_P k hk F _ (v "i") off z
      (by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hi)
      (by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hb0)
      (lookupVar_withVar_shadows _ _ _) hG.1)
    (fun g z ↦ word_value_P k hk F c0 g (v "i") off z hi hb0 hG.1)
    (fun g ↦ hb' g (requires_of_geometry_P k hk (F+8) _ v off hd hi hcb hb0 hG))

/-- The actual source call, placed at `off`, lowers to the cell's placed command. -/
theorem lowerAt (k : ReverseCell) (hk : k ≠ .last) (G : Nat) (v : String → Nat) (aenv : ArrEnv)
    (env : VarEnv) (off : Nat) :
    (elabAt gGadgets aenv (G + elabDepth k) env (call k v)).toBaseCom aenv (v "dim") env off =
      some (commandAt k v off) := by
  cases k with
  | first => rfl
  | interior => rfl
  | last => exact absurd rfl hk

/-- Every placed source row is a universal Hoare contract for its parsed gadget at every
placement. -/
theorem parsedP (k : ReverseCell) (hk : k ≠ .last) (F G : Nat) (c : Ctx) (v : String → Nat)
    (aenv : ArrEnv) (env : VarEnv) :
    (∀ off, (elabAt gGadgets aenv (G + elabDepth k) env (call k v)).toBaseCom
        aenv (v "dim") env off = some (commandAt k v off)) ∧
      PlacedRow (row k) gDefs (F+8) (context c v) (v "dim") (commandAt k v) :=
  ⟨lowerAt k hk G v aenv env, placed_row k hk F c v⟩

#verify_clean row_pairsP
#verify_clean parsedP

#verify_clean cell_pairs_at
#verify_clean placed_row

#verify_clean relCls_value
#verify_clean cls_value
#verify_clean cell_pair
#verify_clean cell_pairs
#verify_clean block
#verify_clean row_pairs
#verify_clean lower
#verify_clean parsed
#verify_clean source_coverage

end FormalRV.Audit.Gidney2025.HoareReverseSource
