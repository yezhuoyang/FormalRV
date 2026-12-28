import FormalRV.Audit.CainXu2026.Semantic.FullState.Qcla.Runway
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.PowerProductRelease
import FormalRV.QParamSpec.GenvCongr

/-!
# Cain–Xu rows of the gadgets shared with GE2021, transported

This module transports GE2021's checked rows of the gadgets that Cain–Xu shares with it. It shows
that the two define tables agree on the shared closure (`sharedGadgets`, `sharedDefs`,
`shared_genv`, `shared_agree`, `shared_closed`), defines `SameRow` (two spec blocks imposing the
same row), and proves `shared_transport` and `shared_back`. Cain–Xu's specs of the shared gadgets
then get their rows (`aci_parsedCall`, `mfl_parsedCall`, `had_parsedCall`, `cw_parsedCall`,
`mpp_parsedCall`, `pp_parsedCall`, `ppr_parsedCall`).
-/

set_option autoImplicit false

/-! ## The shared gadgets' rows, transported from GE2021

Fifteen gadgets are shared with GE2021. They have the same bodies in both sources, and the
proposed source carries GE2021's spec text byte for byte, with the defines its kets and requires
reach. `parsedCall_transport` moves each checked GE2021 row to CainXu's gadget and define
tables. Nothing about a gadget's gates is restated here. -/

namespace FormalRV.Audit.CainXu2026.Transport

open FormalRV.Audit.GidneyEkera2021 FormalRV.Audit.SharedGadgets
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Audit.SharedGadgets.SharedArithLeaves (MCtx)
open FormalRV.Audit.SharedGadgets.FullState (ChainCtx cpcBinds cpmBinds aciBinds cacBinds macBinds
  maclBinds ccBinds stridedBinds mflBinds hadBinds cwBinds mppBinds ppBinds pprBinds)
open FormalRV.Audit.SharedGadgets.WordContract (Binds)
open FormalRV.QParamSpec.GenvCongr
open FormalRV.Audit.CainXu2026.CxFullLeaves (cxNewDefs)

/-! ### The two tables agree on the shared closure -/

def sharedGadgets : List String :=
  ["cuccaroMAJ", "relocMajChain", "cuccaroUMA", "relocUmaChainRev", "relocAdder", "cPrepConst",
    "cPrepMasked", "addConstInto", "ctrlAddConst", "mulAccConst", "mulAccConstLow", "cxCascade",
    "accYSwapG", "mulFromLowConst", "hadamards", "copyWindowTo", "powerProduct",
    "powerProductRelease", "maskedPhaseParity"]

def sharedDefs : List String :=
  ["addConstWord", "addWord", "bit", "copySrc", "copyTgt", "copyWindow", "geAdderCarry",
    "geAdderMiddle", "getReg", "getRegS", "majChainWord", "majWord", "mulPrepWord", "setReg",
    "swapRegS", "umaWord", "xorBitAt", "xorReg", "xorRegS", "sqrt", "maskedPhase", "ppSpec",
    "ppWord", "parityPhase"]

/-- every call in the named gadgets' bodies stays among the names -/
def genvClosedB (genv : GadgetEnv) (S : List String) : Bool :=
  S.all fun n => match genv.find n with
    | some d => (callNames d.body).all fun x => S.contains x
    | none => true

theorem genv_closed_of_B {genv : GadgetEnv} {S : List String} (h : genvClosedB genv S = true) :
    ∀ n ∈ S, ∀ d, genv.find n = some d → ∀ x ∈ callNames d.body, x ∈ S := by
  intro n hn d hd x hx
  have h1 := List.all_eq_true.mp h n hn
  rw [hd] at h1
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h1 x hx)

theorem shared_genv : GenvAgree geGadgets cxGadgets sharedGadgets where
  find n hn := by
    simp only [sharedGadgets, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  closed := genv_closed_of_B (by decide +kernel)
  resolve n hn := by
    simp only [sharedGadgets, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem shared_agree : DefAgreeOn FullState.newDefs cxNewDefs sharedDefs := by
  intro nm hnm
  simp only [sharedDefs, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem shared_closed : DefClosedOn FullState.newDefs sharedDefs := by
  intro nm hnm d hd
  simp only [sharedDefs, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (conv at hd => lhs; whnf) <;> cases hd <;>
    simp [SExpr.appsOf, sharedDefs]

/-- a call node calls only the gadget it names -/
theorem call_in {n : String} {args : List GExpr} {m : MapExpr} (h : resolved n ∈ sharedGadgets) :
    ∀ x ∈ callNames (Circ.call n args m), x ∈ sharedGadgets := by
  intro x hx
  simp only [callNames, List.mem_singleton] at hx
  subst hx
  exact h

/-- the defines a spec block's kets and requires call, read off the block -/
macro "apps_ok" s:ident : tactic => `(tactic| (delta $s; simp [SpecBlock.appsOf, bindersAppsOf,
  Assertion.appsOf, Ket.appsOf, Writer.appsOf, Band.appsOf, SExpr.appsOf, SProp'.appsOf,
  sharedDefs]))

/-- two spec blocks that impose the same row: `Block` reads only these four fields, so a
paper's own `resource` clause may differ -/
structure SameRow (b1 b2 : SpecBlock) : Prop where
  binders : b1.binders = b2.binders
  requires : b1.requires = b2.requires
  assumes : b1.assumes = b2.assumes
  ensures : b1.ensures = b2.ensures

theorem SameRow.block {b1 b2 : SpecBlock} (h : SameRow b1 b2) {de : DefEnv} {fuel : Nat}
    {c : Ctx} {dim : Nat} {C : BaseCom dim} :
    Block b1 de fuel c dim C ↔ Block b2 de fuel c dim C := by
  unfold Block BlockAt
  rw [h.binders, h.requires, h.assumes, h.ensures]

theorem SameRow.apps {b1 b2 : SpecBlock} (h : SameRow b1 b2) :
    SpecBlock.appsOf b1 = SpecBlock.appsOf b2 := by
  simp only [SpecBlock.appsOf, h.binders, h.assumes, h.ensures]

/-- a checked GE2021 row of a shared gadget is CainXu's row of the same gadget -/
theorem shared_transport {b1 b2 : SpecBlock} (hb : SameRow b1 b2)
    (hbl : ∀ x ∈ SpecBlock.appsOf b2, x ∈ sharedDefs)
    (hreq : ∀ x ∈ SProp'.appsOf b2.requires, x ∈ sharedDefs)
    {aenv : ArrEnv} {F : Nat} {env : VarEnv} {call : Circ}
    (hcall : ∀ x ∈ callNames call, x ∈ sharedGadgets)
    {dim : Nat} {venv : List (String × Nat)} {fuel : Nat} {c : Ctx}
    (h : ∃ C : BaseCom dim, (elabAt geGadgets aenv F env call).toBaseCom aenv dim venv 0 = some C
      ∧ Block b1 FormalRV.Audit.GidneyEkera2021.FullState.newDefs fuel c dim C) :
    ∃ C : BaseCom dim, (elabAt cxGadgets aenv F env call).toBaseCom aenv dim venv 0 = some C
      ∧ Block b2 cxNewDefs fuel c dim C := by
  obtain ⟨C, hl, hB⟩ := parsedCall_transport shared_genv shared_agree shared_closed rfl
    (by rw [hb.apps]; exact hbl) (by rw [hb.requires]; exact hreq) hcall h
  exact ⟨C, hl, hb.block.mp hB⟩

/-- CainXu's row of a shared gadget gives GE2021's row, so that GE2021's `*_rowAction` lemmas can
read it -/
theorem shared_back {b1 b2 : SpecBlock} (hb : SameRow b1 b2)
    (hbl : ∀ x ∈ SpecBlock.appsOf b2, x ∈ sharedDefs)
    (hreq : ∀ x ∈ SProp'.appsOf b2.requires, x ∈ sharedDefs)
    {dim fuel : Nat} {c : Ctx} {C : BaseCom dim} (h : Block b2 cxNewDefs fuel c dim C) :
    Block b1 FormalRV.Audit.GidneyEkera2021.FullState.newDefs fuel c dim C :=
  (block_defEnv_congr FullState.newDefs cxNewDefs sharedDefs shared_agree shared_closed
    fuel b1 (by rw [hb.apps]; exact hbl) (by rw [hb.requires]; exact hreq) dim C c).mpr
    (hb.block.mpr h)

/-! ### CainXu's specs of the shared gadgets -/

qparmspec_def sACI from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "addConstInto"
qparmspec_def sMFL from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "mulFromLowConst"
qparmspec_def sHad from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "hadamards"
qparmspec_def sCW from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "copyWindowTo"
qparmspec_def sMPP from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "maskedPhaseParity"
qparmspec_def sPP from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "powerProduct"
qparmspec_def sPPR from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "powerProductRelease"

/-! ### The rows -/

theorem aci_parsedCall (F dim bits cst acc add : Nat) (c : Ctx)
    (hc : Binds c (aciBinds dim bits cst acc add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (F + 12) env
        (Circ.call "addConstInto" [GExpr.lit bits, GExpr.lit cst, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sACI cxNewDefs (F + 3) c dim C :=
  shared_transport (b1 := FullState.newACI) (b2 := sACI) ⟨rfl, rfl, rfl, rfl⟩
    (by apps_ok sACI) (by apps_ok sACI)
    (call_in (by decide))
    (FullState.aci_parsedCall F dim bits cst acc add c hc aenv env venv)

theorem mfl_parsedCall (F dim bits low cst cstInv reg acc add : Nat) (c : Ctx)
    (hc : Binds c (mflBinds dim bits low cst cstInv reg acc add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (F + 17) env
        (Circ.call "mulFromLowConst" [GExpr.lit bits, GExpr.lit low, GExpr.lit cst,
          GExpr.lit cstInv, GExpr.lit reg, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sMFL cxNewDefs (F + 6) c dim C :=
  shared_transport (b1 := FullState.newMFL) (b2 := sMFL) ⟨rfl, rfl, rfl, rfl⟩
    (by apps_ok sMFL) (by apps_ok sMFL)
    (call_in (by decide))
    (FullState.mfl_parsedCall F dim bits low cst cstInv reg acc add c hc aenv env venv)

theorem had_parsedCall (F G dim base n : Nat) (c : Ctx) (hc : Binds c (hadBinds dim base n))
    (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 3) env
        (Circ.call "hadamards" [GExpr.lit base, GExpr.lit n] MapExpr.idM)).toBaseCom
          aenv dim venv 0 = some C
      ∧ Block sHad cxNewDefs (F + 1) c dim C :=
  shared_transport (b1 := FullState.newHad) (b2 := sHad) ⟨rfl, rfl, rfl, rfl⟩
    (by apps_ok sHad) (by apps_ok sHad)
    (call_in (by decide))
    (FormalRV.Audit.GidneyEkera2021.FullState.had_parsedCall F G dim base n c hc aenv env venv)

theorem cw_parsedCall (F G dim w yBase j addrBase : Nat) (c : Ctx)
    (hc : Binds c (cwBinds dim w yBase j addrBase)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 3) env
        (Circ.call "copyWindowTo" [GExpr.lit w, GExpr.lit yBase, GExpr.lit j,
          GExpr.lit addrBase] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sCW cxNewDefs (F + 2 * w + 2) c dim C :=
  shared_transport (b1 := FullState.newCW) (b2 := sCW) ⟨rfl, rfl, rfl, rfl⟩
    (by apps_ok sCW) (by apps_ok sCW)
    (call_in (by decide))
    (FullState.cw_parsedCall F G dim w yBase j addrBase c hc aenv env venv)

theorem cx_maskedPhase_lookup : cxNewDefs.find? (fun p => p.1 == "maskedPhase") =
    some ("maskedPhase",
      { params := FullState.mpfParams, body := FullState.mpfPhaseBody }) := rfl

/-- `maskedPhaseParity`, CainXu's parsed call and its row, transported from GE2021 -/
theorem mpp_parsedCall (F G dim W kL kH pl ph tv cb : Nat) (tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (mppBinds dim W kL kH pl ph tv cb)) (aenv : ArrEnv)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 7) eenv
        (Circ.call "maskedPhaseParity" [GExpr.lit W, GExpr.lit kL, GExpr.lit kH, GExpr.lit pl,
          GExpr.lit ph, GExpr.lit tv, GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sMPP cxNewDefs (F + 3) c dim C :=
  shared_transport (b1 := FullState.newMPP) (b2 := sMPP) ⟨rfl, rfl, rfl, rfl⟩
    (by apps_ok sMPP) (by apps_ok sMPP)
    (call_in (by decide))
    (FullState.mpp_parsedCall F G dim W kL kH pl ph tv cb tb c hc aenv htb harr eenv venv)

theorem pp_parsedCall (F G dim k ab pp : Nat) (c : Ctx) (hc : Binds c (ppBinds dim k ab pp))
    (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 7) env
        (Circ.call "powerProduct" [GExpr.lit k, GExpr.lit ab, GExpr.lit pp] MapExpr.idM)).toBaseCom
          aenv dim venv 0 = some C
      ∧ Block sPP cxNewDefs (F + 4) c dim C :=
  shared_transport (b1 := FullState.newPP) (b2 := sPP) ⟨rfl, rfl, rfl, rfl⟩
    (by apps_ok sPP) (by apps_ok sPP)
    (call_in (by decide))
    (FormalRV.Audit.GidneyEkera2021.FullState.pp_parsedCall F G dim k ab pp c hc aenv env venv)

theorem ppr_parsedCall (F G dim k ab pp cb : Nat) (c : Ctx)
    (hc : Binds c (pprBinds dim k ab pp cb)) (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 10) env
        (Circ.call "powerProductRelease" [GExpr.lit k, GExpr.lit ab, GExpr.lit pp, GExpr.lit cb]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sPPR cxNewDefs (F + 5) c dim C :=
  shared_transport (b1 := FullState.newPPR) (b2 := sPPR) ⟨rfl, rfl, rfl, rfl⟩
    (by apps_ok sPPR) (by apps_ok sPPR)
    (call_in (by decide))
    (FormalRV.Audit.GidneyEkera2021.FullState.ppr_parsedCall F G dim k ab pp cb c hc aenv env venv)

#verify_clean shared_genv
#verify_clean shared_agree
#verify_clean shared_closed
#verify_clean aci_parsedCall
#verify_clean mfl_parsedCall
#verify_clean had_parsedCall
#verify_clean cw_parsedCall
#verify_clean mpp_parsedCall
#verify_clean pp_parsedCall
#verify_clean ppr_parsedCall

end FormalRV.Audit.CainXu2026.Transport
