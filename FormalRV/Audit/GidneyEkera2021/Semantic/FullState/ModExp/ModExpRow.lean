import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.ModExpWords

/-!
# The parsed row words of `gModExpIdealLoaded`

This module states the words of the `gModExpIdealLoaded` row through the production value lemmas of
`measLaChain` and `geModState`: the state after the multiplications (`meStEc`), the input and output
words (`mePreEc`, `meQEc`, `meHI`) and the binding lists (`meBinds`, `meBindsC`). The defines the words
read are collected in `meBuild`, and `me_ev` shows that a closed word reads the same in any table that
agrees on them.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### `gModExpIdealLoaded`: the parsed row -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs)
open GEWordContract
open Matrix

/-! #### `measLaChain` and `geModState`, through the production value lemmas -/

theorem geDefs_same : FormalRV.Audit.GidneyEkera2021.SemanticProof.geDefs =
    FormalRV.Audit.GidneyEkera2021.ResourceProof.geDefs := rfl

def mlcNames : List String := "measLaChain" :: laNames

theorem mlc_agree : DefAgreeOn geDefs newDefs mlcNames := by
  intro nm hnm
  rcases List.mem_cons.mp hnm with rfl | h
  · rfl
  · rw [← geDefs_same]; exact la_agree nm h

theorem mlc_closed : DefClosedOn geDefs mlcNames := by
  intro nm hnm d hd x hx
  rcases List.mem_cons.mp hnm with rfl | h
  · rw [FormalRV.Audit.GidneyEkera2021.ResourceProof.measLaChain_lookup] at hd
    cases hd
    revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, mlcNames, laNames]
  · exact List.mem_cons_of_mem _ (la_closed nm h d (by rw [geDefs_same]; exact hd) x hx)

/-- the state after the multiplications, the exponent register read through `expN` and the
machine word given by `Z` -/
def meStEc (expN : String) (Z : SExpr) : SExpr :=
  .app "geModState" [.var "numMults", .var "bits", .var "wExp", .var "wMul",
    .app "getReg" [Z, .var "pBase", .var "bits"],
    .app "getReg" [Z, .var "wBase", .var "bits"],
    .app "getReg" [Z, .var expN, (SExpr.var "numMults").mul (.var "wExp")],
    .var "numWinMul", .var "tSize"]

def meNRE : SExpr :=
  .app "measLaChain" [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"]

def mePreEc (ctrlN : String) (Z : SExpr) : SExpr :=
  .app "setReg" [maClrEc ctrlN Z, .var "cb", meNRE, .lit 0]

def meQEc (ctrlN expN : String) (Z : SExpr) : SExpr :=
  .app "setReg" [.app "setReg" [maClrEc ctrlN Z, .var "pBase", .var "bits",
    (meStEc expN Z).mod ((SExpr.lit 2).pow (.var "bits"))], .var "wBase", .var "bits",
    (meStEc expN Z).fdiv ((SExpr.lit 2).pow (.var "bits"))]

def meHI : SExpr := (SExpr.var "cb").add meNRE

/-- GE2021's `gModExpIdealLoaded` names, with its lookup-output area -/
abbrev meBinds (dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("wMul", wM), ("W", W), ("bits", bits), ("gSep", g),
    ("pieceLen", L), ("pBase", pb), ("wBase", wb), ("outBase", ob), ("addrZone", az),
    ("expWire", xw), ("numMults", nM), ("numWin", nWin), ("numWinMul", nW), ("tSize", tSize),
    ("ctrl", ctrl), ("cb", cb), ("nA", nA)]

/-- the names the row's words read, the control through `ctrlN` and the exponent register
through `expN` -/
abbrev meBindsC (ctrlN expN : String) (dim wE wM W bits g L pb wb az xw nM nW tSize ctrl cb :
    Nat) : List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("wMul", wM), ("W", W), ("bits", bits), ("gSep", g),
    ("pieceLen", L), ("pBase", pb), ("wBase", wb), ("addrZone", az), (expN, xw),
    ("numMults", nM), ("numWinMul", nW), ("tSize", tSize), (ctrlN, ctrl), ("cb", cb)]

/-! #### The words' defines, in any table that agrees on them -/

/-- the defines the mod-exp words read besides the machine word they are given -/
def meBuild : List String := lwBuild ++ ["measLaChain"]

theorem meBuild_closed : DefClosedOn newDefs meBuild := by
  intro nm hnm d hd
  simp only [meBuild, lwBuild, laBuild, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl <;> (conv at hd => lhs; whnf) <;> cases hd <;>
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, meBuild, lwBuild, laBuild]

theorem meBuild_lw {de : DefEnv} (hde : DefAgreeOn newDefs de meBuild) :
    DefAgreeOn newDefs de lwBuild :=
  fun nm h ↦ hde nm (List.mem_append_left _ h)

/-- a closed word reads the same in any table that agrees on `meBuild` -/
theorem me_ev (de : DefEnv) (hde : DefAgreeOn newDefs de meBuild) (fuel : Nat) (e : SExpr)
    (he : FormalRV.QParamSpec.QParamSpec.DefCongr.CallsWithin meBuild e) (cc : Ctx) :
    SExpr.evalF de fuel cc e = SExpr.evalF newDefs fuel cc e :=
  (evalF_defEnv_congr newDefs de meBuild hde meBuild_closed fuel e he cc).symm

section MEValues

variable {dim wE wM W bits g L pb wb az xw rb nM nWin nW tSize ctrl cb nA : Nat}

section Generic

variable {ctrlN expN : String}

theorem meNR_valueC (F : Nat) (cc : Ctx)
    (h : Binds cc (meBindsC ctrlN expN dim wE wM W bits g L pb wb az xw nM nW tSize ctrl cb)) :
    SExpr.evalF newDefs (F + 6) cc meNRE = ((nM * (2 * nW * laM (wE + wM) W) : Nat) : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  unfold meNRE
  rw [ge_call mlcNames mlc_agree mlc_closed (by simp [mlcNames]) (F + 5) cc _ [wE, wM, W, nM, nW]
    (by simp only [List.map_cons, List.map_nil, v _ _ (h.get "wExp" wE), v _ _ (h.get "wMul" wM),
      v _ _ (h.get "W" W), v _ _ (h.get "numMults" nM), v _ _ (h.get "numWinMul" nW)]),
    show F + 5 + 1 = F + 1 + 5 by omega]
  refine (FormalRV.Audit.GidneyEkera2021.ResourceProof.measLaChain_value (F + 1) cc _ _ _ _ _ wE wM
    W nM nW (fun f ↦ evalF_lit_any _ _ _ _) (fun f ↦ evalF_lit_any _ _ _ _) (fun f ↦ evalF_lit_any _ _ _ _)
    (fun f ↦ evalF_lit_any _ _ _ _) (fun f ↦ evalF_lit_any _ _ _ _)).trans ?_
  congr 1
  unfold FormalRV.Audit.GidneyEkera2021.ResourceProof.measLaChainN
  show 2 * nM * nW * laM (wE + wM) W = nM * (2 * nW * laM (wE + wM) W)
  ring

theorem meNR_valueCD (de : DefEnv) (hde : DefAgreeOn newDefs de meBuild) (F : Nat) (cc : Ctx)
    (h : Binds cc (meBindsC ctrlN expN dim wE wM W bits g L pb wb az xw nM nW tSize ctrl cb)) :
    SExpr.evalF de (F + 6) cc meNRE = ((nM * (2 * nW * laM (wE + wM) W) : Nat) : ℂ) := by
  rw [me_ev de hde _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.CallsWithin,
    FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, meNRE, meBuild, lwBuild, laBuild]) cc]
  exact meNR_valueC F cc h

theorem mePreEc_valueD (de : DefEnv) (hde : DefAgreeOn newDefs de meBuild) (F : Nat) (cc : Ctx)
    {Z : SExpr} {z : Nat}
    (h : Binds cc (meBindsC ctrlN expN dim wE wM W bits g L pb wb az xw nM nW tSize ctrl cb))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF de fu cc Z = (z : ℂ)) :
    SExpr.evalF de (F + 7) cc (mePreEc ctrlN Z) =
      (maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (nM * (2 * nW * laM (wE + wM) W)) z : ℂ) :=
  setReg_value de ((hde _ (by simp [meBuild, lwBuild, laBuild])).symm.trans new_setReg_lookup)
    (F + 6) cc _ _ _ _ _ cb _ 0
    (maClrEc_valueD de (meBuild_lw hde) F cc (h.mono (by simp)) hZ)
    (valN_var _ _ _ _ _ (h.get "cb" cb)) (meNR_valueCD de hde F cc h) (evalF_lit_any _ _ _ _)

theorem meHI_valueCD (de : DefEnv) (hde : DefAgreeOn newDefs de meBuild) (F : Nat) (cc : Ctx)
    (h : Binds cc (meBindsC ctrlN expN dim wE wM W bits g L pb wb az xw nM nW tSize ctrl cb)) :
    SExpr.evalF de (F + 6) cc meHI =
      ((cb + nM * (2 * nW * laM (wE + wM) W) : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "cb" cb)) (meNR_valueCD de hde F cc h)

end Generic

end MEValues

#verify_clean meBuild_closed
#verify_clean mePreEc_valueD
#verify_clean meHI_valueCD

end GEFullStatePilot
