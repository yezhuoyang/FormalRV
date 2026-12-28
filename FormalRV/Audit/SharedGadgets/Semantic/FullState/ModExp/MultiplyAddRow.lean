import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplyAddWords

/-!
# The parsed row words of `gMultiplyAddRwLoaded`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MultiplyAddRow` that
read no program: `maTgE`, `maSrE`, `maNZE`, `maNRE`, `maClrEc`, `maPreEc`, `maGpsArgsc`, `maValEc`
and 6 more. CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MultiplyAddRow` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false

/-! ### `gMultiplyAddRwLoaded`: the parsed row -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr)
open FormalRV.Audit.SharedGadgets.WordContract
open Matrix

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

/-- the names the row's words read, the control through `ctrlN` -/
abbrev maBindsC (ctrlN : String) (dim wE wM W bits g L pb wb az eb ew m pass nW tSize ctrl cb :
    Nat) : List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("wMul", wM), ("W", W), ("bits", bits), ("gSep", g),
    ("pieceLen", L), ("pBase", pb), ("wBase", wb), ("addrZone", az), ("eBase", eb),
    ("eWin", ew), ("m", m), ("pass", pass), ("numWinMul", nW), ("tSize", tSize),
    (ctrlN, ctrl), ("cb", cb)]

/-- a context binding a list binds every sublist -/
theorem _root_.FormalRV.Audit.SharedGadgets.WordContract.Binds.mono {c : Ctx}
    {xs ys : List (String × Nat)} (h : Binds c ys)
    (hs : ∀ p ∈ xs, p ∈ ys) : Binds c xs :=
  fun p hp ↦ h p (hs p hp)

/-- the lookups the clears and the zone size read -/
abbrev zoneBindsC (ctrlN : String) (wE wM bits pb wb az nW ctrl : Nat) : List (String × Nat) :=
  [("wExp", wE), ("wMul", wM), ("bits", bits), ("pBase", pb), ("wBase", wb), ("addrZone", az),
    ("numWinMul", nW), (ctrlN, ctrl)]

section MAValues

variable {dim wE wM W bits g L pb wb az eb ew m pass nWin nW tSize ctrl cb : Nat}

section Generic

variable {ctrlN : String}

theorem maW_value (cc : Ctx) (hE : cc.lookupVar "wExp" = (wE : ℂ))
    (hM : cc.lookupVar "wMul" = (wM : ℂ)) (de : DefEnv) (fu : Nat) :
    SExpr.evalF de fu cc lwWE = ((wE + wM : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hE) (valN_var _ _ _ _ _ hM)

end Generic

end MAValues

end FormalRV.Audit.SharedGadgets.FullState
