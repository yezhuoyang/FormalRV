import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplicationWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplyAddRow
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Congr.BlockFieldCongr
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# The parsed row words of `gMultiplicationRwLoaded`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MultiplicationRow` that read no
program: `mulNRE`, `mulPreEc`, `mulArgsc`, `mulQEc`, `mulHI`, `mulBindsC`. CainXu2026 and GidneyEkera2021 use
them. `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MultiplicationRow` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### `gMultiplicationRwLoaded`: the parsed row -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open GEWordContract
open Matrix
open FormalRV.Audit.GidneyEkera2021.HoareLoadedStateValue (mulPN mulWN)
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn)

/-! #### The parsed row -/

def mulNRE : SExpr :=
  ((SExpr.lit 2).mul (.var "numWinMul")).mul (.app "measLookupAdd" [lwWE, .var "W"])

def mulPreEc (ctrlN : String) (Z : SExpr) : SExpr :=
  .app "setReg" [maClrEc ctrlN Z, .var "cb", mulNRE, .lit 0]

def mulArgsc (Z : SExpr) : List SExpr :=
  [.var "bits", .var "wExp", .var "wMul", .app "getReg" [Z, .var "pBase", .var "bits"],
    .app "getReg" [Z, .var "wBase", .var "bits"],
    .app "getReg" [Z, (SExpr.var "eBase").add ((SExpr.var "eWin").mul (.var "wExp")),
      .var "wExp"], .var "m", .var "numWinMul", .var "tSize"]

def mulQEc (ctrlN : String) (Z : SExpr) : SExpr :=
  .app "setReg" [.app "setReg" [maClrEc ctrlN Z, .var "pBase", .var "bits",
    .app "geMulP" (mulArgsc Z)], .var "wBase", .var "bits", .app "geMulW" (mulArgsc Z)]

def mulHI : SExpr := (SExpr.var "cb").add mulNRE

abbrev mulBinds (dim wE wM W bits g L pb wb az eb ew m nWin nW tSize ctrl cb : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("wMul", wM), ("W", W), ("bits", bits), ("gSep", g),
    ("pieceLen", L), ("pBase", pb), ("wBase", wb), ("addrZone", az), ("eBase", eb),
    ("eWin", ew), ("m", m), ("numWin", nWin), ("numWinMul", nW), ("tSize", tSize),
    ("ctrl", ctrl), ("cb", cb)]

/-- the names the row's words read, the control through `ctrlN` -/
abbrev mulBindsC (ctrlN : String) (dim wE wM W bits g L pb wb az eb ew m nW tSize ctrl cb : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("wMul", wM), ("W", W), ("bits", bits), ("gSep", g),
    ("pieceLen", L), ("pBase", pb), ("wBase", wb), ("addrZone", az), ("eBase", eb),
    ("eWin", ew), ("m", m), ("numWinMul", nW), ("tSize", tSize), (ctrlN, ctrl), ("cb", cb)]

end GEFullStatePilot
