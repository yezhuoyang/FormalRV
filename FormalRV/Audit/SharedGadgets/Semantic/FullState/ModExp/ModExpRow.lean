import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.ModExpWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplyAddRow
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Congr.BlockFieldCongr
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# The parsed row words of `gModExpIdealLoaded`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.ModExpRow` that read no program:
`meStEc`, `meNRE`, `mePreEc`, `meQEc`, `meHI`, `meBindsC`, `meBuild`. CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.ModExpRow` keeps the rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### `gModExpIdealLoaded`: the parsed row -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr)
open GEWordContract
open Matrix

/-! #### `measLaChain` and `geModState`, through the production value lemmas -/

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

end GEFullStatePilot
