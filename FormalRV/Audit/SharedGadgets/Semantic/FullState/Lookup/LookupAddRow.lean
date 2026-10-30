import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddChain
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Congr.BlockFieldCongr
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# The parsed row of `gLaRunwayAt`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LookupAddRow` that read no
program: `laBuild`, `laPcE`, `laPreEc`, `laQEc`, `laHI`, `laBindsN`. CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LookupAddRow` keeps the rows that read
`GE2021.prog`.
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
open Matrix

/-! #### The words' defines, in any table that agrees on them -/

/-- the defines the lookup-add's words read besides the machine word they are given -/
def laBuild : List String :=
  ["setReg", "getReg", "ceilDiv", "pieceCount", "halfLo", "halfHi", "runwayLookupAdd",
    "measQROM", "toffPP", "measPPRelease", "measUnlookup", "measLookupAdd"]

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

def laHI : SExpr := (SExpr.var "cb").add (.app "measLookupAdd" [.var "w", .var "W"])

abbrev laBindsN (ctrlN : String) (dim w W bits g L ab anc pl ph rb ctrl tv cb : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("w", w), ("W", W), ("bits", bits), ("gSep", g), ("pieceLen", L),
    ("addrBase", ab), ("ancBase", anc), ("ppLow", pl), ("ppHigh", ph), ("runBase", rb),
    (ctrlN, ctrl), ("tOff", tv), ("cb", cb)]

end GEFullStatePilot
