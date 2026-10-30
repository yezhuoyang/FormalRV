import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.TopRwReq
import FormalRV.QParamSpec.CallFrameTwoWindow
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# The runway top program, its `ensures` and its outcome event: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwProg` that read no program:
`topA0R`, `topA1R`. GidneyEkera2021 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwProg` keeps the rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The top program, its `ensures` and its outcome event

The parsed program is the two runway preparations followed by the unchanged statements 2-7,
text for text. The `ensures` clears the exponent band, the address zones and the lookup-output
area. The outcome reads only unchanged defines. -/

namespace GERunway

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

def topA0R : List GExpr := [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1, .var "gSep",
  .var "pBase", .var "outBase", .var "addBase"]
def topA1R : List GExpr := [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0, .var "gSep",
  .var "wBase", .var "outBase", .var "addBase"]

end GERunway
