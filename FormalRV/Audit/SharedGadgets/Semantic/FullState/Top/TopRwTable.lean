import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwTable

/-!
# The source table define `geTableValue`, evaluated: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwTable` that read no program:
`tableBodyS`. Beverland2022 use them. `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwTable` keeps
the rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

/-! ## The source table define, evaluated

`geTableValue` keeps its earlier text; only `geSourceWindow` now weighs a window's bits by
`vwWeight`, the virtual word's weights. The factor defines are unchanged, read through the
agreement of the two tables on them. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.HoareStraddledExponent (factorSN factorS_lt
  factorS_value StraddleDefs)

/-! ### `geTableValue` -/

def factorArgsS (swap : Bool) : List SExpr :=
  [.var "N", .var (if swap then "gInv" else "g"), .var (if swap then "g" else "gInv"),
    .var "wExp", .var "nA", .var "nE", .var "m",
    .mod (.var "a") (.pow (.lit 2) (.var "wExp"))]
def sourceArgsS : List SExpr :=
  [.var "bits", .var "gSep", .var "pieceLen", .var "wMul", .var "k",
    .fdiv (.var "a") (.pow (.lit 2) (.var "wExp"))]
def tableBodyS : SExpr :=
  .mod (.mul (.iteCmp .eq (.var "pass") (.lit 0) (.app "geFactor" (factorArgsS false))
      (.sub (.var "N") (.app "geFactor" (factorArgsS true))))
    (.app "geSourceWindow" sourceArgsS)) (.var "N")

end GERunway
