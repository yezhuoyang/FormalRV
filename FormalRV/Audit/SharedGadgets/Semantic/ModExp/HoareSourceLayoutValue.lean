import FormalRV.Audit.SharedGadgets.Resource.Logical.Gadgets.Chain
import FormalRV.QParamSpec.Basis.Rail

/-!
# Source workspace expressions and their values: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareSourceLayoutValue` that read no
program: `registerWidth`. `FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareSourceLayoutValue` keeps the
rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.GidneyEkera2021.HoareSourceLayoutValue

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail

def registerWidth : SExpr :=
  .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]

end FormalRV.Audit.GidneyEkera2021.HoareSourceLayoutValue
