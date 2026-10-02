import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareModularTableValue
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings

/-!
Extract the table obligations from the actual parsed top-level requirement.
The only table supplied to the arithmetic interface is the program's pinned array;
the four source quantifiers determine its block and entry indices.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace FormalRV.Audit.GidneyEkera2021.HoareTableRequires

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geTopReq geDefs)
open FormalRV.Audit.GidneyEkera2021.HoareModularTableValue

def tableArgs : List SExpr :=
  [.var "bits", .var "N", .var "g", .var "gInv", .var "wExp", .var "wMul", .var "gSep",
    .var "pieceLen", .var "nA", .var "numMults", .var "m", .var "pass", .var "k", .var "a"]
def entryExpr : SExpr :=
  .add (.mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "pass"))
    (.var "numWinMul")) (.var "k")) (.var "tSize")) (.var "a")

def modularTableClause : SProp' :=
  .allLt "m" (.var "numMults") (.allLt "pass" (.lit 2)
    (.allLt "k" (.var "numWinMul") (.allLt "a" (.var "tSize")
      (.cmp .eq (.idx "T" entryExpr) (.app "geTableValue" tableArgs)))))

/-- GE2021's table arguments: the second register ends at `nA + ehL` -/
def tableArgsNE : List SExpr :=
  [.var "bits", .var "N", .var "g", .var "gInv", .var "wExp", .var "wMul", .var "gSep",
    .var "pieceLen", .var "nA", .add (.var "nA") (.var "ehL"), .var "m", .var "pass", .var "k",
    .var "a"]

/-- GE2021's table clause -/
def modularTableClauseNE : SProp' :=
  .allLt "m" (.var "numMults") (.allLt "pass" (.lit 2)
    (.allLt "k" (.var "numWinMul") (.allLt "a" (.var "tSize")
      (.cmp .eq (.idx "T" entryExpr) (.app "geTableValue" tableArgsNE)))))

end FormalRV.Audit.GidneyEkera2021.HoareTableRequires
