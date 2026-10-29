import FormalRV.Arithmetic.Corpus.CorpusArithCuccaroRail
import FormalRV.Examples.Grover.Readout
import FormalRV.QParamSpec.Basis.Arithmetic.RunwayAddBasis
import FormalRV.QParamSpec.Basis.Phase.PhaseBandBasis
import FormalRV.QParamSpec.Basis.Readout.IQFTLadder
import FormalRV.QParamSpec.Cost.CostEnvCongr
import FormalRV.Shor.ProgramAdapters.Equiv

/-!
# The table clause of the parsed top-level requirement

This module states the table clause of the parsed top-level `requires` of GE2021: the table arguments
and entry expression (`tableArgs`, `entryExpr`), the clause `modularTableClause`, and its forms at the
named widths `gS` and `LS` (`modularTableClauseAt`, `modularTableClauseNE`, `modularTableClauseNE_eq`).
The only table supplied to the arithmetic interface is the program's pinned array; the four source
quantifiers determine its block and entry indices.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace FormalRV.Audit.GidneyEkera2021.HoareTableRequires

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail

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

/-- GE2021's table arguments, the piece separation and the piece length named `gS` and `LS`
(GE2021 and Zhou2025: `gSep` and `pieceLen`; Jacinto2026, at one piece: `bits` and `jL`). -/
def tableArgsAt (gS LS : String) : List SExpr :=
  [.var "bits", .var "N", .var "g", .var "gInv", .var "wExp", .var "wMul", .var gS, .var LS,
    .var "nA", .add (.var "nA") (.var "ehL"), .var "m", .var "pass", .var "k", .var "a"]

/-- GE2021's table clause at the named widths. -/
def modularTableClauseAt (gS LS : String) : SProp' :=
  .allLt "m" (.var "numMults") (.allLt "pass" (.lit 2)
    (.allLt "k" (.var "numWinMul") (.allLt "a" (.var "tSize")
      (.cmp .eq (.idx "T" entryExpr) (.app "geTableValue" (tableArgsAt gS LS))))))

theorem modularTableClauseNE_eq :
    modularTableClauseNE = modularTableClauseAt "gSep" "pieceLen" := rfl

end FormalRV.Audit.GidneyEkera2021.HoareTableRequires
