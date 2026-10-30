import FormalRV.Audit.SharedGadgets.Resource.Logical.Gadgets.Chain
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Basis.Readout.ReadoutRecordFrame
import FormalRV.Shor.EkeraHastad.SourceEvent

/-!
# GE2021 top readout event: the parsed good-pair outcome and its probability: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareReadoutEvent` that read no
program: `readStart`, `firstWord`, `secondWordNE`, `firstWord_shape`, `readStart_shape`. GidneyEkera2021 use
them. `FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareReadoutEvent` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent

open scoped BigOperators Classical
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisReadoutEvent
open FormalRV.QParamSpec.BasisRail (bitWord)
open FormalRV.Shor.EkeraHastad.SourceEvent
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (measLaChainN)

/-- the record band start: the lookup-release records come first -/
def readStart : SExpr :=
  .app "measLaChain" [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"]

/-- the first exponent register's records -/
def firstWord : SExpr := .bandRead .c readStart (.add readStart (.var "nA")) (.lit 1)

/-- the second register's records, read up to `numMults·wExp` (every exponent wire a record) -/
def secondWord : SExpr :=
  .bandRead .c (.add readStart (.var "nA")) (.add readStart (.mul (.var "numMults") (.var "wExp")))
    (.lit 1)

/-- the good-pair event on those two words: CainXu2026's top `outcomes` -/
def event : SProp' :=
  nonzeroGoodPairTest (.var "ehM") (.var "ehL") (.var "ehD") firstWord secondWord

/-- the second register's records, read up to `nA + ehL`: the last window may be partial -/
def secondWordNE : SExpr :=
  .bandRead .c (.add readStart (.var "nA")) (.add (.add readStart (.var "nA")) (.var "ehL"))
    (.lit 1)

theorem firstWord_shape :
    firstWord = .bandRead .c readStart (.add readStart (.var "nA")) (.lit 1) := rfl

theorem readStart_shape :
    readStart = .app "measLaChain"
      [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"] := rfl

end FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent
