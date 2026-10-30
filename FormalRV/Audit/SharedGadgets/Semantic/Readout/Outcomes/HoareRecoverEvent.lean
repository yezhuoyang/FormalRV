import FormalRV.Audit.SharedGadgets.Semantic.Readout.Outcomes.HoareReadoutEvent
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.Shor.EkeraHastad.RecoverEvent

/-!
# GE2021's recoverable readout event: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareRecoverEvent` that read no
program: `eventRec`, `recBound`. Audit, CainXu2026, GidneyEkera2021, GidneyEkera2021Fixed, Jacinto2026 and
Zhou2025 use them. `FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareRecoverEvent` keeps the rows
that read `GE2021.prog`.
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
open FormalRV.Shor.EkeraHastad.RecoverEvent (recoverableTest Scope holds_recoverableTest_iff
  ehTailBody evalF_ehTail)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (measLaChainN)

/-- the recoverable event of Ekerå's lattice step on the two exponent words -/
def eventRec : SProp' :=
  recoverableTest (.var "ehM") (.var "ehL") (.var "ehD") (.var "ehA") (.var "ehR0")
    firstWord secondWordNE

/-- the outcome's bound, `1 - ehTail(ehM, ehL, ehA, ehR0) - 1/2^ehB`, as the reader parses it -/
def recBound : SExpr :=
  .sub (.sub (.lit 1) (.app "ehTail" [.var "ehM", .var "ehL", .var "ehA", .var "ehR0"]))
    (.div (.lit 1) (.pow (.lit 2) (.var "ehB")))

end FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent
