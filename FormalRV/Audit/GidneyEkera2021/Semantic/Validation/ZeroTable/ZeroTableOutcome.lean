import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.HoareBindings
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.ReadoutOutcomes
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasureSupport
import FormalRV.QParamSpec.Hoare.Readout.Readout
import FormalRV.Audit.GidneyEkera2021.Semantic.Validation.ZeroTable.ZeroTableWitness
import FormalRV.Shor.EkeraHastad.SourceEvent
import FormalRV.QParamSpec.Basis.BandProjBasis

/-!
# Zero-table regression: the measurement suffix and the success event

This module defines `event`, the success predicate of the parsed top `outcomes`
(`readoutTopRow.outcomes`), for the zero-table regression at the `ZeroTableWitness` point. The claim
it is set up for is that the actual GE2021 measurement suffix excludes this event when the exponent
and its fresh measurement records are zero, with work data, copy targets, readout slots and older
records holding arbitrary supported matrices; the earlier program must still establish this suffix
input condition. This module states only the event.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ZeroTableOutcome

open FormalRV.Core
open FormalRV.Core.BaseCom
open FormalRV.QParamSpec
open FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Binding
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.BasisMeasBasis
open FormalRV.QParamSpec.BasisReadout
open FormalRV.QParamSpec.BasisBandProj
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Shor.EkeraHastad.SourceEvent
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs geTopReq)
open FormalRV.Audit.GidneyEkera2021.HoareGeometry (readoutTopRow)
open FormalRV.Audit.GidneyEkera2021.HoareIQFTRead (readoutGadgets)
open FormalRV.Audit.GidneyEkera2021.HoareProgram
open FormalRV.Audit.GidneyEkera2021.ZeroTableWitness
open Matrix

def event : SProp' :=
  match readoutTopRow.outcomes with | .prPred pr _ _ => pr | _ => .ff

end FormalRV.Audit.GidneyEkera2021.ZeroTableOutcome
