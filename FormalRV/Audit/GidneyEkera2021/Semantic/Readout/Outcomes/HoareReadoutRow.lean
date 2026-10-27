import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareReadoutDischarge
import FormalRV.QParamSpec.Hoare.Basis.BasisOutcome

/-!
# GE2021 readout row on a coherent caller

This module is the place for consuming the actual readout row on a coherent caller with fresh physical
records, using the parsed row's classical postcondition and validity rather than the readout
implementation's channel formula. It opens `HoareReadoutDischarge` and `ResourceProof.geDefs` and declares
no theorem of its own.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.GidneyEkera2021.HoareReadoutRow

open scoped Classical ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open Matrix
open HoareReadoutDischarge

open ResourceProof (geDefs)

end FormalRV.Audit.GidneyEkera2021.HoareReadoutRow
