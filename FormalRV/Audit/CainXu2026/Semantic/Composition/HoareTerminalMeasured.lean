import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareFourierReference
import FormalRV.Audit.CainXu2026.Semantic.Contracts.HoareTerminalAdmission
import FormalRV.Audit.GidneyEkera2021.Semantic.Contracts.HoareContractChain
import FormalRV.QParamSpec.Hoare.Measure.MeasuringRow
import FormalRV.QParamSpec.Basis.Readout.ReadoutEventFrame
import FormalRV.QParamSpec.ExprLemmas
import FormalRV.QParamSpec.Hoare.Semantic
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasureContract
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedModExpDischarge
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareReadoutRow

/-! Consume the parsed exponent-measurement row on the actual prefix output.
Fresh cells and caller guards are derived from the top row and its retained-state handoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareTerminalMeasured
open scoped ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame (satCells)
open HoareFourierReference HoareTerminalAdmission
open FormalRV.Audit.GidneyEkera2021.HoareFinalCleanupRequires (measurementBase)
open ProgramProof (cxDefs cxTopReq cxExpMeasureReq)

end FormalRV.Audit.CainXu2026.HoareTerminalMeasured
