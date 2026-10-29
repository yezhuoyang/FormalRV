import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareModExpError
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareArithmeticRequires
import FormalRV.Audit.GidneyEkera2021.Semantic.Contracts.HoareFinalCleanupRequires
import FormalRV.QParamSpec.Basis.Readout.ExpMeasureReadout
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.Readout
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareReadoutEvent
import FormalRV.QParamSpec.Basis.Readout.ReadoutEventFrame
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.ReadoutOutcomes
import FormalRV.QParamSpec.Hoare.Measure.MeasuredUncompute
import FormalRV.QParamSpec.Triple.SpecTripleSeqBasisWriter
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareSuccessRequires
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareLoadedPreparation
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareArithmeticReference
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTIsometry
import FormalRV.QParamSpec.Basis.Probability.MixedEventDistance
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareIdealOutcome
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Basis.Readout.ReadoutRecordFrame
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareInitialState
import FormalRV.QParamSpec.Basis.RecordStateValidity
import FormalRV.QParamSpec.Basis.Probability.PureEventDistance
import FormalRV.QParamSpec.Hoare.Physical
import FormalRV.QParamSpec.Hoare.Readout.ReadoutContract
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings
import FormalRV.QParamSpec.OutcomesBornBound
import FormalRV.QParamSpec.Hoare.PreparedComposition
import FormalRV.QParamSpec.Basis.AncillaFreshness
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedComposition
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedPass

/-!
# The declared quantum width of the parsed GE2021 top contract

This module proves `declared_quantum_width`: the parsed top block's declared quantum width is
`ctrl + 1`, which supplies the physical record origin through `ctxOf`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareSourceSemantic

open scoped Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (geDefs geTopReq geGadgets geProgC)

/-- The declared quantum width supplies the physical record origin through `ctxOf`. -/
theorem declared_quantum_width :
    geTopReq.qWidth = some ((SExpr.var "ctrl").add (.lit 1)) := rfl

#verify_clean declared_quantum_width

end FormalRV.Audit.GidneyEkera2021.HoareSourceSemantic
