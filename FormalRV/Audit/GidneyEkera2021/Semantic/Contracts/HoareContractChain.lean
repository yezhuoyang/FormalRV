import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareModExpPreparationHandoff
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedModExpWriters
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTFamily
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.ChainIdealIQFT
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareArithmeticRequires
import FormalRV.Audit.GidneyEkera2021.Semantic.Contracts.HoareFinalCleanupRequires
import FormalRV.QParamSpec.Basis.Readout.ExpMeasureReadout
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.Readout
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareReadoutEvent
import FormalRV.QParamSpec.Basis.Readout.ReadoutEventFrame
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.ReadoutOutcomes
import FormalRV.QParamSpec.Hoare.Measure.MeasuredUncompute
import FormalRV.QParamSpec.Triple.SpecTripleSeqBasisWriter
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTPureBound
import FormalRV.QParamSpec.Basis.Probability.PureEventDistance
import FormalRV.QParamSpec.Hoare.Physical
import FormalRV.QParamSpec.Hoare.Readout.ReadoutContract
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareModExpError
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareSuccessRequires
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareLoadedPreparation
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareArithmeticReference
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTIsometry
import FormalRV.QParamSpec.Basis.Probability.MixedEventDistance
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareIdealOutcome
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Basis.Readout.ReadoutRecordFrame
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareInitialState
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareSourceSemantic
import FormalRV.QParamSpec.Hoare.Frame.ResetFrameCells
import FormalRV.QParamSpec.Basis.RecordStateValidity

/-!
# GE2021 contract-chain handoffs and final-row interpretation

This module owns the conversion from the parsed modexp output to the arithmetic
reference state, the coherent IQFT consumer, record-frame facts, and the final
lifting into the canonical source semantic row.

The sole maintained conditional program endpoint is in HoareContractChainMeasured.
The older endpoint that discharged preparation internally and bypassed the exponent
measurement row was removed. Keeping its duplicate 280-line whole-program proof
made it easy to select a weaker contract dependency path by accident.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.GidneyEkera2021.HoareContractChain

open scoped BigOperators Classical ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisTransport
open FormalRV.QParam.Ex1 (zeroKet)
open Matrix
open FormalRV.QParamSpec.BasisMeasBasis (emCellCom)
open FormalRV.QParamSpec.BasisReadout (roChain)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open HoareLoadedModExpWriters HoareLoadedModExpContractUse HoareModExpPreparationHandoff
open HoareLoadedNormalization
open HoareIQFTFamily
open HoareFinalCleanupRequires (exponentLength measurementBase residueRecordBase)

open ResourceProof (geDefs geTopReq geModExpReq)

/-! ## §1 The modexp output family is the arithmetic reference vector -/

/-! ## §2 The IQFT contract on the modexp output -/

end FormalRV.Audit.GidneyEkera2021.HoareContractChain
