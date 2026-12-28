import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoareModExpPreparationHandoff
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedModExpWriters
import FormalRV.Audit.Semantic.Shared.Readout.Fourier.HoareIQFTFamily
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.ChainIdealIQFT
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareArithmeticRequires
import FormalRV.Audit.SharedGadgets.Semantic.Contracts.HoareFinalCleanupRequires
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
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareModExpError
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareSuccessRequires
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoareLoadedPreparation
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.Contracts.HoareArithmeticReference
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.HoareIQFTIsometry
import FormalRV.QParamSpec.Basis.Probability.MixedEventDistance
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Outcomes.HoareIdealOutcome
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Basis.Readout.ReadoutRecordFrame
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareInitialState
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareSourceSemantic
import FormalRV.QParamSpec.Hoare.Frame.ResetFrameCells
import FormalRV.QParamSpec.Basis.RecordStateValidity
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedComposition
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedPass

/-!
# GE2021 contract-chain handoffs and final-row interpretation

This module owns the conversion from the parsed modexp output to the arithmetic
reference state, the coherent IQFT consumer, record-frame facts, and the final
lifting into the canonical source semantic row.

The only conditional program endpoint is in HoareContractChainMeasured; it goes
through the exponent measurement row rather than discharging preparation internally.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareContractChain

open scoped BigOperators Classical ComplexOrder
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParam FormalRV.QParam.GateLang
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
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
open FormalRV.Audit.SharedGadgets.HoareLoadedModExpWriters
  FormalRV.Audit.SharedGadgets.HoareLoadedModExpContractUse
  FormalRV.Audit.SharedGadgets.HoareModExpPreparationHandoff
open FormalRV.Audit.SharedGadgets.HoareLoadedNormalization
open HoareIQFTFamily
open FormalRV.Audit.SharedGadgets.HoareFinalCleanupRequires (exponentLength measurementBase
  residueRecordBase)

open ResourceProof (geDefs geTopReq geModExpReq)

end FormalRV.Audit.GidneyEkera2021.HoareContractChain
