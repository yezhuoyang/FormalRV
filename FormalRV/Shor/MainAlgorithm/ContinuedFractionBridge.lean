import FormalRV.Shor.MainAlgorithm.ContinuedFractionBridge.ConvergentBoundsAndOrder
import FormalRV.Shor.MainAlgorithm.ContinuedFractionBridge.MathlibOFPostStep
import FormalRV.Shor.MainAlgorithm.ContinuedFractionBridge.OFPostStepValues
import FormalRV.Shor.MainAlgorithm.ContinuedFractionBridge.MathlibDenominators
import FormalRV.Shor.MainAlgorithm.ContinuedFractionBridge.CFAuxDepthMatching
import FormalRV.Shor.MainAlgorithm.ContinuedFractionBridge.EuclideanTerminationEquivalence
import FormalRV.Shor.MainAlgorithm.ContinuedFractionBridge.CFAuxStreamMatchingStrong
import FormalRV.Shor.MainAlgorithm.ContinuedFractionBridge.ConvergentRecurrence

/-! # FormalRV.Shor.MainAlgorithm.ContinuedFractionBridge

    Split into functional sub-files (namespace `FormalRV.SQIRPort`); this umbrella re-exports them.
    ConvergentBoundsAndOrder -> MathlibOFPostStepAndDenominators -> CFAuxMathlibMatching ->
    ConvergentRecurrence
-/
