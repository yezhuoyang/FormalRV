# Shor: connect arithmetic to an outcome guarantee

The algorithm layer combines modular arithmetic, phase estimation, inverse QFT and classical postprocessing. Its reusable theorems carry explicit oracle and number-theoretic hypotheses.

## A small example

For $`a=7,N=15`$, the orbit is $`1,7,4,13,1`$, so the order is 4. Phase estimation resolves the phases $`k/4`$; postprocessing must still recover a useful order from the measured result.

A theorem for a supplied modular-multiplier oracle is distinct from a proof about a parsed paper program. Follow the [paper audits](../Audit/README.md) for that connection and its remaining gaps.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [OrderFinding/Eigenstate.lean](OrderFinding/Eigenstate.lean)
- [OrderFinding/TotientLowerBound.lean](OrderFinding/TotientLowerBound.lean)
- [MainAlgorithm/QuantumAndContinuedFractions/ShorStatesAndHeadlineStatements.lean](MainAlgorithm/QuantumAndContinuedFractions/ShorStatesAndHeadlineStatements.lean)
- [PostQFT/PostQFTCompletion.lean](PostQFT/PostQFTCompletion.lean)
- [MainAlgorithm/PostProcessingAndMeasurement/RFoundGenericAndAssembly.lean](MainAlgorithm/PostProcessingAndMeasurement/RFoundGenericAndAssembly.lean)
- [VerifiedShor/ModExpWelded.lean](VerifiedShor/ModExpWelded.lean)
- [CEvalSupportLift.lean](CEvalSupportLift.lean)
- [EGatePPMLowering.lean](EGatePPMLowering.lean)
- [EGateShift.lean](EGateShift.lean)
- [EGateToUnitaryBridge.lean](EGateToUnitaryBridge.lean)

<details>
<summary>Additional modules in this directory</summary>

[MainAlgorithm](MainAlgorithm.lean), [MeasUncompute](MeasUncompute.lean), [MeasUncomputeAt](MeasUncomputeAt.lean), [MeasUncomputeValue](MeasUncomputeValue.lean), [MeasuredANDUncompute](MeasuredANDUncompute.lean), [MeasuredLookupUncompute](MeasuredLookupUncompute.lean), [MeasuredStageCoherence](MeasuredStageCoherence.lean), [PostQFT](PostQFT.lean), [VerifiedShor](VerifiedShor.lean), [WindowedComposed](WindowedComposed.lean), [WindowedComposedAt](WindowedComposedAt.lean), [WindowedComposedCost](WindowedComposedCost.lean), [WindowedEndToEnd](WindowedEndToEnd.lean), [WindowedShorConnection](WindowedShorConnection.lean).

</details>

Related guides: [CFS](CFS/README.md), [DiscreteLog](DiscreteLog/README.md), [EkeraHastad](EkeraHastad/README.md), [GidneyInPlace](GidneyInPlace/README.md), [MainAlgorithm](MainAlgorithm/README.md), [Resource](Resource/README.md), [StandardShor](StandardShor/README.md), [VerifiedShor](VerifiedShor/README.md), [Witness](Witness/README.md).
