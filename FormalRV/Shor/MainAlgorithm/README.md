# Order finding: the mathematical assembly

This layer connects phase estimation, an assumed modular-multiplier oracle and classical postprocessing to a success-probability theorem.

## A small example

For order r=4, ideal phase outcomes correspond to k/4. Recovering r from a reduced fraction depends on gcd(k,r)=1; k=2 reduces to 1/2 and does not directly reveal denominator 4.

The modular-oracle hypothesis must be supplied by the implementation. A conditional algorithm theorem is not a resource admission result.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [SuccessProbability/SpecializedShorVersion.lean](SuccessProbability/SpecializedShorVersion.lean)
- [QuantumAndContinuedFractions/ShorStatesAndHeadlineStatements.lean](QuantumAndContinuedFractions/ShorStatesAndHeadlineStatements.lean)
- [ContinuedFractionBridge.lean](ContinuedFractionBridge.lean)
- [PostProcessingAndMeasurement.lean](PostProcessingAndMeasurement.lean)
- [QuantumAndContinuedFractions.lean](QuantumAndContinuedFractions.lean)
- [SuccessProbability.lean](SuccessProbability.lean)
