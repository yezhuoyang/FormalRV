# Verified textbook Shor assembly

This subsystem supplies a concrete modular-multiplier family to the reusable order-finding theorem.

## A small example

The oracle obligation is $`|x\rangle\mapsto|a^{2^i}x\bmod N\rangle`$ for controlled iteration i, under the specified encoding and valid-input conditions. Satisfying it connects arithmetic to phase estimation.

Read the capstone hypotheses and transitive axiom gate. This textbook assembly does not automatically certify a differently optimized paper source or its physical schedule.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [ModExpWelded.lean](ModExpWelded.lean)
- [VerifiedShorTheorem.lean](VerifiedShorTheorem.lean)
- [ShorFromVerifiedModMulFamily.lean](ShorFromVerifiedModMulFamily.lean)
- [VerifiedModMulFamilyCorrectness.lean](VerifiedModMulFamilyCorrectness.lean)
- [SqirModMulFamilyInstance.lean](SqirModMulFamilyInstance.lean)
- [RelaxedSetting.lean](RelaxedSetting.lean)
- [RelaxedBasicSetting.lean](RelaxedBasicSetting.lean)
- [ShorSettingLemmas.lean](ShorSettingLemmas.lean)
- [ShorSettingCircuitSizing.lean](ShorSettingCircuitSizing.lean)
- [CanonicalBitWidth.lean](CanonicalBitWidth.lean)

<details>
<summary>Additional modules in this directory</summary>

[ControlledModAddLayer](ControlledModAddLayer.lean), [McpAdapterLayerIntro](McpAdapterLayerIntro.lean), [ModularMultiplicationGates](ModularMultiplicationGates.lean), [MultiplierStepLayerIntro](MultiplierStepLayerIntro.lean), [RelaxedQPE_MMI](RelaxedQPE_MMI.lean), [ReservedExtensionSlot](ReservedExtensionSlot.lean), [ShorAPIDeprecationCompat](ShorAPIDeprecationCompat.lean), [ShorSuccessProbabilityTheorems](ShorSuccessProbabilityTheorems.lean), [ToyWindow2Case3StateEquality](ToyWindow2Case3StateEquality.lean), [ToyWindow2CaseNoOpHelper](ToyWindow2CaseNoOpHelper.lean), [WindowedCaseUnifiedStateEq](WindowedCaseUnifiedStateEq.lean), [WindowedLoaderBitExtraction](WindowedLoaderBitExtraction.lean), [WindowedMultiplyAddSpecification](WindowedMultiplyAddSpecification.lean), [WindowedSwapLoaderWithDataClear](WindowedSwapLoaderWithDataClear.lean).

</details>
