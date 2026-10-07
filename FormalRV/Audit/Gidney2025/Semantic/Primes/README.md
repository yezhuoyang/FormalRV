# Gidney2025 · Residue-prime arithmetic

[Paper audit](../../README.md) · [semantic guide](../README.md)

Relate each prime’s discrete-log computation and residue contribution to the accumulated approximate modular exponentiation. Tables and number-theoretic laws remain explicit inputs.

**Example.** The i-th iteration uses the i-th prime and its tables. Repeating one fixed prime’s contribution would not establish the prime-indexed invariant.

## Continue

- [Coherent](Coherent/README.md)

<details>
<summary>Proof modules (20)</summary>

- [HoareContributionBounds](HoareContributionBounds.lean)
- [HoareContributionValues](HoareContributionValues.lean)
- [HoareDlogAdmission](HoareDlogAdmission.lean)
- [HoareDlogAfter](HoareDlogAfter.lean)
- [HoareDlogBounds](HoareDlogBounds.lean)
- [HoareDlogTables](HoareDlogTables.lean)
- [HoareDlogTelescoping](HoareDlogTelescoping.lean)
- [HoareDlogValues](HoareDlogValues.lean)
- [HoarePrimeAccumulatorBounds](HoarePrimeAccumulatorBounds.lean)
- [HoarePrimeAdmission](HoarePrimeAdmission.lean)
- [HoarePrimeArithmetic](HoarePrimeArithmetic.lean)
- [HoarePrimeCoherentInput](HoarePrimeCoherentInput.lean)
- [HoarePrimeLoopCompatibility](HoarePrimeLoopCompatibility.lean)
- [HoarePrimeLoopLowering](HoarePrimeLoopLowering.lean)
- [HoarePrimePrefixHandoff](HoarePrimePrefixHandoff.lean)
- [HoarePrimeRecordPrefix](HoarePrimeRecordPrefix.lean)
- [HoarePrimeRecordWidth](HoarePrimeRecordWidth.lean)
- [HoarePrimeReduction](HoarePrimeReduction.lean)
- [HoarePrimeResidueValue](HoarePrimeResidueValue.lean)
- [HoarePrimeStepAdmission](HoarePrimeStepAdmission.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
