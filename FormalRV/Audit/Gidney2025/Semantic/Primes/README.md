# Gidney2025 · Residue-prime arithmetic

[Paper audit](../../README.md) · [semantic guide](../README.md)

Relate each prime’s discrete-log computation and residue contribution to the accumulated approximate modular exponentiation. Tables and number-theoretic laws remain explicit inputs.

**Example.** The i-th iteration uses the i-th prime and its tables. Repeating one fixed prime’s contribution would not establish the prime-indexed invariant.

**Window residues (S2 stage 6, T1).** [HoareResidueWindowWord](HoareResidueWindowWord.lean): the residue of prime i is X(y) mod pAt(i), where X(y) is the product of the W1 window products (each below modN), so X(y) < modN^W1 ≤ resProd(P); modulo modN it is baseG^x · baseH^y'.

**Reconstruction law (S2 stage 6, T2 at the tables; open finding).** [HoareResidueReconstruction](HoareResidueReconstruction.lean): `CrtUnits`, every coefficient contribOf(resProd(P), pAt(i)) is 1 modulo pAt(i), rebuilds a number below resProd(P) from its residues and holds for distinct primes. The parsed `requires` does not state it: a table that lists one prime twice satisfies every clause and fails the law.

## Continue

- [Coherent](Coherent/README.md)

<details>
<summary>Proof modules (22)</summary>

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
- [HoareResidueReconstruction](HoareResidueReconstruction.lean)
- [HoareResidueWindowWord](HoareResidueWindowWord.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
