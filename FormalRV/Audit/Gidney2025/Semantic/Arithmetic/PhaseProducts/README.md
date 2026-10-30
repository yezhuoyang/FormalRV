# Gidney2025 · Power products and their release

[Paper audit](../../../README.md) · [semantic guide](../../README.md)

Build the address products used by lookup and release their workspace through measurement and correction. Caller proofs consume the parsed release assertion, including its spectator scope.

**Example.** Measuring a product bit in X can attach a sign to the retained address. The release correction must cancel that sign before the workspace can be forgotten.

The parts of `PPReleaseCell` and `PPReleaseLowering` that read no program (the release command `ppReleaseCom`, its
cells and the measured-ledger loop rules) are in
[SharedGadgets/Semantic/Arithmetic/PhaseProducts](../../../../SharedGadgets/Semantic/Arithmetic/PhaseProducts/README.md).

<details>
<summary>Proof modules (26)</summary>

- [AnfFoldValue](AnfFoldValue.lean)
- [HoareAnfAddBackConsume](HoareAnfAddBackConsume.lean)
- [HoareAnfCleanupConsume](HoareAnfCleanupConsume.lean)
- [HoareAnfLoadedCore](HoareAnfLoadedCore.lean)
- [HoareAnfMiddleConsume](HoareAnfMiddleConsume.lean)
- [HoareAnfPhysical](HoareAnfPhysical.lean)
- [HoareAnfSubCleanup](HoareAnfSubCleanup.lean)
- [HoarePowerProductRelease](HoarePowerProductRelease.lean)
- [HoarePowerProductReleaseSupport](HoarePowerProductReleaseSupport.lean)
- [HoareProductActionConsume](HoareProductActionConsume.lean)
- [HoareProductFamily](HoareProductFamily.lean)
- [HoareProductFamilyChannels](HoareProductFamilyChannels.lean)
- [HoareProductFamilyConsume](HoareProductFamilyConsume.lean)
- [HoareProductFamilyFootprint](HoareProductFamilyFootprint.lean)
- [HoareProductFamilyRows](HoareProductFamilyRows.lean)
- [HoareProductReleaseConsume](HoareProductReleaseConsume.lean)
- [HoareProductReleaseFamily](HoareProductReleaseFamily.lean)
- [HoareProductSourceConsume](HoareProductSourceConsume.lean)
- [HoareProductSpectatorAction](HoareProductSpectatorAction.lean)
- [HoareProductSpectatorConsume](HoareProductSpectatorConsume.lean)
- [HoareProductSuperpositionConsume](HoareProductSuperpositionConsume.lean)
- [PPReleaseCell](PPReleaseCell.lean)
- [PPReleaseLowering](PPReleaseLowering.lean)
- [SubmaskIsPowerProduct](SubmaskIsPowerProduct.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
