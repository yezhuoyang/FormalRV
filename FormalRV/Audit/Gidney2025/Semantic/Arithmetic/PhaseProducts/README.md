# Gidney2025: Arithmetic/PhaseProducts

The source release row now also admits an earlier discarded interval through
its bounded `keep` parameter. `release_on_marginal` in the existing family,
source, and action adapters consumes it without caller-side body locality.
The full-spectator instance and its existing callers are retained. The reverse
two-release sequence uses this shared path; its complete input admission is pending.

The release row now has full spectator scope outside its private records.
`HoareProductReleaseFamily` proves its writer interpretation using the existing
product and spectator algebra; `HoarePowerProductRelease` binds it to the authored
specification. `HoareProductFamilyConsume`, `HoareProductSourceConsume` and
`HoareProductActionConsume` form the shared assertion-only consumption path.
`HoareProductSpectatorAction` delegates to that path; its old release framing
proofs are removed. Focused checks pass; fresh aggregate validation is pending.

[Back to semantic index](../../README.md)

File placement identifies the subject; it does not assert that every obligation is closed.

- [AnfFoldValue](AnfFoldValue.lean)
- [HoareAnfAddBackConsume](HoareAnfAddBackConsume.lean)
- [HoareAnfArithmeticConsume](HoareAnfArithmeticConsume.lean)
- [HoareAnfCleanupConsume](HoareAnfCleanupConsume.lean)
- [HoareAnfLoadedCore](HoareAnfLoadedCore.lean)
- [HoareAnfMiddleConsume](HoareAnfMiddleConsume.lean)
- [HoareAnfPhysical](HoareAnfPhysical.lean)
- [HoareAnfSubCleanup](HoareAnfSubCleanup.lean)
- [HoareMaskedPhaseConsume](HoareMaskedPhaseConsume.lean)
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
