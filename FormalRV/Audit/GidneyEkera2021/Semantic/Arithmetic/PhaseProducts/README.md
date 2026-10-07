# GidneyEkera2021: Arithmetic/PhaseProducts

[Back to semantic index](../../README.md)

Phase products supply the corrections required after measurement-based uncomputation. Their proofs track both the measured bits and the phase left on the unmeasured address register.

**Example:** a measured bit `m` and a Boolean table entry `f(x)` contribute the phase `(-1)^(m*f(x))`; a matching correction cancels it.

- [HoareMaskedPhaseConsume](HoareMaskedPhaseConsume.lean)
- [HoareMaskedPhaseFamily](HoareMaskedPhaseFamily.lean)
- [HoareMaskedPhaseFlips](HoareMaskedPhaseFlips.lean)
- [HoarePowerProductCoh](HoarePowerProductCoh.lean)
- [HoarePowerProductSupport](HoarePowerProductSupport.lean)
- [HoarePPReleaseCoh](HoarePPReleaseCoh.lean)
- [MaskedPhaseFlips](MaskedPhaseFlips.lean)
- [PowerProduct](PowerProduct.lean)
- [PowerProductRelease](PowerProductRelease.lean)
