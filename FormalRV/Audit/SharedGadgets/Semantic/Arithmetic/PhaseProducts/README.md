# Shared gadgets: Arithmetic/PhaseProducts

[Back to the shared gadgets' semantic index](../../README.md)

The power-product tree of a lookup's address and its masked phase corrections, without a parse:
`PowerProduct` holds the model of `ppSpec`, the classical act of `powerProduct` and its commands;
`HoarePowerProductCoh` the coherent action of the compute command `command` and its footprint;
`PowerProductRelease` the power-product word and the writers of the release row; `MaskedPhaseFlips` the
lowering of the masked `CZ` grid. GidneyEkera2021's `Arithmetic/PhaseProducts` binds them to the parsed
gadgets of `GE2021.prog`; Gidney2025 and CainXu2026 use the commands for their own `powerProduct` calls.

- [HoarePowerProductCoh](HoarePowerProductCoh.lean)
- [MaskedPhaseFlips](MaskedPhaseFlips.lean)
- [PowerProduct](PowerProduct.lean)
- [PowerProductRelease](PowerProductRelease.lean)
