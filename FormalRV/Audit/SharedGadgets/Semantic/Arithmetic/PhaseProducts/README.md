# Shared gadgets: Arithmetic/PhaseProducts

[Back to the shared gadgets' semantic index](../../README.md)

The power-product tree of a lookup's address and its masked phase corrections, without a parse:
`PowerProduct` holds the model of `ppSpec`, the classical act of `powerProduct` and its commands;
`HoarePowerProductCoh` the coherent action of the compute command `command` and its footprint;
`PowerProductRelease` the power-product word, the writers of the release row and the release's clearing of
every product wire (`relAct_clears_pp_at_every_k`); `MaskedPhaseFlips` the lowering of the masked `CZ` grid.
The release command `ppReleaseCom` and its cells are in `PPReleaseCell` (with the measured-ledger loop rules
`wsum`, `Frames_actFold`) and `PPReleaseLowering` (`lamCZ`); `HoarePPReleaseCoh` proves its coherent action on
pairs and amplitude families (`release_pair`, `release_superposition`) and `HoarePowerProductSupport` its
footprint (`release_avoids`). GidneyEkera2021's `Arithmetic/PhaseProducts` binds them to the parsed gadgets of
`GE2021.prog` and Gidney2025's `Arithmetic/PhaseProducts` to `Gidney2025.prog`; CainXu2026 and Pinnacle use the
commands for their own calls. The declarations keep their namespaces (`FormalRV.Audit.GidneyEkera2021.*`,
`FormalRV.Audit.Gidney2025.PPRelease`).

- [HoarePowerProductCoh](HoarePowerProductCoh.lean)
- [HoarePowerProductSupport](HoarePowerProductSupport.lean)
- [HoarePPReleaseCoh](HoarePPReleaseCoh.lean)
- [MaskedPhaseFlips](MaskedPhaseFlips.lean)
- [PowerProduct](PowerProduct.lean)
- [PowerProductRelease](PowerProductRelease.lean)
- [PPReleaseCell](PPReleaseCell.lean)
- [PPReleaseLowering](PPReleaseLowering.lean)
