# Quantum phase estimation

QPE reads the eigenphase of an input eigenstate using controlled powers and an inverse QFT. Its correctness depends on a concrete or explicitly assumed controlled-unitary oracle.

## A small example

If $`U|\psi\rangle=e^{2\pi i\theta}|\psi\rangle`$ and $`\theta=1/4`$, two ideal phase bits suffice to represent that phase exactly. Controlled powers encode the phase; inverse QFT converts it into a basis outcome.

General phases require probability bounds. The oracle contract and its realization are separate from this phase-estimation argument.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [QPECorrectness.lean](QPECorrectness.lean)
- [ControlledGates.lean](ControlledGates.lean)
- [PhaseKickback.lean](PhaseKickback.lean)
- [QPEAmplitude.lean](QPEAmplitude.lean)
- [QPETwoNearest.lean](QPETwoNearest.lean): the two estimates on either side of a phase have probability at least $`8/\pi^2`$
- [QPE.lean](QPE.lean)
- [ControlCompileAdequacy.lean](ControlCompileAdequacy.lean)
- [ControlCompileChannel.lean](ControlCompileChannel.lean)
