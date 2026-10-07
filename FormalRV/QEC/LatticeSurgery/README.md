# Lattice-surgery primitives

This directory defines logical measurement/surgery constructions and their algebraic and circuit-level proof obligations.

## A small example

A nondestructive joint ZZ measurement projects onto even or odd parity while preserving superpositions within that parity sector. Separate Z measurements would discard more information, so they cannot replace it in a semantic proof.

An ideal projective-measurement proof does not establish noisy fault-tolerant surgery or a hardware routing plan. Inspect code, schedule and noise assumptions separately.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [LDPCSurgery.lean](LDPCSurgery.lean)
- [SurgeryCorrect.lean](SurgeryCorrect.lean)
- [SurgerySchedule.lean](SurgerySchedule.lean)
- [StimEmit.lean](StimEmit.lean)
- [SurfaceShorResourceCount.lean](SurfaceShorResourceCount.lean)
- [SurgeryDemoCNOT.lean](SurgeryDemoCNOT.lean)
- [SurgeryDemoMerge.lean](SurgeryDemoMerge.lean)
- [SurgeryDemoSteane.lean](SurgeryDemoSteane.lean)
- [SurgeryDemoSurface.lean](SurgeryDemoSurface.lean)
- [SurgeryReadout.lean](SurgeryReadout.lean)

<details>
<summary>Additional modules in this directory</summary>

[SurgeryReduction](SurgeryReduction.lean), [VerifiedMergedCode](VerifiedMergedCode.lean), [XSurgeryBuilder](XSurgeryBuilder.lean), [ZSurgeryBuilder](ZSurgeryBuilder.lean).

</details>
