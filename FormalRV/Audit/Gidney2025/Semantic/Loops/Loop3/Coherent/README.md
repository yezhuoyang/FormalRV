# Gidney2025 · Loop3: coherent

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md)

Track arbitrary superpositions and every measurement branch, including relative phases. This folder concerns the table-driven modular residue computation.

**Example.** After X readout a branch may acquire (−1)^f(x). The correction must remove the x-dependent sign before branches are merged.

<details>
<summary>Proof modules (17)</summary>

- [HoareLoop3CohBranch](HoareLoop3CohBranch.lean)
- [HoareLoop3CohFinal](HoareLoop3CohFinal.lean)
- [HoareLoop3CohGiven](HoareLoop3CohGiven.lean)
- [HoareLoop3CohInit](HoareLoop3CohInit.lean)
- [HoareLoop3CohInitChain](HoareLoop3CohInitChain.lean)
- [HoareLoop3CohInitStage](HoareLoop3CohInitStage.lean)
- [HoareLoop3CohMxRows](HoareLoop3CohMxRows.lean)
- [HoareLoop3CohOut](HoareLoop3CohOut.lean)
- [HoareLoop3CohSpec](HoareLoop3CohSpec.lean)
- [HoareLoop3CohStages](HoareLoop3CohStages.lean)
- [HoareLoop3CohStep](HoareLoop3CohStep.lean)
- [HoareLoop3CohStepRows](HoareLoop3CohStepRows.lean)
- [HoareLoop3CohTools](HoareLoop3CohTools.lean)
- [HoareLoop3CohTrip](HoareLoop3CohTrip.lean)
- [HoareLoop3CohTripLoop](HoareLoop3CohTripLoop.lean)
- [HoareLoop3CohTripRound](HoareLoop3CohTripRound.lean)
- [HoareLoop3CohTripStep](HoareLoop3CohTripStep.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
