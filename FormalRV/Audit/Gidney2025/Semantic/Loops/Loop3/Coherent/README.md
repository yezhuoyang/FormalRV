# Gidney2025: Loops/Loop3/Coherent

[Back to semantic index](../../../README.md)

File placement identifies the subject; it does not assert that every obligation is closed.

September 29: the coherent `gLoop3` row (user decision 2026-09-28, the coherent loop-3
pair). `∀ i . ∀ rec . ∀α`: coherent over the dlog register, the `ensures` is conditioned on
the forward records `given c[map t < N . l3RecPos(t, ...) - top] = rec`, with amplitude
`1/sqrt(2^N)` and phase `(-1)^l3Phase(rec, ...)`. `HoareLoop3CohFinal.l3_row` proves it at the
lowered parent from its callees' parsed rows only, carrying record branches through the
callee chain (`HoareLoop3CohBranch`).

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
