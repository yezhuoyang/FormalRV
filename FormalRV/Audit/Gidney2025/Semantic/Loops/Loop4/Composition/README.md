# Gidney2025: Loops/Loop4/Composition

September 28: with the framed `gLoop4Step` and `gLoop4` specs (user decisions
2026-09-28), `HoareLoop4StepRow.source_row_closed` proves the step row and
`HoareLoop4LoopRow.loop_source_row` the loop row, each from the parsed rows of its
callees only (no callee body, no callee premise). The old step-row consumers
(`HoareLoop4StepConsume.row_on_family`, `HoareLoop4Specialize.cells_of_block`) keep
their statements and are now proved from the framed row.

September 25 continuation: the actual mixed subtraction/readout handoff and
supported-matrix subtraction consumer reuse parsed assertions and shared proofs.
The 21 new helper theorems pass 59 focused checks. Review removed 100 callee-body
bypasses and dependent claims, with no authored specification removed. Whole
parent composition and the final at-least-1/8 outcome remain open. Last verified
Gidney lower bound:19/52; new whole specifications claimed:0.

Current aggregate validation is blocked by another paper's source changes and
build errors. The component build includes every changed Lean module and excludes
two untouched modules with those failing external dependencies. See the latest
semantic gap map for exact scope, evidence and pending census; do not infer a
whole-paper result from the older entries below.

The release caller now consumes the full spectator-scoped source assertion.
The former circuit-locality premise is removed. Focused checks pass; current
aggregate validation and whole-loop completion remain separate obligations.

[Back to semantic index](../../../README.md)

File placement identifies the subject; it does not assert that every obligation is closed.

- [HoareLoop4AccAvoidance](HoareLoop4AccAvoidance.lean)
- [HoareLoop4AddBackConsume](HoareLoop4AddBackConsume.lean)
- [HoareLoop4AddBackRows](HoareLoop4AddBackRows.lean)
- [HoareLoop4Admission](HoareLoop4Admission.lean)
- [HoareLoop4CompareCoherent](HoareLoop4CompareCoherent.lean)
- [HoareLoop4CompareConsume](HoareLoop4CompareConsume.lean)
- [HoareLoop4Compare](HoareLoop4Compare.lean)
- [HoareLoop4ComparisonLookup](HoareLoop4ComparisonLookup.lean)
- [HoareLoop4ConditionalRows](HoareLoop4ConditionalRows.lean)
- [HoareLoop4ConditionalTailRows](HoareLoop4ConditionalTailRows.lean)
- [HoareLoop4Family](HoareLoop4Family.lean)
- [HoareLoop4FiveCalleeRows](HoareLoop4FiveCalleeRows.lean)
- [HoareLoop4FramedConsume](HoareLoop4FramedConsume.lean)
- [HoareLoop4FramedExit](HoareLoop4FramedExit.lean)
- [HoareLoop4FramedFamily](HoareLoop4FramedFamily.lean)
- [HoareLoop4FramedSpec](HoareLoop4FramedSpec.lean)
- [HoareLoop4LawNumeric](HoareLoop4LawNumeric.lean)
- [HoareLoop4LookupCompare](HoareLoop4LookupCompare.lean)
- [HoareLoop4LookupConsume](HoareLoop4LookupConsume.lean)
- [HoareLoop4LookupContinue](HoareLoop4LookupContinue.lean)
- [HoareLoop4LookupContract](HoareLoop4LookupContract.lean)
- [HoareLoop4LookupPrefix](HoareLoop4LookupPrefix.lean)
- [HoareLoop4LoopAdmission](HoareLoop4LoopAdmission.lean)
- [HoareLoop4LoopCells](HoareLoop4LoopCells.lean)
- [HoareLoop4LoopCoherent](HoareLoop4LoopCoherent.lean)
- [HoareLoop4LoopContract](HoareLoop4LoopContract.lean)
- [HoareLoop4LoopFamily](HoareLoop4LoopFamily.lean)
- [HoareLoop4LoopFramedSpec](HoareLoop4LoopFramedSpec.lean)
- [HoareLoop4LoopLowering](HoareLoop4LoopLowering.lean)
- [HoareLoop4LoopRow](HoareLoop4LoopRow.lean)
- [HoareLoop4LoopStep](HoareLoop4LoopStep.lean)
- [HoareLoop4LoopWriters](HoareLoop4LoopWriters.lean)
- [HoareLoop4PhaseConsume](HoareLoop4PhaseConsume.lean)
- [HoareLoop4PhaseRows](HoareLoop4PhaseRows.lean)
- [HoareLoop4PrefixRows](HoareLoop4PrefixRows.lean)
- [HoareLoop4ProductConsume](HoareLoop4ProductConsume.lean)
- [HoareLoop4ProductRows](HoareLoop4ProductRows.lean)
- [HoareLoop4ProductTailRows](HoareLoop4ProductTailRows.lean)
- [HoareLoop4ReleaseConsume](HoareLoop4ReleaseConsume.lean)
- [HoareLoop4SecondLookupConsume](HoareLoop4SecondLookupConsume.lean)
- [HoareLoop4Specialize](HoareLoop4Specialize.lean)
- [HoareLoop4StepAddBackTable](HoareLoop4StepAddBackTable.lean)
- [HoareLoop4StepAvoids](HoareLoop4StepAvoids.lean)
- [HoareLoop4StepCells](HoareLoop4StepCells.lean)
- [HoareLoop4StepChannel](HoareLoop4StepChannel.lean)
- [HoareLoop4StepComposition](HoareLoop4StepComposition.lean)
- [HoareLoop4StepCondCompare](HoareLoop4StepCondCompare.lean)
- [HoareLoop4StepCondLookup](HoareLoop4StepCondLookup.lean)
- [HoareLoop4StepCondMarginal](HoareLoop4StepCondMarginal.lean)
- [HoareLoop4StepCondReadout](HoareLoop4StepCondReadout.lean)
- [HoareLoop4StepConsume](HoareLoop4StepConsume.lean)
- [HoareLoop4StepContract](HoareLoop4StepContract.lean)
- [HoareLoop4StepFamilySum](HoareLoop4StepFamilySum.lean)
- [HoareLoop4StepFirstMarginal](HoareLoop4StepFirstMarginal.lean)
- [HoareLoop4StepInputFamily](HoareLoop4StepInputFamily.lean)
- [HoareLoop4StepLowering](HoareLoop4StepLowering.lean)
- [HoareLoop4StepMarginal](HoareLoop4StepMarginal.lean)
- [HoareLoop4StepMxTable](HoareLoop4StepMxTable.lean)
- [HoareLoop4StepProducts](HoareLoop4StepProducts.lean)
- [HoareLoop4StepReadWeights](HoareLoop4StepReadWeights.lean)
- [HoareLoop4StepRow](HoareLoop4StepRow.lean)
- [HoareLoop4StepSecondLookup](HoareLoop4StepSecondLookup.lean)
- [HoareLoop4StepSideFactors](HoareLoop4StepSideFactors.lean)
- [HoareLoop4StepSuffixPairs](HoareLoop4StepSuffixPairs.lean)
- [HoareLoop4StepSuffixStages](HoareLoop4StepSuffixStages.lean)
- [HoareLoop4StepVentPhases](HoareLoop4StepVentPhases.lean)
- [HoareLoop4StepVented](HoareLoop4StepVented.lean)
- [HoareLoop4StepWhole](HoareLoop4StepWhole.lean)
- [HoareLoop4SubConsume](HoareLoop4SubConsume.lean)
- [HoareLoop4TailRows](HoareLoop4TailRows.lean)
- [HoareLoop4TripLabels](HoareLoop4TripLabels.lean)
- [HoareLoop4WholePhaseRows](HoareLoop4WholePhaseRows.lean)
- [HoareLoop4WholeProductRows](HoareLoop4WholeProductRows.lean)
- [HoareLoop4WholeTailRows](HoareLoop4WholeTailRows.lean)
- [HoareLoop4Window](HoareLoop4Window.lean)
