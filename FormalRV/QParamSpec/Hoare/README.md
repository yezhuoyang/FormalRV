# Hoare logic for the parsed source

A triple states that every input state satisfying P is transformed into a state satisfying Q by the command's existing density semantics.

## A small example

The sequence rule composes $`\{P\}C\{R\}`$ and $`\{R\}D\{Q\}`$. For a swap, the three CNOTs transform $`(u,v)\to(u,u\oplus v)\to(v,u\oplus v)\to(v,u)`$. Coherent extension also tracks off-diagonal basis pairs.

Measurement proofs must retain branch weights and phase corrections. Equal classical output values are not sufficient for a coherent caller; source requirements and prepared-input assumptions remain explicit.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [ActionOfCellStep.lean](ActionOfCellStep.lean)
- [BasisCover.lean](Basis/BasisCover.lean)
- [BasisOutcome.lean](Basis/BasisOutcome.lean)
- [BasisSpectator.lean](Basis/BasisSpectator.lean)
- [BasisSupport.lean](Basis/BasisSupport.lean)
- [BasisToCoherent.lean](Basis/BasisToCoherent.lean)
- [Cells.lean](Cells.lean)
- [CoherentCells.lean](Coherent/CoherentCells.lean)
- [CoherentFrame.lean](Coherent/CoherentFrame.lean)
- [CoherentPairs.lean](Coherent/CoherentPairs.lean)
- [CoherentReindex.lean](Coherent/CoherentReindex.lean)

<details>
<summary>Additional modules in this directory</summary>

[DefinitionTransport](DefinitionTransport.lean), [ExpMeasure](Measure/ExpMeasure.lean), [ExpMeasureContract](Measure/ExpMeasureContract.lean), [ExpMeasureSupport](Measure/ExpMeasureSupport.lean), [FiniteFamilyWriter](FiniteFamilyWriter.lean), [GateAvoids](GateAvoids.lean), [GroundArrays](GroundArrays.lean), [KrausForm](KrausForm.lean), [LoweringEnv](LoweringEnv.lean), [MarginalComposition](MarginalComposition.lean), [MeasuredOrder](Measure/MeasuredOrder.lean), [MeasuredRange](Measure/MeasuredRange.lean), [MeasuredUncompute](Measure/MeasuredUncompute.lean), [MeasuringRow](Measure/MeasuringRow.lean), [Outcomes](Readout/Outcomes.lean), [PairRange](PairRange.lean), [PairSupport](PairSupport.lean), [Parsed](Parsed.lean), [Physical](Physical.lean), [PlacedRow](PlacedRow.lean), [PreparedComposition](PreparedComposition.lean), [PreparedFrame](Frame/PreparedFrame.lean), [RangeBasisContract](RangeBasisContract.lean), [Readout](Readout/Readout.lean), [ReadoutContract](Readout/ReadoutContract.lean), [RecordAssertion](Record/RecordAssertion.lean), [RecordChannelFrame](Record/RecordChannelFrame.lean), [RecordColumns](Record/RecordColumns.lean), [RecordConsume](Record/RecordConsume.lean), [RecordFamily](Record/RecordFamily.lean), [RecordFrame](Record/RecordFrame.lean), [RecordJointSelection](Record/RecordJointSelection.lean), [RecordMarginalRow](Record/RecordMarginalRow.lean), [RecordMeasurement](Record/RecordMeasurement.lean), [RecordMeasurementFrame](Record/RecordMeasurementFrame.lean), [RecordMixtureConsume](Record/RecordMixtureConsume.lean), [RecordNormalization](Record/RecordNormalization.lean), [RecordOrderSelection](Record/RecordOrderSelection.lean), [RecordPackedMarginal](Record/RecordPackedMarginal.lean), [RecordPackedSelection](Record/RecordPackedSelection.lean), [RecordPackedSequence](Record/RecordPackedSequence.lean), [RecordPartition](Record/RecordPartition.lean), [RecordPlacement](Record/RecordPlacement.lean), [RecordRelativePlacement](Record/RecordRelativePlacement.lean), [RecordRows](Record/RecordRows.lean), [ResetFrame](Frame/ResetFrame.lean), [ResetFrameCells](Frame/ResetFrameCells.lean), [Semantic](Semantic.lean), [SourceRows](SourceRows.lean), [UnitaryFrame](Frame/UnitaryFrame.lean).

</details>
