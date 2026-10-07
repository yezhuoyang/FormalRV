# Hoare logic for the parsed source

A triple states that every input state satisfying P is transformed into a state satisfying Q by the command's existing density semantics.

## A small example

The sequence rule composes $`\{P\}C\{R\}`$ and $`\{R\}D\{Q\}`$. For a swap, the three CNOTs transform $`(u,v)\to(u,u\oplus v)\to(v,u\oplus v)\to(v,u)`$. Coherent extension also tracks off-diagonal basis pairs.

Measurement proofs must retain branch weights and phase corrections. Equal classical output values are not sufficient for a coherent caller; source requirements and prepared-input assumptions remain explicit.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [ActionOfCellStep.lean](ActionOfCellStep.lean)
- [BasisOutcome.lean](BasisOutcome.lean)
- [BasisSpectator.lean](BasisSpectator.lean)
- [BasisSupport.lean](BasisSupport.lean)
- [BasisToCoherent.lean](BasisToCoherent.lean)
- [Cells.lean](Cells.lean)
- [CoherentCells.lean](CoherentCells.lean)
- [CoherentFrame.lean](CoherentFrame.lean)
- [CoherentPairs.lean](CoherentPairs.lean)
- [CoherentReindex.lean](CoherentReindex.lean)

<details>
<summary>Additional modules in this directory</summary>

[DefinitionTransport](DefinitionTransport.lean), [ExpMeasure](ExpMeasure.lean), [ExpMeasureContract](ExpMeasureContract.lean), [ExpMeasureSupport](ExpMeasureSupport.lean), [FiniteFamilyWriter](FiniteFamilyWriter.lean), [GateAvoids](GateAvoids.lean), [GroundArrays](GroundArrays.lean), [KrausCommutation](KrausCommutation.lean), [KrausForm](KrausForm.lean), [LoweringEnv](LoweringEnv.lean), [MarginalComposition](MarginalComposition.lean), [MeasuredOrder](MeasuredOrder.lean), [MeasuredRange](MeasuredRange.lean), [MeasuredUncompute](MeasuredUncompute.lean), [MeasuringRow](MeasuringRow.lean), [Outcomes](Outcomes.lean), [PairRange](PairRange.lean), [PairSupport](PairSupport.lean), [Parsed](Parsed.lean), [Physical](Physical.lean), [PlacedRow](PlacedRow.lean), [PreparedComposition](PreparedComposition.lean), [PreparedFrame](PreparedFrame.lean), [RangeBasisContract](RangeBasisContract.lean), [Readout](Readout.lean), [ReadoutContract](ReadoutContract.lean), [RecordAssertion](RecordAssertion.lean), [RecordChannelFrame](RecordChannelFrame.lean), [RecordCollection](RecordCollection.lean), [RecordColumns](RecordColumns.lean), [RecordConsume](RecordConsume.lean), [RecordFamily](RecordFamily.lean), [RecordFrame](RecordFrame.lean), [RecordJointSelection](RecordJointSelection.lean), [RecordMarginalRow](RecordMarginalRow.lean), [RecordMeasurement](RecordMeasurement.lean), [RecordMeasurementFrame](RecordMeasurementFrame.lean), [RecordMixtureConsume](RecordMixtureConsume.lean), [RecordNormalization](RecordNormalization.lean), [RecordOrderSelection](RecordOrderSelection.lean), [RecordPackedMarginal](RecordPackedMarginal.lean), [RecordPackedSelection](RecordPackedSelection.lean), [RecordPackedSequence](RecordPackedSequence.lean), [RecordPartition](RecordPartition.lean), [RecordPlacement](RecordPlacement.lean), [RecordRelativePlacement](RecordRelativePlacement.lean), [RecordRows](RecordRows.lean), [ResetFrame](ResetFrame.lean), [ResetFrameCells](ResetFrameCells.lean), [Semantic](Semantic.lean), [SourceRows](SourceRows.lean), [UnitaryFrame](UnitaryFrame.lean).

</details>
