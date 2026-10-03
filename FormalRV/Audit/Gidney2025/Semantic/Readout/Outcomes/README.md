# Gidney2025: Readout/Outcomes

[Back to semantic index](../../README.md)

File placement identifies the subject; it does not assert that every obligation is closed.

<!-- gidney-frames-install-20260928 -->
September 28: the approved spectator-framed `mzDescending` row is proved in
`HoareMzFramedRow` (`block`, from the lowered sweep `mzChain`), with its caller readings
(`row_cells`, `row_frame`, `row_lists`, `chain_frame`, `chain_lists`) and its Born column
(`HoareReadoutContracts.mz_semantic`, `mz_parsed_contract`, moved from `HoareReadoutCore`).
The prepared-input `HoareOutcomes.mzDescending_prepared_semantic`/`_parsedCall` were
removed (false for an unnormalized amplitude table under the framed row);
`HoareMzCells.blockAt`/`source_cells` keep their statements and read the framed row.
<!-- /gidney-frames-install-20260928 -->

- [HoareAdderReadoutChain](HoareAdderReadoutChain.lean)
- [HoareAnfReadoutRelease](HoareAnfReadoutRelease.lean)
- [HoareAnfReadoutVent](HoareAnfReadoutVent.lean)
- [HoareMzCells](HoareMzCells.lean)
- [HoareMzFramedRow](HoareMzFramedRow.lean)
- [HoareOutcomes](HoareOutcomes.lean)
- [HoareReadoutContracts](HoareReadoutContracts.lean)
- [HoareReadoutCore](HoareReadoutCore.lean)
- [HoareReadoutFrame](HoareReadoutFrame.lean)
- [HoareXReadoutBranches](HoareXReadoutBranches.lean)
- [HoareXReadoutGraphRetain](HoareXReadoutGraphRetain.lean)
- [HoareXReadoutGraphWeights](HoareXReadoutGraphWeights.lean)
- [HoareXReadoutInstrument](HoareXReadoutInstrument.lean)
- [HoareXReadoutOutcomes](HoareXReadoutOutcomes.lean)
- [HoareXReadoutPhysicalWeights](HoareXReadoutPhysicalWeights.lean)
- [HoareXReadoutWeights](HoareXReadoutWeights.lean)
- [MzOutcomes](MzOutcomes.lean)
- [OutcomesChain](OutcomesChain.lean): parsed event decoding and actual output-density
  probability expression and ideal EH success bound `1/6`; the actual program
  success bound `1/8` remains open pending the circuit-to-reference error proof.

- [HoareReadoutFamily](HoareReadoutFamily.lean)
