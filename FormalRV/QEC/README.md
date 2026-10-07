# QEC: codes and explicit extraction circuits

The reusable QEC layer describes encoded logical operations, stabilizer checks and physical extraction circuits over virtual qubits. A machine schedule and its finite services are separate obligations.

## A small example

A check $`Z_0Z_1`$ has projectors $`(I\pm Z_0Z_1)/2`$. An extraction proof must show that the implemented ancilla circuit measures this observable while preserving the appropriate commuting information.

A code declaration or an ideal extraction theorem is not a proof of fault-tolerant distance or a full-machine runtime. Start with [code families](Codes/README.md) or [lattice surgery](LatticeSurgery/README.md).

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Circuit/PhysCircuit.lean](Circuit/PhysCircuit.lean)
- [Circuit/SyndromeExtraction.lean](Circuit/SyndromeExtraction.lean)
- [Circuit/ExtractionCount.lean](Circuit/ExtractionCount.lean)
- [Circuit/CircuitSemantics.lean](Circuit/CircuitSemantics.lean)
- [Time/LogicalCycle.lean](Time/LogicalCycle.lean)
- [LatticeSurgery/XSurgeryBuilder.lean](LatticeSurgery/XSurgeryBuilder.lean)
- [Addressing.lean](Addressing.lean)
- [BasisCodec.lean](BasisCodec.lean)
- [BlockAddressing.lean](BlockAddressing.lean)
- [CodeBuilders.lean](CodeBuilders.lean)

<details>
<summary>Additional modules in this directory</summary>

[CodeDimension](CodeDimension.lean), [CSSCode](CSSCode.lean), [FrontendAlgebraic](FrontendAlgebraic.lean), [GF2Linear](GF2Linear.lean), [GF2Linearity](GF2Linearity.lean), [GF2Rank](GF2Rank.lean), [GF2Witness](GF2Witness.lean), [Instances](Instances.lean), [LDPCMatrix](LDPCMatrix.lean), [Logical](Logical.lean), [LogicalFinder](LogicalFinder.lean), [LogicalMeasurementGeneral](LogicalMeasurementGeneral.lean), [LPCssCondition](LPCssCondition.lean), [LPInstancesValid](LPInstancesValid.lean), [QECCodeInstances](QECCodeInstances.lean), [StabilizerCode](StabilizerCode.lean).

</details>

Related guides: [Codes](Codes/README.md), [Gidney21](Gidney21/README.md), [LatticeSurgery](LatticeSurgery/README.md), [LogicalLayout](LogicalLayout/README.md).
