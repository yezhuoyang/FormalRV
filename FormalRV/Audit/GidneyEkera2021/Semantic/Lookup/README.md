# GidneyEkera2021: Lookup

[Back to semantic index](../README.md)

Lookup proofs relate an address register, the table value and the output/work registers. Measured unlookup additionally needs a phase correction so that erasing a word does not disturb address superpositions.

**Reading example:** `|x>|0>` becomes `|x>|T(x)>`; a correct cleanup restores the second register and the first register's relative phases.

The facts about the shared lookups that read no program (the packed phase-table words and their parity, the physical-window weights, the table clause of the top-level requirement) are in [SharedGadgets/Semantic/Lookup](../../../SharedGadgets/Semantic/Lookup/README.md).

- [ChainUnlookup](ChainUnlookup.lean)
- [HoareExponentTableValue](HoareExponentTableValue.lean)
- [HoareLookupAddContract](HoareLookupAddContract.lean)
- [HoareLookupAddWriters](HoareLookupAddWriters.lean)
- [HoareModularTableValue](HoareModularTableValue.lean)
- [HoarePhaseTableContract](HoarePhaseTableContract.lean)
- [HoarePhaseTableSource](HoarePhaseTableSource.lean)
- [HoareStraddledExponent](HoareStraddledExponent.lean)
- [HoareUnlookPhaseupCoh](HoareUnlookPhaseupCoh.lean)
- [SegCohTransport](SegCohTransport.lean)
- [UnlookPhaseup](UnlookPhaseup.lean)
