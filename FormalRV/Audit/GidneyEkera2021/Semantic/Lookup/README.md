# GidneyEkera2021: Lookup

[Back to semantic index](../README.md)

Lookup proofs relate an address register, the table value and the output/work registers. Measured unlookup additionally needs a phase correction so that erasing a word does not disturb address superpositions.

**Reading example:** `|x>|0>` becomes `|x>|T(x)>`; a correct cleanup restores the second register and the first register's relative phases.

- [ChainUnlookup](ChainUnlookup.lean)
- [HoareExponentTableValue](HoareExponentTableValue.lean)
- [HoareLookupAddContract](HoareLookupAddContract.lean)
- [HoareLookupAddWriters](HoareLookupAddWriters.lean)
- [HoareModularTableValue](HoareModularTableValue.lean)
- [HoarePhaseTableContract](HoarePhaseTableContract.lean)
- [HoarePhaseTablePacking](HoarePhaseTablePacking.lean)
- [HoarePhaseTableSource](HoarePhaseTableSource.lean)
- [HoareStraddledExponent](HoareStraddledExponent.lean)
- [HoareTableRequires](HoareTableRequires.lean)
- [HoareUnlookPhaseupCoh](HoareUnlookPhaseupCoh.lean)
- [HoareWindowValue](HoareWindowValue.lean)
- [SegCohTransport](SegCohTransport.lean)
- [UnlookPhaseup](UnlookPhaseup.lean)
