# CainXu2026: Lookup

[Back to semantic index](../README.md)

Lookup proofs relate an address register, the table value and the output/work registers. Measured unlookup additionally needs a phase correction so that erasing a word does not disturb address superpositions.

**Reading example:** `|x>|0>` becomes `|x>|T(x)>`; a correct cleanup restores the second register and the first register's relative phases.

- [HoareDeferredUnlookup](HoareDeferredUnlookup.lean)

The lookup itself is the decoded lookup since 2026-10-11; its row is proved with the full-state
rows ([full-state rows](../FullState/README.md), `CxDQ.dq_parsedCall`).
