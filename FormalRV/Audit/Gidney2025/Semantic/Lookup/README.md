# Gidney2025 · Coherent table lookup

[Paper audit](../../README.md) · [semantic guide](../README.md)

Prove the table’s address interpretation, XOR output and clean product workspace. The assertion quantifies over arbitrary address and output amplitudes.

**Example.** For T(0)=1 and T(1)=3, lookup sends (|0⟩+|1⟩)|0⟩/√2 to (|0,1⟩+|1,3⟩)/√2, preserving coherence.

The parts of `PPReleaseCell`, `PPReleaseLowering`, `LookupTableCircuit`, `LookupPPRow` and `LookupPPValue` that read
no program (the release command, its measured-ledger loop rules and record footprints) are in
[SharedGadgets/Semantic/Lookup](../../../SharedGadgets/Semantic/Lookup/README.md).

<details>
<summary>Proof modules (14)</summary>

- [HoareAnfLookupPrefix](HoareAnfLookupPrefix.lean)
- [HoareLookupCells](HoareLookupCells.lean)
- [HoareLookupCoherent](HoareLookupCoherent.lean)
- [HoareLookupCoherentUse](HoareLookupCoherentUse.lean)
- [HoareLookupConsume](HoareLookupConsume.lean)
- [HoareLookupContract](HoareLookupContract.lean)
- [HoareLookupInput](HoareLookupInput.lean)
- [HoareLookupRow](HoareLookupRow.lean)
- [HoareLookupWriters](HoareLookupWriters.lean)
- [LookupPPRow](LookupPPRow.lean)
- [LookupPPValue](LookupPPValue.lean)
- [LookupTableCircuit](LookupTableCircuit.lean)
- [LookupTableLoop](LookupTableLoop.lean)
- [LookupTableSyntax](LookupTableSyntax.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
