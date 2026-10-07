# Gidney2025 · Loop3: readout

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md)

Connect readout records to the loop’s retained data and subsequent corrections. This folder concerns the table-driven modular residue computation.

**Example.** A measurement produces both an output branch and a record; its consumer must use that same record, at a fresh in-bounds location.

<details>
<summary>Proof modules (2)</summary>

- [HoareLoop3AdderReadout](HoareLoop3AdderReadout.lean)
- [HoareLoop3FinalReadout](HoareLoop3FinalReadout.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
