# Gidney2025 · Source-to-proof bindings

[Paper audit](../../README.md) · [semantic guide](../README.md)

Bind theorem inputs to the parsed program rather than a separately handwritten circuit. The bindings establish which source rows and bodies the proof actually concerns.

**Example.** Editing a source row changes the parsed constant that its binding theorem must match.

<details>
<summary>Proof modules (3)</summary>

- [Elaboration](Elaboration.lean)
- [HoareAdmissionDefinitions](HoareAdmissionDefinitions.lean)
- [HoareSourceFields](HoareSourceFields.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
