# Gidney2025 · Shared caller obligations

[Paper audit](../../README.md) · [semantic guide](../README.md)

Collect parameter, mask and reduction requirements used across the program. Admission is a condition on legal calls; the state transformation is proved by the corresponding semantic row.

**Example.** A caller must establish a callee’s requires clause before its pre/postcondition can be composed.

<details>
<summary>Proof modules (5)</summary>

- [HoareLeafContracts](HoareLeafContracts.lean)
- [HoareMaskAdmission](HoareMaskAdmission.lean)
- [HoareReductionAdmission](HoareReductionAdmission.lean)
- [HoareRequirements](HoareRequirements.lean)
- [TransplantedLeafSpecs](TransplantedLeafSpecs.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
