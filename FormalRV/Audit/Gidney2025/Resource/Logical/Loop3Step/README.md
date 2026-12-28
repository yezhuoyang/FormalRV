# Gidney2025 · Third-loop step: costs

[Paper audit](../../../README.md) · [resource guide](../../README.md)

Prices the eleven-statement body of `gLoop3Step`, with its ANF phase correction, and binds the price to the step's five parsed `resource` lines.

**Example.** The added vent changes the Clifford count by its table-dependent correction cost; it adds no Toffoli, T, rotation or measurement cost.

<details>
<summary>Proof modules (6)</summary>

- [HoareLoop3BodyCallCost](HoareLoop3BodyCallCost.lean)
- [HoareLoop3BodyCallResource](HoareLoop3BodyCallResource.lean)
- [HoareLoop3BodyCost](HoareLoop3BodyCost.lean)
- [HoareLoop3BodyResource](HoareLoop3BodyResource.lean)
- [HoareLoop3BodyResourceArguments](HoareLoop3BodyResourceArguments.lean)
- [HoareLoop3BodyVentCost](HoareLoop3BodyVentCost.lean)

</details>

These logical results do not establish physical runtime or qubit capacity. Use the [resource guide](../../README.md) for the checked schedule, machine and limits.
