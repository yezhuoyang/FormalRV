# Gidney2025 · Third-loop repair: candidate costs

[Paper audit](../../../README.md) · [resource guide](../../README.md)

Count the eleven-statement A2 repair candidate and its added ANF phase correction. These candidate theorems must be distinguished from a theorem about the installed whole program.

**Example.** The added vent changes the Clifford count by its table-dependent correction cost; it adds no Toffoli, T, rotation or measurement cost.

<details>
<summary>Proof modules (6)</summary>

- [HoareLoop3A2CallCost](HoareLoop3A2CallCost.lean)
- [HoareLoop3A2CallResource](HoareLoop3A2CallResource.lean)
- [HoareLoop3A2Cost](HoareLoop3A2Cost.lean)
- [HoareLoop3A2Resource](HoareLoop3A2Resource.lean)
- [HoareLoop3A2ResourceArguments](HoareLoop3A2ResourceArguments.lean)
- [HoareLoop3A2VentCost](HoareLoop3A2VentCost.lean)

</details>

These logical results do not establish physical runtime or qubit capacity. Use the [resource guide](../../README.md) for the checked schedule, machine and limits.
