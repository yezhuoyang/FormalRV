# Gidney2025 · Modular arithmetic: add-back command

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md) · [Modular arithmetic and comparison](../README.md)

The add-back `gidneyModAddBack` as a placed command: the conditional adder at a caller offset (`HoareConditionalAddPlacement`, `HoareConditionalAddSourcePlacement`), the copy, conditional add and release chain and its parsed data (`HoareModAddBackChain`, `HoareModAddBackSourceData`), its placement and physical validity (`HoareModAddBackPlacement`, `HoareModAddBackPhysical`), the record mixture and the selected flag branch (`HoareModAddBackRecord`, `HoareModAddBackBranches`, `HoareModAddBackCoherentTail`), and the lowered gadget with its row (`ModAddBackRow`). The coherent conditional row built on it is in [AddBackConditional](../AddBackConditional/README.md).

<details>
<summary>Proof modules (10)</summary>

- [HoareConditionalAddPlacement](HoareConditionalAddPlacement.lean)
- [HoareConditionalAddSourcePlacement](HoareConditionalAddSourcePlacement.lean)
- [HoareModAddBackBranches](HoareModAddBackBranches.lean)
- [HoareModAddBackChain](HoareModAddBackChain.lean)
- [HoareModAddBackCoherentTail](HoareModAddBackCoherentTail.lean)
- [HoareModAddBackPhysical](HoareModAddBackPhysical.lean)
- [HoareModAddBackPlacement](HoareModAddBackPlacement.lean)
- [HoareModAddBackRecord](HoareModAddBackRecord.lean)
- [HoareModAddBackSourceData](HoareModAddBackSourceData.lean)
- [ModAddBackRow](ModAddBackRow.lean)

</details>
