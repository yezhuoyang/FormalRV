# Gidney2025 · Loop3: locality

[Paper audit](../../../../../README.md) · [semantic guide](../../../../README.md)

Prove register support and spectator preservation needed by the surrounding composition. This folder concerns the table-driven modular residue computation. Here “A2” names the third-step repair candidate; it is not the paper’s Assumption 2. Candidate proofs and installed-source proofs have distinct scopes.

**Example.** A gadget acting on register A must preserve an entangled spectator B in the sense required by its framed assertion.

<details>
<summary>Proof modules (9)</summary>

- [HoareLoop3A2AddressRestore](HoareLoop3A2AddressRestore.lean)
- [HoareLoop3A2ArithmeticLabels](HoareLoop3A2ArithmeticLabels.lean)
- [HoareLoop3A2BasisLabels](HoareLoop3A2BasisLabels.lean)
- [HoareLoop3A2CommonFrame](HoareLoop3A2CommonFrame.lean)
- [HoareLoop3A2ExactFrame](HoareLoop3A2ExactFrame.lean)
- [HoareLoop3A2Footprint](HoareLoop3A2Footprint.lean)
- [HoareLoop3A2Frame](HoareLoop3A2Frame.lean)
- [HoareLoop3A2OutputFrame](HoareLoop3A2OutputFrame.lean)
- [HoareLoop3A2OutputScratch](HoareLoop3A2OutputScratch.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
