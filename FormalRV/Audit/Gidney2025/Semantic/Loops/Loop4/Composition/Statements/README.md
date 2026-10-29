# Gidney2025 · Loop4: the step statement by statement

[Paper audit](../../../../../README.md) · [semantic guide](../../../../README.md) · [Loop4: composition](../README.md)

The fourth step carried statement by statement through its callees' parsed rows: the first lookup, subtraction and readout (`HoareLoop4StepMxTable`), the add-back and flag readout (`HoareLoop4StepAddBackTable`), the conditional arm (`HoareLoop4StepCondLookup`, `HoareLoop4StepCondCompare`, `HoareLoop4StepCondReadout`, `HoareLoop4StepFirstMarginal`, `HoareLoop4StepSecondLookup`, `HoareLoop4StepCondMarginal`), the products, vents, releases and uncopy (`HoareLoop4StepProducts`, `HoareLoop4StepSuffixPairs`, `HoareLoop4StepSuffixStages`, `HoareLoop4StepMarginal`), the vents cancelling the table signs (`HoareLoop4StepVentPhases`, `HoareLoop4StepInputFamily`, `HoareLoop4StepVented`), and the sum over readings that gives the whole step (`HoareLoop4StepFamilySum`, `HoareLoop4StepSideFactors`, `HoareLoop4StepReadWeights`, `HoareLoop4StepWhole`).

<details>
<summary>Proof modules (19)</summary>

- [HoareLoop4StepAddBackTable](HoareLoop4StepAddBackTable.lean)
- [HoareLoop4StepCondCompare](HoareLoop4StepCondCompare.lean)
- [HoareLoop4StepCondLookup](HoareLoop4StepCondLookup.lean)
- [HoareLoop4StepCondMarginal](HoareLoop4StepCondMarginal.lean)
- [HoareLoop4StepCondReadout](HoareLoop4StepCondReadout.lean)
- [HoareLoop4StepFamilySum](HoareLoop4StepFamilySum.lean)
- [HoareLoop4StepFirstMarginal](HoareLoop4StepFirstMarginal.lean)
- [HoareLoop4StepInputFamily](HoareLoop4StepInputFamily.lean)
- [HoareLoop4StepMarginal](HoareLoop4StepMarginal.lean)
- [HoareLoop4StepMxTable](HoareLoop4StepMxTable.lean)
- [HoareLoop4StepProducts](HoareLoop4StepProducts.lean)
- [HoareLoop4StepReadWeights](HoareLoop4StepReadWeights.lean)
- [HoareLoop4StepSecondLookup](HoareLoop4StepSecondLookup.lean)
- [HoareLoop4StepSideFactors](HoareLoop4StepSideFactors.lean)
- [HoareLoop4StepSuffixPairs](HoareLoop4StepSuffixPairs.lean)
- [HoareLoop4StepSuffixStages](HoareLoop4StepSuffixStages.lean)
- [HoareLoop4StepVentPhases](HoareLoop4StepVentPhases.lean)
- [HoareLoop4StepVented](HoareLoop4StepVented.lean)
- [HoareLoop4StepWhole](HoareLoop4StepWhole.lean)

</details>
