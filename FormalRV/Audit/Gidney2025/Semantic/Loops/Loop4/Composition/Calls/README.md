# Gidney2025 · Loop4: calls and lowering

[Paper audit](../../../../../README.md) · [semantic guide](../../../../README.md) · [Loop4: composition](../README.md)

The fourth step's calls and their lowering: admission (`HoareLoop4Admission`, with the numeric table clauses of `HoareLoop4LawNumeric`), the copy calls and the residue window (`HoareLoop4Window`), the opening lookup, the copy, lookup and arithmetic prefix and the conditional comparison lookup (`HoareLoop4LookupContract`, `HoareLoop4LookupPrefix`, `HoareLoop4ComparisonLookup`), the comparator (`HoareLoop4Compare`, `HoareLoop4LookupCompare`), the lowered 17-statement body (`HoareLoop4StepLowering`, `HoareLoop4StepCells`), and the statement channels and branch phases (`HoareLoop4StepChannel`, `HoareLoop4StepComposition`).

<details>
<summary>Proof modules (12)</summary>

- [HoareLoop4Admission](HoareLoop4Admission.lean)
- [HoareLoop4Compare](HoareLoop4Compare.lean)
- [HoareLoop4ComparisonLookup](HoareLoop4ComparisonLookup.lean)
- [HoareLoop4LawNumeric](HoareLoop4LawNumeric.lean)
- [HoareLoop4LookupCompare](HoareLoop4LookupCompare.lean)
- [HoareLoop4LookupContract](HoareLoop4LookupContract.lean)
- [HoareLoop4LookupPrefix](HoareLoop4LookupPrefix.lean)
- [HoareLoop4StepCells](HoareLoop4StepCells.lean)
- [HoareLoop4StepChannel](HoareLoop4StepChannel.lean)
- [HoareLoop4StepComposition](HoareLoop4StepComposition.lean)
- [HoareLoop4StepLowering](HoareLoop4StepLowering.lean)
- [HoareLoop4Window](HoareLoop4Window.lean)

</details>
