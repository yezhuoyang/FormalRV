# Gidney2025 · Loop4: callee rows at the step

[Paper audit](../../../../../README.md) · [semantic guide](../../../../README.md) · [Loop4: composition](../README.md)

The callees' rows consumed at the fourth step's caller families, and the step contract built from them: the lookups (`HoareLoop4LookupConsume`, `HoareLoop4LookupContinue`, `HoareLoop4SecondLookupConsume`), the subtraction and the add-back (`HoareLoop4SubConsume`, `HoareLoop4PrefixRows`, `HoareLoop4AddBackConsume`, `HoareLoop4AddBackRows`), the comparison and the conditional tail (`HoareLoop4CompareConsume`, `HoareLoop4ConditionalRows`, `HoareLoop4ConditionalTailRows`), the products, phaseups and releases (`HoareLoop4ProductConsume`, `HoareLoop4PhaseConsume`, `HoareLoop4ReleaseConsume`, `HoareLoop4TailRows`, `HoareLoop4ProductTailRows`, `HoareLoop4ProductRows`), the whole-step hypotheses (`HoareLoop4WholeTailRows`, `HoareLoop4WholePhaseRows`, `HoareLoop4WholeProductRows`) and the step contract (`HoareLoop4StepContract`).

<details>
<summary>Proof modules (20)</summary>

- [HoareLoop4AddBackConsume](HoareLoop4AddBackConsume.lean)
- [HoareLoop4AddBackRows](HoareLoop4AddBackRows.lean)
- [HoareLoop4CompareConsume](HoareLoop4CompareConsume.lean)
- [HoareLoop4ConditionalRows](HoareLoop4ConditionalRows.lean)
- [HoareLoop4ConditionalTailRows](HoareLoop4ConditionalTailRows.lean)
- [HoareLoop4LookupConsume](HoareLoop4LookupConsume.lean)
- [HoareLoop4LookupContinue](HoareLoop4LookupContinue.lean)
- [HoareLoop4PhaseConsume](HoareLoop4PhaseConsume.lean)
- [HoareLoop4PrefixRows](HoareLoop4PrefixRows.lean)
- [HoareLoop4ProductConsume](HoareLoop4ProductConsume.lean)
- [HoareLoop4ProductRows](HoareLoop4ProductRows.lean)
- [HoareLoop4ProductTailRows](HoareLoop4ProductTailRows.lean)
- [HoareLoop4ReleaseConsume](HoareLoop4ReleaseConsume.lean)
- [HoareLoop4SecondLookupConsume](HoareLoop4SecondLookupConsume.lean)
- [HoareLoop4StepContract](HoareLoop4StepContract.lean)
- [HoareLoop4SubConsume](HoareLoop4SubConsume.lean)
- [HoareLoop4TailRows](HoareLoop4TailRows.lean)
- [HoareLoop4WholePhaseRows](HoareLoop4WholePhaseRows.lean)
- [HoareLoop4WholeProductRows](HoareLoop4WholeProductRows.lean)
- [HoareLoop4WholeTailRows](HoareLoop4WholeTailRows.lean)

</details>
