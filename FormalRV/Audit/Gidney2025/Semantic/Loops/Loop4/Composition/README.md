# Gidney2025 · Loop4: composition

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md)

Compose the actual call sequence from its callees’ parsed pre/postconditions. This folder concerns the residue-dependent contribution to the result accumulator.

**Example.** If {P} A {R} and {R} B {Q}, sequencing gives {P} A;B {Q}. The intermediate R must be derived from A, not assumed.

<details open>
<summary>Subfolders</summary>

- [Calls](Calls/README.md) (12): calls and lowering
- [CalleeRows](CalleeRows/README.md) (20): callee rows at the step
- [Statements](Statements/README.md) (19): the step statement by statement
- [StepRow](StepRow/README.md) (9): the gLoop4Step row
- [LoopRow](LoopRow/README.md) (10): the gLoop4 row

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
