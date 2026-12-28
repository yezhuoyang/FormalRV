# Gidney2025 · Loop3: composition

[Paper audit](../../../../../README.md) · [semantic guide](../../../../README.md)

Compose the actual call sequence from its callees’ parsed pre/postconditions. This folder concerns the table-driven modular residue computation.

**Example.** If {P} A {R} and {R} B {Q}, sequencing gives {P} A;B {Q}. The intermediate R must be derived from A, not assumed.

<details>
<summary>Proof modules (16)</summary>

- [HoareLoop3BodyAdmission](HoareLoop3BodyAdmission.lean)
- [HoareLoop3BodyCall](HoareLoop3BodyCall.lean)
- [HoareLoop3BodyCallees](HoareLoop3BodyCallees.lean)
- [HoareLoop3BodyCoherentParentCall](HoareLoop3BodyCoherentParentCall.lean)
- [HoareLoop3BodyInnerHandoff](HoareLoop3BodyInnerHandoff.lean)
- [HoareLoop3BodyInnerInvariant](HoareLoop3BodyInnerInvariant.lean)
- [HoareLoop3BodyLoadedHandoff](HoareLoop3BodyLoadedHandoff.lean)
- [HoareLoop3BodyOuterInvariant](HoareLoop3BodyOuterInvariant.lean)
- [HoareLoop3BodyParentCall](HoareLoop3BodyParentCall.lean)
- [HoareLoop3BodyParentContract](HoareLoop3BodyParentContract.lean)
- [HoareLoop3BodyWorkAdmission](HoareLoop3BodyWorkAdmission.lean)
- [HoareLoop3StepBack](HoareLoop3StepBack.lean)
- [HoareLoop3StepMid](HoareLoop3StepMid.lean)
- [HoareLoop3StepPrefix](HoareLoop3StepPrefix.lean)
- [HoareLoop3StepRow](HoareLoop3StepRow.lean)
- [HoareLoop3StepWhole](HoareLoop3StepWhole.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
