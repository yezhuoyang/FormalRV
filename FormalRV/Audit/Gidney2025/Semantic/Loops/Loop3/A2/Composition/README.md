# Gidney2025 · Loop3: composition

[Paper audit](../../../../../README.md) · [semantic guide](../../../../README.md)

Compose the actual call sequence from its callees’ parsed pre/postconditions. This folder concerns the table-driven modular residue computation. Here “A2” names the third-step repair candidate; it is not the paper’s Assumption 2. Candidate proofs and installed-source proofs have distinct scopes.

**Example.** If {P} A {R} and {R} B {Q}, sequencing gives {P} A;B {Q}. The intermediate R must be derived from A, not assumed.

<details>
<summary>Proof modules (19)</summary>

- [HoareLoop3A2Admission](HoareLoop3A2Admission.lean)
- [HoareLoop3A2Bound](HoareLoop3A2Bound.lean)
- [HoareLoop3A2Call](HoareLoop3A2Call.lean)
- [HoareLoop3A2Callees](HoareLoop3A2Callees.lean)
- [HoareLoop3A2Calls](HoareLoop3A2Calls.lean)
- [HoareLoop3A2CandidateBound](HoareLoop3A2CandidateBound.lean)
- [HoareLoop3A2CoherentParentCall](HoareLoop3A2CoherentParentCall.lean)
- [HoareLoop3A2InnerHandoff](HoareLoop3A2InnerHandoff.lean)
- [HoareLoop3A2InnerInvariant](HoareLoop3A2InnerInvariant.lean)
- [HoareLoop3A2LoadedHandoff](HoareLoop3A2LoadedHandoff.lean)
- [HoareLoop3A2OuterInvariant](HoareLoop3A2OuterInvariant.lean)
- [HoareLoop3A2ParentCall](HoareLoop3A2ParentCall.lean)
- [HoareLoop3A2ParentContract](HoareLoop3A2ParentContract.lean)
- [HoareLoop3A2WorkAdmission](HoareLoop3A2WorkAdmission.lean)
- [HoareLoop3StepBack](HoareLoop3StepBack.lean)
- [HoareLoop3StepMid](HoareLoop3StepMid.lean)
- [HoareLoop3StepPrefix](HoareLoop3StepPrefix.lean)
- [HoareLoop3StepRow](HoareLoop3StepRow.lean)
- [HoareLoop3StepWhole](HoareLoop3StepWhole.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
