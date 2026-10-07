# Gidney2025 · Loop3: composition

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md)

Compose the actual call sequence from its callees’ parsed pre/postconditions. This folder concerns the table-driven modular residue computation.

**Example.** If {P} A {R} and {R} B {Q}, sequencing gives {P} A;B {Q}. The intermediate R must be derived from A, not assumed.

<details>
<summary>Proof modules (45)</summary>

- [HoareLoop3AddBackFamily](HoareLoop3AddBackFamily.lean)
- [HoareLoop3AddBackHandoff](HoareLoop3AddBackHandoff.lean)
- [HoareLoop3AddBackMarginal](HoareLoop3AddBackMarginal.lean)
- [HoareLoop3Address](HoareLoop3Address.lean)
- [HoareLoop3Arguments](HoareLoop3Arguments.lean)
- [HoareLoop3CleanupCoherent](HoareLoop3CleanupCoherent.lean)
- [HoareLoop3CoherentCopies](HoareLoop3CoherentCopies.lean)
- [HoareLoop3CoherentHandoff](HoareLoop3CoherentHandoff.lean)
- [HoareLoop3CoherentInnerCall](HoareLoop3CoherentInnerCall.lean)
- [HoareLoop3CoherentRange](HoareLoop3CoherentRange.lean)
- [HoareLoop3Contract](HoareLoop3Contract.lean)
- [HoareLoop3CopyContract](HoareLoop3CopyContract.lean)
- [HoareLoop3CopySequence](HoareLoop3CopySequence.lean)
- [HoareLoop3FutureFit](HoareLoop3FutureFit.lean)
- [HoareLoop3Init](HoareLoop3Init.lean)
- [HoareLoop3InitCalls](HoareLoop3InitCalls.lean)
- [HoareLoop3InitCoherent](HoareLoop3InitCoherent.lean)
- [HoareLoop3InnerFamily](HoareLoop3InnerFamily.lean)
- [HoareLoop3InnerFamilyStep](HoareLoop3InnerFamilyStep.lean)
- [HoareLoop3InnerHandoff](HoareLoop3InnerHandoff.lean)
- [HoareLoop3InnerInvariant](HoareLoop3InnerInvariant.lean)
- [HoareLoop3InnerMarginal](HoareLoop3InnerMarginal.lean)
- [HoareLoop3LookupContract](HoareLoop3LookupContract.lean)
- [HoareLoop3Middle](HoareLoop3Middle.lean)
- [HoareLoop3OperandCall](HoareLoop3OperandCall.lean)
- [HoareLoop3Outer](HoareLoop3Outer.lean)
- [HoareLoop3OuterCoherent](HoareLoop3OuterCoherent.lean)
- [HoareLoop3OuterFamily](HoareLoop3OuterFamily.lean)
- [HoareLoop3OuterInvariant](HoareLoop3OuterInvariant.lean)
- [HoareLoop3OuterSyntax](HoareLoop3OuterSyntax.lean)
- [HoareLoop3ParentCoherent](HoareLoop3ParentCoherent.lean)
- [HoareLoop3ParentPhase](HoareLoop3ParentPhase.lean)
- [HoareLoop3ParentSyntax](HoareLoop3ParentSyntax.lean)
- [HoareLoop3RetainedAddress](HoareLoop3RetainedAddress.lean)
- [HoareLoop3Round](HoareLoop3Round.lean)
- [HoareLoop3RoundCalls](HoareLoop3RoundCalls.lean)
- [HoareLoop3RoundHandoff](HoareLoop3RoundHandoff.lean)
- [HoareLoop3Step](HoareLoop3Step.lean)
- [HoareLoop3StepCall](HoareLoop3StepCall.lean)
- [HoareLoop3StepClassical](HoareLoop3StepClassical.lean)
- [HoareLoop3StepContract](HoareLoop3StepContract.lean)
- [HoareLoop3StepParams](HoareLoop3StepParams.lean)
- [HoareLoop3StepUse](HoareLoop3StepUse.lean)
- [HoareLoop3StepWriters](HoareLoop3StepWriters.lean)
- [HoareLoop3WriterAlgebra](HoareLoop3WriterAlgebra.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
