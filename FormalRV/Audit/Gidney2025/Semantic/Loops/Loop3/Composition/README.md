# Gidney2025: Loops/Loop3/Composition

<!-- gidney-addback-mixed-20260926 -->
September 26: the checked add-back extension handles mixed readout labels,
reusing shared polarization, mixture and label-admission proofs. The actual
lookup/subtraction/readout/add-back sequence is composed, including both record sums.
Enclosing parent input admission and the whole reverse-step assertion remain open.
Validation: aggregate build, source bindings and fresh census passed. No new whole specification is counted.
<!-- /gidney-addback-mixed-20260926 -->

<!-- gidney-mixed-input-20260925 -->
September 26: the actual two copies, lookup, subtraction and first readout
compose through parsed assertions on the mixed state. Seven new helpers
reuse existing Hoare rules; three proofs were generalized in place. Four
additional lookup-locality bypass/dependent declarations were removed.
Parent admission and the final >=1/8 outcome remain open.
Validation: aggregate source validation and fresh implementation census passed. See the current gap map for scope.
<!-- /gidney-mixed-input-20260925 -->

September 25 continuation: the actual mixed subtraction/readout handoff and
supported-matrix subtraction consumer reuse parsed assertions and shared proofs.
The 21 new helper theorems pass 59 focused checks. Review removed 100 callee-body
bypasses and dependent claims, with no authored specification removed. Whole
parent composition and the final at-least-1/8 outcome remain open. Last verified
Gidney lower bound:19/52; new whole specifications claimed:0.

Current aggregate validation is blocked by another paper's source changes and
build errors. The component build includes every changed Lean module and excludes
two untouched modules with those failing external dependencies. See the latest
semantic gap map for exact scope, evidence and pending census; do not infer a
whole-paper result from the older entries below.

[Back to semantic index](../../../README.md)

File placement identifies the subject; it does not assert that every obligation is closed.

- [HoareLoop3AddBackFamily](HoareLoop3AddBackFamily.lean)
- [HoareLoop3AddBackHandoff](HoareLoop3AddBackHandoff.lean)
- [HoareLoop3AddBackMarginal](HoareLoop3AddBackMarginal.lean)
- [HoareLoop3Address](HoareLoop3Address.lean)
- [HoareLoop3Arguments](HoareLoop3Arguments.lean)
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
- [HoareLoop3InnerFamily](HoareLoop3InnerFamily.lean)
- [HoareLoop3InnerFamilyStep](HoareLoop3InnerFamilyStep.lean)
- [HoareLoop3InnerHandoff](HoareLoop3InnerHandoff.lean)
- [HoareLoop3InnerInvariant](HoareLoop3InnerInvariant.lean)
- [HoareLoop3InnerMarginal](HoareLoop3InnerMarginal.lean)
- [HoareLoop3LookupContract](HoareLoop3LookupContract.lean)
- [HoareLoop3Middle](HoareLoop3Middle.lean)
- [HoareLoop3OperandCall](HoareLoop3OperandCall.lean)
- [HoareLoop3Outer](HoareLoop3Outer.lean)
- [HoareLoop3OuterInvariant](HoareLoop3OuterInvariant.lean)
- [HoareLoop3OuterSyntax](HoareLoop3OuterSyntax.lean)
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

- [HoareLoop3CleanupCoherent](HoareLoop3CleanupCoherent.lean)
- [HoareLoop3InitCoherent](HoareLoop3InitCoherent.lean)
- [HoareLoop3OuterCoherent](HoareLoop3OuterCoherent.lean)
- [HoareLoop3OuterFamily](HoareLoop3OuterFamily.lean)
- [HoareLoop3ParentCoherent](HoareLoop3ParentCoherent.lean): coherent parent assertions and saved-record reindexing;
  whole-parent composition remains open.
