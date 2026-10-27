# Reports

**Full-stack implementation milestone completion: 62.5% (5/8), as of
26 October 2026.** See the [shared completion rubric and remaining milestones](Validation.md#completion-percentage).
This is the overall audit status, not this component's proof coverage or a time estimate.

- [Validation.md](Validation.md): what was run, current results, and open obligations.
- [Validation.json](Validation.json): the same result boundaries in structured form.
- [LogicalGeneration.log](LogicalGeneration.log): existing OCaml source-to-QPPM driver.
- [LogicalCheck.log](LogicalCheck.log): exact regeneration comparison.
- [QecGeneration.log](QecGeneration.log): ordinary surface-code generation diagnostics.
- [SystemRefusal.log](SystemRefusal.log): production refusal of missing machine inputs.
- [SystemAdmission.log](SystemAdmission.log): 2026-10-26 strict System compile at the assumed point
  (`point-checks`): exit 0, the installed listing byte for byte, every C5 and C6 listing check proved,
  20 C5 separations and 424 C6 span ends at the point only (milestone 6).
- [PublicRequires.log](PublicRequires.log): 2026-10-18 partial-input contract probe;
  six public or derived inputs were supplied. Exit 3, 61 conditions hold and 256
  remain undecidable. This probe and the earlier wrong-size negative control are historical; neither was rerun on the current fused QEC. This checks retained QEC conditions, not missing source conditions
  or a complete paper instance.
- [SourceEffectsTests.log](SourceEffectsTests.log): shared allocator regressions
  for literal disjoint preparations, unknown/overlapping writes and inherited
  allocation depth. The new per-slot refinement is not covered by the existing
  namespace-level Lean effect certificate.
- [LeanBuild.log](LeanBuild.log): joint Pinnacle and Beverland target build output;
  [Validation.json](Validation.json) records its scope and the prior checkpoint commits.
- [LeanSourceCheck.log](LeanSourceCheck.log): fresh source check after include-path correction.
- [ArtifactIdentity.json](ArtifactIdentity.json): joined-stage and imported-member hashes;
  identity metadata, not a verification verdict.

- [DirectCompiler.log](DirectCompiler.log): actual full-source QEC and System-stage attempts; no full-paper VM verdict.
- [PSSPC.json](PSSPC.json): current OCaml-generated partial PSSPC diagnostics.
- [PSSPCTests.log](PSSPCTests.log): focused existing harness, including corrected-X CX elimination, retained outcomes, coherent spectators and private-record refusal controls.
- [PSSPCQec.log](PSSPCQec.log): current complete-source QEC generation, including outstanding layout obligations.
- [PSSPCSystemRefusal.log](PSSPCSystemRefusal.log): historical `ac6e412b` direct System refusal of missing `react`; the later Pauli-recovery stage's refusal is in `DirectCompiler.log`. The current fused QEC was not sent through the unchanged machine preflight again.
