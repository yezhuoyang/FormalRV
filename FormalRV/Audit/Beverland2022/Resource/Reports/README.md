# Reports

- [Validation.md](Validation.md): what was run, current results, and open obligations.
- [Validation.json](Validation.json): the same result boundaries in structured form.
- [LogicalGeneration.log](LogicalGeneration.log): existing OCaml source-to-QPPM driver.
- [LogicalCheck.log](LogicalCheck.log): exact regeneration comparison.
- [QecGeneration.log](QecGeneration.log): ordinary surface-code generation diagnostics.
- [SystemRefusal.log](SystemRefusal.log): production refusal of missing machine inputs.
- [PublicRequires.log](PublicRequires.log): 2026-10-18 partial-input contract probe;
  six public or derived inputs were supplied. Exit 3, 61 conditions hold and 256
  remain undecidable. The earlier wrong-size negative control is labeled historical. This checks retained QEC conditions, not missing source conditions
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
- [PSSPCQec.log](PSSPCQec.log): current complete-source QEC generation, including outstanding layout obligations.
- [PSSPCSystemRefusal.log](PSSPCSystemRefusal.log): direct System compilation of the current generated stage refuses missing `react`.
