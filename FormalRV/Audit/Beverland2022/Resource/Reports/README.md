# Reports

- [Validation.md](Validation.md): what was run, current results, and open obligations.
- [Validation.json](Validation.json): the same result boundaries in structured form.
- [LogicalGeneration.log](LogicalGeneration.log): existing OCaml source-to-QPPM driver.
- [LogicalCheck.log](LogicalCheck.log): exact regeneration comparison.
- [QecGeneration.log](QecGeneration.log): ordinary surface-code generation diagnostics.
- [SystemRefusal.log](SystemRefusal.log): production refusal of missing machine inputs.
- [PublicRequires.log](PublicRequires.log): 2026-10-18 partial-input contract probe;
  only `bits=2048` was supplied. Exit 3, 50 conditions hold and 234 remain
  undecidable. This checks retained QEC conditions, not missing source conditions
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
