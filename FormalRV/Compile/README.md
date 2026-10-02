# QParamPPM to QParamQEC resource verification

The [finite M5 roadmap](COMPLETION_PLAN.md) is authoritative. The goal is to independently
verify actual OCaml output and its symbolic QEC resource bounds, assuming QPPM algorithm
correctness. M5 is open; the former 96% estimate is withdrawn.

`Closure gates: [####-] 4/5 closed`. D1 [source association/coverage](SOURCE_COVERAGE.md),
D2 [local protocol contracts](LOCAL_PROTOCOL_CONTRACTS.md), D3 symbolic composition and
D4 [the public workflow](VERIFIED_WORKFLOW.md) are complete. D5 fixed-corpus release remains.
This counts acceptance gates, not engineering effort.

## Active compiler and proof boundaries

| Responsibility | OCaml implementation | Lean evidence |
| --- | --- | --- |
| Source admission and scope | `Qppm_admission`, `Qppm_hygiene` | `SourcePasses`, `SourceNormalization`, `NativeScopedArtifact` |
| Selected code and local protocols | `Local_plan`, selected code and extraction interfaces | `NativeLocalContracts`, `CodeSelection`, `NativePlanMeasurements`, `EmittedExtraction` |
| Symbolic summaries and placement | `Call_summary`, `Recursive_contract`, `Resource_frame` | `NativePlanReservations`, `NativePlanCalls`, `NativePlanRecursion`, bound/relocation proofs |
| Actual source/output association | `export_plan`, `lowering_plan_export` | `NativePlanArtifact`, `NativeScopedArtifact` |
| Resource verification | Completed QEC output and its headers | `NativeResourceGraph`, `NativeFamilyArtifact`, `QecPhysicalCapacity`; explicit instances use `NativeResourceAudit` |

The [pass architecture](PASS_ARCHITECTURE.md) explains the implemented interfaces and their
remaining boundaries. Later stages must consume the same checked code, port shapes and widths;
separately recomputing dimensions is a source of compiler bugs.

## Check an actual compilation

From the repository root, with OCaml/Dune and Lean available:

```powershell
./scripts/CheckQecPlan.ps1 -Source compiler/examples/checked_empty_guard.qppm
```

The default family mode quantifies over scalar/table environments and certified executions.
For an explicit instance, use `-ResourceMode Instance -Parameters @{n=3}` and required
tables with `-Tables`. Select a native Dune build directory with `-BuildDirectory` when needed.
The script emits associated QEC and Lean files in scratch by default and runs Lean on the proof.
An export alone is not certification.

Every successful run also derives `local_contracts_checked` from the same source/code/output
artifact. It checks local merge/split, preparation, rotation, frame and extraction contracts.
The family endpoint also constructs its call graph and symbolic allocation certificate.

The current `-CheckResources` path certifies one explicit environment. It derives four-space
allocation bounds and a QEC physical reservation including packed data and full encoded ancilla
blocks. It does not include extra private-service workspace or timing. A family theorem must
establish the claim for every admissible parameter/table environment; samples cannot replace it.

## Required evidence and tests

Keep the actual source/code/output association, local protocol contracts, source instruction
coverage, parameter bindings and resource bounds on the same artifacts. The completion gates
are D1 coverage, D2 protocols, D3 symbolic composition, D4 the public workflow and D5 release.

`Examples/CORPUS_MANIFEST.tsv` fixes 36 positive QEC sources and 15 historical/refusal controls.
`scripts/ReviewQecExamples.ps1` runs the broader native/example review. Fresh output matching
saved files is useful regression evidence, not a resource correctness theorem.

Useful current boundaries:

- [Code selection](CODE_SELECTION_CHECKPOINT.md) and [source scope](FORMAL_SCOPE_CHECKPOINT.md).
- [Measurement manifests](MEASUREMENT_MANIFEST_CHECKPOINT.md) and
  [emitted extraction](EMITTED_EXTRACTION_CHECKPOINT.md).
- [Decoder dimensions](EXTRACTION_DECODER_CHECKPOINT.md) and
  [magic resources](MAGIC_RESOURCE_CONNECTION_CHECKPOINT.md).
- [Call summaries](CALL_SUMMARY_CHECKPOINT.md) and
  [instance allocation](WHOLE_PROGRAM_ALLOCATION_CHECKPOINT.md).
- [Current D5 release evidence](D5_RELEASE.md); older [corpus checkpoint](CORPUS_RELEASE_CHECKPOINT.md).

## Scope and pruning

Fault-tolerance, noise suppression, decoder accuracy, magic fidelity, geometry and QPPM
algorithm semantics are outside M5. QEC-to-system workspace/work/time claims require the
separate [system resource contract](RESOURCE_CONTRACT.md); existing downstream tests remain.

The superseded alternate retained-call compiler and its unused helpers/demonstrations were
**deleted**, not moved into another source directory. The [pruning record](PROOF_PRUNING_2026_09_19.md)
records the removed modules and dependency checks. Actual program fixtures and native
resource regression tests remain. Old checkpoint documents may describe retired APIs.

Some retained proofs still share dependencies with older semantic work. Retain those until
an actual consumer can be simplified; do not delete by filename alone. New proof work must
serve a named D1-D5 acceptance condition. Universal acceptance of another Lean compiler or
certificate generator is not a completion requirement.
