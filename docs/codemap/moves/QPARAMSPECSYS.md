# Planned move: dependency-layer folders for `FormalRV/QParamSpecSys`

Status: **applied on 2026-10-04 in `ef3b6dd0`** (with the other two directories, verified by one full build). The text below is the design as approved.

Design notes: Measured on the code map index built 2026-10-04 09:02 at `3830e413`.

The 502 flat `.lean` files go to 25 folders: 24 library layers plus `Tests`. The 4 Markdown files stay at the area root. Namespaces do not change. Only module names change, which means import lines and the strings that name modules or paths. `mapping.tsv` lists every old path and its new path; `make_mapping.py` produces it.

## Why layers

The folders are dependency layers. A folder imports only folders listed above it in the table, so no two folders import each other. Over the 856 import edges inside the area there are **0 two-way folder pairs** and 0 edges against the layer order. 370 edges cross folders, spread over 141 folder pairs.

A by-topic grouping was tried first: Call, Lifetime, Service, Decode, Transport, Source, Closed, Guarded and so on. It had **42 two-way pairs**, the worst being Source<->Services (18/8) and CallMemory<->Execution (8/5). The topics interleave because the import chain is 39 levels deep and each topic has files at many levels. For example, `CallMemory` sits at level 13, `SourceServices` at 16, and the call-memory files that use `SourceServices` sit at levels 17 to 25.

To get to the layers, the solver ran one minimum cut per layer threshold. It found the layered assignment that moves the fewest files away from their topic label (`optimize.py`, `search.py`). The topics were then split where the cut showed a real layer boundary: `CallMemory` / `CallLeases` / `CallExecution`, `SourceChecks` / `SourceAssembly` / `CallContracts`, and `Composition` / `Relocation` / `Normalization`. After that split, only 11 files needed a named exception.

## Folders (bottom to top)

| # | Folder | Files | Purpose | New code that belongs here |
|---|---|---|---|---|
| 1 | `Core` | 15 | The counted resource of a parsed `.sysprog` listing (`Spec`, `Check`, `Schedule`, `Laws`, `Bounds*`), machine units, named resource clauses, and stable sorting and ordering transport. 8 of the 18 root-build modules are here. | Listing-level counts and laws, unit parsing, and generic ordering lemmas that need no execution semantics. |
| 2 | `Execution` | 18 | The `Lifetimes` allocation ledger and the `Protocol` routing/record interpreter, with their local frame, readiness and interleaving rules. | Rules about one run of the lifetime or protocol interpreter that need neither materialization nor the machine contract. |
| 3 | `Machine` | 9 | Machine contract and integral rates, plus decoder, streaming and preparation batching and routing groups. | Machine declarations, rate arithmetic and batch timing that do not depend on the strict certificate. |
| 4 | `Materialize` | 23 | Finite source expansion at one scalar witness: `Materialize*`, scopes and bindings, primitive source lists and instantiation, indexed schedules, parameter-family witnesses. | Facts about expanding source syntax into an operation list, and about lexical scopes. |
| 5 | `Certificate` | 20 | The strict resource certificate (`VerifiedResources`, `ScheduledResources`, `StructuredResources`, `HeaderTiming`), the authored and parametric budgets, `ProgramResourceBounds`, the text audit (`TextResourceAudit`), reflection, and chunked list checks. | Anything the whole-file certificate itself checks, or the cached and reflected data it reads. |
| 6 | `Composition` | 9 | Sequential composition, iteration and loop invariants of a certified execution, and its uniform transport by clock shift (`ClockTranslation`) and injective renaming (`ResourceTransport`, `IdentityTransport`). | Generic composition and transport of one certified execution, before calls or services. |
| 7 | `SSA` | 9 | Historical SSA: write uniqueness for protocol, whole-trace, stable, compositional and cursor SSA, plus lifetime retirement. | Identity-uniqueness proofs over emitted traces. |
| 8 | `Services` | 19 | Service profiles and reservations: gadget services, reservation admission, sweeps and chunks, bandwidth/volume, iteration resources, and their clock/identity/relocation transport. | Service-axis accounting and its transport; anything about the six service axes except lower bounds. |
| 9 | `SourceChecks` | 9 | The two whole-source checks kept beside the certificate: completion (call returns and deadlines) and whole-call quantum ownership, with their basic assembly. | Base completion and ownership checkers. Rules that build on `SourceServices` go to `SourceAssembly`. |
| 10 | `CallMemory` | 40 | Opaque call frames and private memory: `CallMemory*`, primitive and closed-call memory, borrowed ports and inputs, local call contracts, call-ID and frame transport. | Opaque call-memory ledger rules that do not need the physical lease refinement. |
| 11 | `Relocation` | 9 | Moving gadgets into caller register frames: register offsets, register images, allocation history, borrowed ancilla placement. | Register-frame relocation of instruction lists and its admission facts. |
| 12 | `LowerBounds` | 14 | Schedule-independent lower bounds: service work, causal, footprint and qubit floors, service separation, machine sensitivity. | Lower bounds that hold for every admitted schedule. The commands that read declared lower bounds are in `Commands`. |
| 13 | `Decode` | 8 | Decoder jobs and syndrome records: sized decode, protocol record boundary and closure, decoder assembly, decode-response bounds and ports. | Decoder input/response timing and record-set closure for syndrome-producing components. |
| 14 | `Normalization` | 18 | Closed operand and payload arithmetic and its execution bridges: operand/payload normalization, normalized executions and certificates, register-bound transport, instantiation timing. | Rules that change only expression syntax (operands, payloads, offsets) and keep the semantics. |
| 15 | `SourceAssembly` | 44 | Source admission assembled from local contracts: `SourceServices` (21 importers), primitive and mixed source plans, source loops, families and projections, and the completion/ownership rules built on them. | Source-level assembly that reads `SourceServices` or primitive source expansions. This is the default home for a new `Source*` or `Primitive*` rule. |
| 16 | `Instrument` | 40 | Branch-sensitive execution of SysProg: `SystemInstrument*`, guards, scoped execution paths, potential SSA, record channels, the schedule floor. | Instrument semantics, guard commutation and scoped-path facts. |
| 17 | `CallLeases` | 21 | The upper call-memory layer. It connects the opaque ledger to real physical leases (refinement, return, entry readiness, lease and port order), and reuses whole call-memory certificates at later epochs and in families. | Call-memory rules that need actual leases or `SourceServices`. |
| 18 | `CallContracts` | 30 | Local call contracts as reusable objects: proof registries and families, composite, resolved, prepared, symbolic and quantified calls, coordinate/interval reindexing, and environment/field extension of saved contracts. | New ways to register, specialize or reindex a proved local call contract. |
| 19 | `Closed` | 14 | Saved closed executions reused at later epochs, in other caller environments and for any number of repetitions, plus the canonical clock reuse of a strict certificate. | Epoch/environment/repetition reuse of a closed saved execution. |
| 20 | `CallExecution` | 35 | Physical execution of mixed caller/callee instructions: ready-port call rules, lifetime selection, owned/saved rules, caller snapshots, and the mixed plan assembled from source admission (`CallPlanAssembly`). | Rules that produce the canonical physical execution of a caller with opaque calls. |
| 21 | `Parametric` | 6 | Per-invocation resource clauses at opaque call boundaries, and uniform call specifications. | Per-call symbolic specification assembly. |
| 22 | `Commands` | 9 | The elaboration commands and their tops: `ResourceCertificateCommand` (146 importers in examples), `VMResources`, the declared lower-bound commands, `SharedSource`, the authored gadget-interface reader, and library reuse (`GadgetSourceReuse`, `GadgetContextReuse`, `GadgetTableExtension`). | A new `sys_certify_*`-style command or authored-text reader. A module that a command imports belongs in a lower layer. |
| 23 | `Guarded` | 36 | Guarded opaque boundaries: guarded call interfaces and contracts, boundary assembly, hierarchy and recursive registries, and epoch reuse of guarded calls. | Guarded-call and recursive-registry rules. |
| 24 | `Public` | 21 | The human-visible gadget interface: public protocol, routing, offset, decoder and gadget contracts and their reuse. | Public-interface coverage rules. They add to the certificate and never replace it. |
| 25 | `Tests` | 26 | Every `*Tests` and `*Controls` module: executable regressions and kernel-checked counterexamples. Only other tests import them. CI and the Check scripts build some of them by name. | New regressions and controls. Nothing outside `Tests` may import from here. |

Nesting: one level only (`QParamSpecSys/<Folder>/<File>.lean`). Folder names that equal an old module name (`CallMemory`, `Composition`, `Materialize`) hold that module (`CallMemory/CallMemory.lean`, and so on).

## Rules

`make_mapping.py` matches ordered regexes over the basename, and the first match wins. Subject patterns cover most files, for example `^Guarded` goes to `Guarded`, `^Public` to `Public`, and `^System|^RecordChannel` to `Instrument`. 11 named exceptions come first. Each one is forced by an import:

- `MaterializedClock`, `MaterializeScopeExtension`, `ClosedOperationEnvironment`, `ClosedCallSummaryValidity` and `IdentitySourceSummary` go to `SourceAssembly`, because they import `SourceServices` or `MixedPlanClock`.
- `CanonicalClock`, `CanonicalVerifiedClock` and `ClockInstructionInvariants` go to `Closed`, because they import `SystemPathClock` and `ClockLifetimeContract`.
- `ClosedReservationIterations` and `OpaqueRouteBoundary` go to `Guarded`, because they import guarded boundaries.
- `ClosedLifetimeReordering` goes to `CallExecution`, because it imports `LifetimeSelectionReturn`.
- `DeclaredLowerBounds` and `DeclaredOperationLowerBounds` go to `Commands`, because they import `ResourceCertificateCommand`.
- `SystemScheduleFloor` goes to `Instrument`, because it imports `SystemInstrumentAudit`.

`ClosedCallMemory{Epoch,Iterations,Families,Decoded}` and nine named `CallMemory*` files go to `CallLeases`. That rule is listed before the `CallMemory` rule.

## Stays

| Path | Reason |
|---|---|
| `README.md`, `VM_CERTIFICATES.md`, `CALLER_SCOPE_AUDIT.md`, `QUANTIFIED_FAMILIES.md` | Area-level documentation stays at the root. They refer to modules by bare file name (`Spec.lean`), so those links need a hand edit. README should gain this folder table. |

No area path is claimed in `docs/codemap/owners.json`. `MachineUnits.lean` and `NamedResourceSpec.lean` were last changed by formalrv-71 in `94088ab9`, which is committed, and they have no claim. Both go to `Core`. Ask 71 for pending edits before applying.

## References a move would break (outside the area's own imports)

Generated by `refs.py` (every occurrence: `refs_hits.tsv`) and `classify_refs.py` (per file: `refs_by_file.tsv`). The search covered all tracked text files plus untracked ones.

| Action | Files | Occurrences | How |
|---|---|---|---|
| Lean `import` lines (FormalRV/, FormalRV.lean, scripts/*.lean) | 548 (+502 area files) | 925 external | `move.py` rewrites them. The dry run reports 1,043 Lean files and 1,781 lines in total, including the area's own 856 imports. |
| Exact strings in `move.py` scope | 13 | 93 | Mechanical: `scripts/CheckSystemResources.ps1` 29, `ftq_vm/audit.py` 22, `ftq_vm/audit_compiled_maintenance.py` 19, `.github/workflows/lean_action_ci.yml` 8, `ftq_vm/audit_mixed_calls.py` 3, `compiler/test/local_clock_scaling.ml` 2, `scripts/CheckZZSystemSpec.ps1` 2, `ftq_vm/audit_parameters.py` 2, `ftq_vm/audit_boundary.py` 2, `compiler/test/index_cancellation.ml` 1, `scripts/CheckSystemCorpus.ps1` 1, `scripts/CheckDJSystemSpec.ps1` 1, `scripts/CheckFTQVMSpecs.ps1` 1. |
| Exact strings outside `move.py` scope | 39 | 237 | Mechanical by the same exact replacement once `move.py`'s file list is widened to `FormalRV/**/*.py` and the input manifests `FormalRV/**/*proofs.json`. That is 22 manifests (GE2021Readout/proofs.json 62, PreparationShared/placement_proofs.json 20, ...) and 16 Example audit scripts (GE2021Readout/audit_opaque_assembly.py 14, audit_reservations.py 8, SizedDecode/audit.py 7, GE2021Const/proof_audit.py 7, GE2021Preparation/audit_source_import.py 6, ...). |
| Constructed at run time | 6 | 124 | Hand edit. `ftq_vm/audit.py` (95: `ROOT / 'FormalRV/QParamSpecSys' / (name + '.lean')` over name tuples). `ftq_vm/audit_composition.py` (9) and `ftq_vm/audit_boundary.py` (7) use one name list both for the module (`'FormalRV.QParamSpecSys.' + name`, path) and for the namespace (``ACCEPTS `FormalRV.QParamSpecSys.{name}.{rule}` ``), so the module path and the namespace must be split. `FormalRV/Examples/GE2021Readout/audit_readout_execution.py` (5: `'FormalRV.QParamSpecSys.'+name`), `ScalableLifetimeSelection/audit_proofs.py` (4: `FRAMEWORK = 'FormalRV.QParamSpecSys.'`), `GE2021Const/proof_audit.py` (4: `(ROOT/'FormalRV/QParamSpecSys').glob('*.lean')` must become `rglob`). |
| Namespace text that must NOT change | 3 | 4 | `compiler/test/index_cancellation.ml:28` and `compiler/test/local_clock_scaling.ml:183` emit `open FormalRV.QEC.Parametric FormalRV.QParamSpecSys.X`. The current `move.py` namespace guard looks back only 16 characters, so it **would rewrite these two lines** (line 354 is guarded). `FormalRV/Examples/GE2021Preparation/generate_service_candidates.py:26` emits `'open FormalRV.QParamSpecSys.ServiceSweepChunks'`, which a widened rewrite must skip. |
| Docs and records | 85 | 12,927 | 39 Markdown files (63 links, all exact paths; for example `FormalRV/Examples/GuardedInstrument/README.md` 5, `FormalRV/QParamSys/README.md` 5, `FormalRV/Compile/RESOURCE_CONTRACT.md` 3). Comments in `compiler/lib/{spec_decl,sys_ast,rules2}.ml` and `FormalRV/Core/FoldMax.lean`. 42 recorded audit JSON reports (12,859 keys holding sha256 digests of `.lean`/`.olean` paths): regenerate them by re-running the audits rather than editing by hand. |
| archive/ | 118 | 2,322 | Not rewritten and not built (71 Lean files import area modules). |

Also by hand: `docs/codemap/areas.json` (6 QParamSpecSys components use brace globs over flat paths) and `docs/codemap/findings.json` (17 paths).

## Risks

1. `move.py` would corrupt two emitted `open` lines in `compiler/test` (see above). Exclude them, or widen `NAMESPACE_CONTEXT` to the whole `open` clause.
2. Five Python audits build module names, paths or globs from bare names. Until they are edited, `ftq_vm/audit*.py` crashes on missing paths (`digest(p)`), and `proof_audit.py` silently watches no files.
3. The code map `refs` table misses module names in single quotes. `scripts/CheckSystemResources.ps1` names 29 area modules that `dependents` does not list.
4. Stale `.lake/build/lib/lean/FormalRV/QParamSpecSys/*.olean` files keep the old module names importable. Delete them after the move so a missed reference fails.
5. 401 of the 502 modules are outside the root build. Validation needs the full build (`FormalRV.Targets.All`) plus `scripts/CheckSystemResources.ps1`, the `ftq_vm/audit*.py --lean` runs and the Example audits. That means one build slot.
6. `FormalRV.lean` (4 imports) carries other sessions' uncommitted edits. `move.py --apply` stages only the HEAD rewrite.
7. Recorded audit JSON reports go stale. `GE2021Masked/helper_audit.py` and `helper_bindings.py` read earlier reports and will see old keys until those reports are regenerated.
8. The design uses the 25-folder ceiling. The largest folders are `SourceAssembly` (44), `Instrument` (40) and `CallMemory` (40).
