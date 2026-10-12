# System resource certificates

A `.sysprog` contract states machine-dependent storage, time and service bounds.
This layer proves the corresponding claims for the parsed listing; it does not
supply missing workload parameters or prove the paper's hardware assumptions.

## A useful distinction

Two calls may each allocate two private qubits, use them briefly and release them
before return. A caller that reserves each call's private capacity for its whole
span can need four slots even when the expanded physical ledger peaks at two.
The certificate therefore distinguishes **physical allocation** from **call
reservation**. Likewise, the last gate's finish and the final call's return can
have different times.

Let $`A(t)`$ contain the reservations that have started but not yet finished
at time $`t`$. The service condition, for every time and service, is

```math
\sum_{i\in A(t)} r_{ij}\le C_j.
```

A resource upper certificate proves that a particular admitted schedule fits;
a lower-bound theorem must show unavoidable work or dependencies for every
admitted schedule. A printed lower-bound field alone is not that theorem.

See [the VM syscall guide](../../ftq_vm/README.md) for concrete examples and
independent executable checks. The VM report is not an input premise of the
Lean proof. Source text changes require fresh certificate elaboration, because
ordinary build caching does not automatically track every external program file.

<details>
<summary>Certificate layers, commands and module map</summary>

## Folders, lowest layer first

The table records the intended dependency layers. For current import relationships,
query the code map. New files go in a subject folder, never at the top level
(AGENTS.md). The subject layout is:
`QParamSpecSys/<Folder>/<File>.lean`. Namespaces did not change in the move, so a namespace can
differ from its module name (`FormalRV.QParamSpecSys.Lifetimes` is in `Execution/Lifetimes.lean`).

| # | Folder | What it holds | New code that goes here |
|---|---|---|---|
| 1 | `Core` | Counted resources of a parsed listing (`Spec`, `Laws`, `Bounds*`, `Schedule`), machine units, named resource clauses, ordering lemmas | Listing-level counts and laws that need no execution semantics |
| 2 | `Execution` | `Lifetimes` ledger and `Protocol` routing/record interpreter, frame and readiness rules | Facts about one interpreter run |
| 3 | `Machine` | `MachineContract`, rates, decoder/streaming/preparation batching, routing groups | Machine declarations, rate arithmetic, batch timing |
| 4 | `Materialize` | Expansion at one scalar witness, `ParameterScope`, bindings, indexed schedules | Source-to-operation-list expansion and lexical scope facts |
| 5 | `Certificate` | Strict certificate (`VerifiedResources`, `StructuredResources`, `HeaderTiming`), budgets, `ProgramResourceBounds`, `TextResourceAudit`, reflection | What the whole-file certificate checks |
| 6 | `Composition` | Sequencing, iteration, clock-shift and renaming transport of one certified execution | Generic composition before calls or services |
| 7 | `SSA` | Write uniqueness of protocol, whole-trace and cursor SSA; lifetime retirement | Identity-uniqueness proofs over traces |
| 8 | `Services` | Service profiles, reservations, sweeps, bandwidth | Service-axis accounting except lower bounds |
| 9 | `SourceChecks` | Whole-source completion and call ownership checks | Base completion/ownership checkers |
| 10 | `CallMemory` | Opaque call frames and private memory, borrowed ports, call-ID transport | Call-memory ledger rules without physical leases |
| 11 | `Decode` | Decoder jobs, syndrome records, decode-response bounds | Decoder timing and record-set closure |
| 12 | `SourceAssembly` | `SourceServices`, primitive and mixed source plans, loops, families | Default home for a new `Source*` or `Primitive*` rule |
| 13 | `CallLeases` | Opaque ledger connected to physical leases; call-memory reuse at later epochs | Call-memory rules that need leases or `SourceServices` |
| 14 | `CallExecution` | Physical execution of mixed caller/callee instructions, `CallPlanAssembly` | Canonical execution of a caller with opaque calls |
| 15 | `Parametric` | Per-invocation resource clauses, uniform call specifications | Per-call symbolic specification assembly |
| 16 | `Commands` | `ResourceCertificateCommand`, `VMResources` | A new `sys_certify_*` command or authored-text reader |
| 17 | `Tests` | Every `*Tests` and `*Controls` module | New regressions and controls |

Keep regression controls separate from reusable proof modules. A source or driver may name
a module explicitly even when it is absent from the default build; use the code map before
changing its path.

## What is built, and by whom

Default and explicit build targets cover different subsets. The following drivers select additional modules:
- `scripts/lean_checks/CheckExampleSysSpecs.lean` and
  `.github/workflows/lean_action_ci.yml` build named modules, mostly from `Tests`.

A rename or move breaks these drivers. Before changing a module, run
`python scripts/codemap/codemap.py dependents <path>` and `status <path>`, and search the drivers
above for the module name and the file path.

## Entry points and related places

Entry points: `Core/Spec`, `Core/Laws`, `Execution/Lifetimes`, `Execution/Protocol`,
`Materialize/Materialize`, `Materialize/ParameterScope`, `Machine/MachineContract`,
`Commands/ResourceCertificateCommand` (imported by most example suites),
`Certificate/TextResourceAudit`, `Certificate/ProgramResourceBounds`, `CallMemory/CallMemory`,
`SourceAssembly/SourceServices`.

- New `.sysprog` syntax or reader changes: `FormalRV/QParamSys` and `FormalRV/System/SysProg.lean`.
- Proofs about `.qec` to `.sysprog` passes: `FormalRV/Compile/SysPasses`.
- Notes at this root: `VM_CERTIFICATES.md`, `CALLER_SCOPE_AUDIT.md`, `QUANTIFIED_FAMILIES.md`
  describe proof paths, not a file map.

Per-folder purposes: the `QParamSpecSys/<Folder>` entries
in `docs/codemap/areas.json`. System design: `docs/design/SYSTEM_LAYER_DESIGN.md`,
`docs/design/SYSTEM_MODEL_ASSUMPTIONS.md`.

</details>
