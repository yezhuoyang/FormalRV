# FormalRV/QParamSpecSys: resource specifications and certificates for `.sysprog`

The spec layer over `FormalRV/QParamSys`. A `.sysprog` file claims resources (qubits, time,
routes, decoder and factory services) against a declared machine. The modules here state those
claims, expand the program at an explicit parameter witness, and prove in the kernel that the
expanded trace is admitted: lifetimes, routing and record discipline, service reservations, call
memory. The certificate commands read the actual file; they do not supply missing parameters.
Files are read with `FormalRV.QParamSpec.Core.SourceLoad.loadProg`, which reads program stage
folders (`docs/design/PROGRAM_STAGE_FOLDERS.md`).

502 modules in 25 folders. For current numbers run
`python scripts/codemap/codemap.py area FormalRV/QParamSpecSys`.

## Folders, lowest layer first

A folder imports only folders above it in this table (lower layers). No two folders import each
other. New files go in a folder, never at the top level (AGENTS.md). Nesting is one level:
`QParamSpecSys/<Folder>/<File>.lean`. Namespaces did not change in the move, so a namespace can
differ from its module name (`FormalRV.QParamSpecSys.Lifetimes` is in `Execution/Lifetimes.lean`).

| # | Folder | Files | What it holds | New code that goes here |
|---|---|---|---|---|
| 1 | `Core` | 15 | Counted resources of a parsed listing (`Spec`, `Check`, `Laws`, `Bounds*`, `Schedule`), machine units, named resource clauses, ordering lemmas | Listing-level counts and laws that need no execution semantics |
| 2 | `Execution` | 18 | `Lifetimes` ledger and `Protocol` routing/record interpreter, frame and readiness rules | Facts about one interpreter run |
| 3 | `Machine` | 9 | `MachineContract`, rates, decoder/streaming/preparation batching, routing groups | Machine declarations, rate arithmetic, batch timing |
| 4 | `Materialize` | 23 | Expansion at one scalar witness, `ParameterScope`, bindings, indexed schedules | Source-to-operation-list expansion and lexical scope facts |
| 5 | `Certificate` | 20 | Strict certificate (`VerifiedResources`, `StructuredResources`, `HeaderTiming`), budgets, `ProgramResourceBounds`, `TextResourceAudit`, reflection | What the whole-file certificate checks |
| 6 | `Composition` | 9 | Sequencing, iteration, clock-shift and renaming transport of one certified execution | Generic composition before calls or services |
| 7 | `SSA` | 9 | Write uniqueness of protocol, whole-trace and cursor SSA; lifetime retirement | Identity-uniqueness proofs over traces |
| 8 | `Services` | 19 | Service profiles, reservations, sweeps, bandwidth, `ClockServices` | Service-axis accounting except lower bounds |
| 9 | `SourceChecks` | 9 | Whole-source completion and call ownership checks | Base completion/ownership checkers |
| 10 | `CallMemory` | 40 | Opaque call frames and private memory, borrowed ports, call-ID transport | Call-memory ledger rules without physical leases |
| 11 | `Relocation` | 9 | Register offsets and images, allocation history, borrowed ancilla placement | Register-frame relocation and its admission |
| 12 | `LowerBounds` | 14 | Service work, causal, footprint and qubit floors, machine sensitivity | Bounds valid for every admitted schedule |
| 13 | `Decode` | 8 | Decoder jobs, syndrome records, decode-response bounds | Decoder timing and record-set closure |
| 14 | `Normalization` | 18 | Operand/payload normalization and its execution bridges | Syntax-only rewrites that keep the semantics |
| 15 | `SourceAssembly` | 44 | `SourceServices`, primitive and mixed source plans, loops, families | Default home for a new `Source*` or `Primitive*` rule |
| 16 | `Instrument` | 40 | Branch-sensitive execution (`SystemInstrument*`), guards, scoped paths, record channels | Instrument semantics and guard facts |
| 17 | `CallLeases` | 21 | Opaque ledger connected to physical leases; call-memory reuse at later epochs | Call-memory rules that need leases or `SourceServices` |
| 18 | `CallContracts` | 30 | Local call contracts as reusable objects: registries, families, reindexing | Registering, specializing or reindexing a proved contract |
| 19 | `Closed` | 14 | Saved closed executions reused at other epochs, environments, repetitions | Reuse of a closed saved execution |
| 20 | `CallExecution` | 35 | Physical execution of mixed caller/callee instructions, `CallPlanAssembly` | Canonical execution of a caller with opaque calls |
| 21 | `Parametric` | 6 | Per-invocation resource clauses, uniform call specifications | Per-call symbolic specification assembly |
| 22 | `Commands` | 9 | `ResourceCertificateCommand`, `VMResources`, `DeclaredLowerBounds`, gadget readers | A new `sys_certify_*` command or authored-text reader |
| 23 | `Guarded` | 36 | Guarded call interfaces, boundary assembly, recursive registries | Guarded-call and recursive-registry rules |
| 24 | `Public` | 21 | Human-visible gadget interface: public protocol, routing, offset, decoder contracts | Public-interface rules; they add to the certificate, never replace it |
| 25 | `Tests` | 26 | Every `*Tests` and `*Controls` module | New regressions and controls |

Only `Tests` may import `Tests`. Current exceptions: `FormalRV.lean` imports
`Tests/ControlTests.lean`, and `FormalRV/Examples/CertificatePhases/{LeaseControl,StrategyChecks}.lean`
import test modules. A module that a command imports belongs below `Commands`. No script checks
the layer order yet (0 violations over 856 internal imports on 2026-10-04); check the table before
adding an import across folders.

## What is built, and by whom

18 modules are in the default build (`Core` 8, `Certificate` 5, `Execution` 2, and one each in
`Machine`, `Materialize`, `Tests`). `lake build FormalRV.Targets.All` reaches 101. The other
modules are built by name, on demand, or by nothing:
- `Core/Check.lean` defines `#sys_resource "path"`, which runs the `Spec` obligation on a file at
  build time. No target imports it; `scripts/drivers/CheckSystemResources.ps1` builds it by name.
- `scripts/drivers/CheckSystemResources.ps1`, `scripts/lean_checks/CheckExampleSysSpecs.lean` and
  `.github/workflows/lean_action_ci.yml` build named modules, mostly from `Tests`.
- The system resource audits `ftq_vm/audit*.py` (e.g. `python -m ftq_vm.audit --lean`) watch and
  build modules on demand. They find files through `ftq_vm/lean_modules.py`: `module_file` takes
  an old flat name (`FormalRV.QParamSpecSys.Spec`), `module_name` the area and a bare file name,
  and both search the folders for a unique match.
  Namespaces built from a bare name (`'FormalRV.QParamSpecSys.' + name`) must not go through it.
- Per-example validators in `FormalRV/Examples/*/`, e.g. `FormalRV/Examples/GE2021Const/proof_audit.py`.
- Consumers of `Guarded`, `Instrument` and `Public` are under `FormalRV/Examples` and `FormalRV/Compile`.

A rename or move breaks these drivers. Before changing a module, run
`python scripts/codemap/codemap.py dependents <path>` and `status <path>`, and search the drivers
above for the module name and the file path.

## Entry points and related places

Entry points: `Core/Spec`, `Core/Laws`, `Execution/Lifetimes`, `Execution/Protocol`,
`Materialize/Materialize`, `Materialize/ParameterScope`, `Machine/MachineContract`,
`Commands/ResourceCertificateCommand` (imported by most example suites),
`Certificate/TextResourceAudit`, `Certificate/ProgramResourceBounds`, `CallMemory/CallMemory`,
`SourceAssembly/SourceServices`, `Services/ClockServices`, `Commands/DeclaredLowerBounds`.

- New `.sysprog` syntax or reader changes: `FormalRV/QParamSys` and `FormalRV/System/SysProg.lean`.
- Proofs about `.qec` to `.sysprog` passes: `FormalRV/Compile/SysPasses`.
- Notes at this root: `VM_CERTIFICATES.md`, `CALLER_SCOPE_AUDIT.md`, `QUANTIFIED_FAMILIES.md`
  describe proof paths, not a file map.

Folder design and the move: `docs/codemap/moves/QPARAMSPECSYS.md` (old-to-new paths in
`docs/codemap/moves/qparamspecsys.tsv`). Per-folder purposes: the `QParamSpecSys/<Folder>` entries
in `docs/codemap/areas.json`. System design: `docs/design/SYSTEM_LAYER_DESIGN.md`,
`docs/design/SYSTEM_MODEL_ASSUMPTIONS.md`.
