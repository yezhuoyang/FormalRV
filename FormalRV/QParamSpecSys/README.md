# QParamSpecSys: resource specifications and certificates for .sysprog

[FormalRV](../../README.md) · [Reader: QParamSys](../QParamSys/README.md) · [Previous: QParamSpecQEC](../QParamSpecQEC/README.md) · [Resource VM](../../ftq_vm/README.md) · [System design](../../docs/design/SYSTEM_LAYER_DESIGN.md)

A `.sysprog` listing states its machine and may claim its resources: a `resource` line and `spec`
blocks for the program, its factories and its gadgets. This folder is the specification logic of that
layer. It checks a listing's claims against what it counts ([Core/Spec](Core/Spec.lean)), and it proves
in Lean that a finite, witnessed listing fits its machine: storage, time, services and call boundaries,
through the commands `sys_certify_resources` and `sys_certify_scheduled_resources`. It does not supply
missing workload parameters and does not prove a paper's hardware assumptions. The OCaml resource VM
(`ftq_vm/ocaml`) checks the same listings independently; its report is not a premise of any proof here.

## Example

Two calls may each allocate two private qubits, use them briefly and release them before they return.
A caller that reserves each call's private capacity for the call's whole span can need four slots even
when the physical ledger peaks at two. A certificate therefore keeps physical allocation and call
reservation apart, and likewise the last gate's finish and the final call's return.

For services, let $`A(t)`$ be the reservations started and not yet finished at time $`t`$, $`r_{ij}`$ the
demand of reservation $`i`$ on service $`j`$ and $`C_j`$ the machine's capacity. A certificate proves, for
every time and service,

```math
\sum_{i \in A(t)} r_{ij} \;\le\; C_j .
```

[Examples/DeliveryPorts/Resources.lean](../Examples/DeliveryPorts/Resources.lean) certifies compiled T and
CCZ deliveries this way, one command per listing:

```
namespace TSerial
sys_certify_scheduled_resources from "FormalRV/Examples/DeliveryPorts/t_serial.sysprog"
end TSerial
```

The command reads the file, fills the certificate records and has the kernel check every admission
condition. The module's theorem `exact_resources` then states, with
`TextResourceAudit.ScheduledMatches TSerial.certificate 16 2000`, that the certified `t_serial` schedule
peaks at 16 qubits and completes at 2,000 ns.

An upper certificate shows that one admitted schedule fits. A lower bound must hold for every admitted
schedule, which [Core/BoundsProofs.lean](Core/BoundsProofs.lean) proves for the makespan bounds of
[Core/Bounds.lean](Core/Bounds.lean); a printed lower-bound field alone is not that theorem.

## Layout

Folders are listed lowest layer first. New files go in a subject folder, never at the top level. A
namespace can differ from the folder after the move into subject folders
(`FormalRV.QParamSpecSys.Lifetimes` is in `Execution/Lifetimes.lean`).

| Folder | What it holds | New code that goes here |
|---|---|---|
| `Core/` | The spec language over a parsed listing (`Spec`, with `Spec/Cost`, `Spec/Invariants`, `Spec/ResourceLine`, `Spec/Verdict`), schedule laws (`Laws`), makespan lower bounds (`Bounds`, `BoundsProofs`), the parallelism model (`Schedule`), machine units, named resource clauses, occupancy, pool embedding, stable sorting | Listing-level counts and laws that need no execution semantics |
| `Execution/` | The allocation ledger `Lifetimes` and the routing and record interpreter `Protocol`, with framing, interleaving and readiness rules | Facts about one interpreter run |
| `Machine/` | Machine declarations and service bounds (`MachineContract`), complete-round decoder batching, decoder input time, and machine times that grow with the code distance (`DistanceScaling`) | Machine declarations, rate arithmetic, batch timing |
| `Materialize/` | Expansion of system syntax at one scalar witness (`Materialize`), its determinism, parameter scope, indexed schedules, symbolic index equality, last use | Source-to-operation-list expansion and lexical scope facts |
| `Certificate/` | The strict certificate (`VerifiedResources`, `ScheduledResources`, `StructuredResources`, `HeaderTiming`), whole-program bounds (`ProgramResourceBounds`), exact observations of an admitted text (`TextResourceAudit`), authored and parametric resource specs, factory admission, pool realization, reflection | What the whole-file certificate checks |
| `Composition/` | Sequencing, renaming and relocation of one certified execution | Generic composition before calls or services |
| `SSA/` | Write uniqueness of protocol runs, whole traces and nested frames; retirement of released names | Identity-uniqueness proofs over traces |
| `Services/` | Whole-call service contracts, gadget service certificates and their composition, reservation admission, service sweeps against the all-times load, transport under renaming and relocation | Service accounting except lower bounds |
| `SourceChecks/` | Whole-source completion and ownership checks | Base completion and ownership checkers |
| `CallMemory/` | Opaque call frames and private memory, borrowed storage, local call contracts | Call-memory ledger rules without physical leases |
| `Decode/` | The input phase of an atomic decoder job (`SizedDecode`) | Decoder input and response timing |
| `SourceAssembly/` | `SourceServices` and the primitive and mixed source plans built from local contracts | The default home of a new `Source*` or `Primitive*` rule |
| `CallLeases/` | The opaque call ledger connected to physical leases; reuse of call-memory certificates | Call-memory rules that need leases or `SourceServices` |
| `CallExecution/` | Physical execution of mixed caller and callee instructions, lifetime selection, `CallPlanAssembly` | Canonical execution of a caller with opaque calls |
| `Parametric/` | Per-invocation resource clauses at opaque call boundaries and uniform call specifications | Per-call symbolic specification assembly |
| `Commands/` | `sys_certify_resources` and `sys_certify_scheduled_resources` (`ResourceCertificateCommand`), `VMResources`, and `sys_def_shared` (`SharedSource`) | A new certification command or authored-text reader |
| `Tests/` | Controls (`ControlTests`), machine-unit parser regressions, named-clause syntax controls | New regressions and controls |

[VM_CERTIFICATES.md](VM_CERTIFICATES.md) describes what `vm_certificate` bundles and the example
families it was checked on. Per-folder purposes are also in `docs/codemap/areas.json`; the machine
model's assumptions are in [SYSTEM_MODEL_ASSUMPTIONS.md](../../docs/design/SYSTEM_MODEL_ASSUMPTIONS.md).

## Entry points

- `specSysFileOK` in [Core/Spec/ResourceLine.lean](Core/Spec/ResourceLine.lean) and `verdictOf` in
  [Core/Spec/Verdict.lean](Core/Spec/Verdict.lean).
- `sys_certify_resources` and `sys_certify_scheduled_resources` in
  [Commands/ResourceCertificateCommand.lean](Commands/ResourceCertificateCommand.lean).
- `VMResources.Certificate` and `VMResources.ScheduledCertificate` in [Commands/VMResources.lean](Commands/VMResources.lean).
- The ledgers [Execution/Lifetimes.lean](Execution/Lifetimes.lean) and [Execution/Protocol.lean](Execution/Protocol.lean),
  and [Machine/MachineContract.lean](Machine/MachineContract.lean).
- `DistanceLaw.Holds` and `DistanceLaw.check` in [Machine/DistanceScaling.lean](Machine/DistanceScaling.lean),
  which every construction at a distance other than its paper's proves for its machines.

## Check

```
LEAN_NUM_THREADS=2 lake build FormalRV.QParamSpecSys.Tests.MachineUnitsTests FormalRV.QParamSpecSys.Certificate.AuthoredResourceSpec FormalRV.QParamSpecSys.Tests.NamedResourceSpecTests
lake env lean --run scripts/lean_checks/CheckExampleSysSpecs.lean
lake env lean FormalRV/QParamSpecSys/Core/Laws.lean
lake env lean FormalRV/QParamSpecSys/Core/BoundsProofs.lean
LEAN_NUM_THREADS=2 lake build FormalRV.Targets.Examples
```

The first four commands are the steps of `.github/workflows/lean_action_ci.yml` for this folder; the
last builds the example suites that use the certificate commands. A listing is not a Lean import, so a
module that reads one is re-checked after an edit with `lake env lean`, not `lake build`. Of the 114 modules here,
the default target builds 22, `FormalRV.Targets.All` builds most of the rest through the examples and
audits, and four are outside every target (`docs/codemap/outside_targets.txt`): the two `Tests` modules
above, which CI builds by name, `Materialize/IndexEquality` and `Materialize/LastUse`. Before moving or
renaming a module, run `python3 scripts/codemap/codemap.py dependents <path>`: scripts and CI name
modules by string.
