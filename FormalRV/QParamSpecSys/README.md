# FormalRV/QParamSpecSys: resource specifications and certificates for `.sysprog`

The spec layer over `FormalRV/QParamSys`. A `.sysprog` file claims resources (qubits, time,
routes, decoder and factory services) against a declared machine. The modules here state those
claims, expand the program at an explicit parameter witness, and prove in the kernel that the
expanded trace is admitted: lifetimes, routing and record discipline, service reservations, call
memory. The certificate commands read the actual file; they do not supply missing parameters.

The directory is flat and large: about 500 modules. 18 are in the default build and about 100
in `lake build FormalRV.Targets.All`. The other 400 are built by name by the drivers listed
below, or by nothing. For current numbers run
`python scripts/codemap/codemap.py area FormalRV/QParamSpecSys`.

## Module families

Default build (core spec and checker):
- `Spec.lean`: what a `.sysprog` may claim, and the check that holds it to it.
- `Laws.lean`, `Bounds.lean`, `BoundsProofs.lean`, `OccupancyProofs.lean`: general laws for
  resolution, resource comparison, sorting and timing windows.
- `Schedule.lean`, `StructuredResources.lean`, `VerifiedResources.lean`, `HeaderTiming.lean`:
  schedules and their resource projections.
- `Lifetimes.lean`: the qubit lifetime ledger. `Protocol.lean`: routing and classical-record
  discipline on the same trace. `Materialize.lean`: exact expansion at one scalar witness.
- `MachineContract.lean`, `MachineUnits.lean`: machine declarations and service bounds.
- `AuthoredResourceSpec.lean`, `NamedResourceSpec.lean`, `ProgramResourceBounds.lean`.
- `ControlTests.lean`: synthetic controls for guards, signed rotations and static projections.

`Check.lean` defines `#sys_resource "path"`, which runs the `Spec` obligation on a file at
build time. No target imports it; `scripts/CheckSystemResources.ps1` builds it by name.

Certificate commands (`ResourceCertificateCommand`, `ResourceReflection`, `TextResourceAudit`,
`ParametricResourceSpec`, `Pool*`, `VMResources`, `NormalizedResourceCertificate`,
`StaticResourceContract`, `SpecificationInput`, `NamedOperandTemplate`): records and
reflection for certificates. The `sys_certify_*` commands that read a file and fill those
records are defined in `ResourceCertificateCommand.lean`, `DeclaredLowerBounds.lean` and
`DeclaredOperationLowerBounds.lean`. `ResourceCertificateCommand` is imported by most example
suites. See `VM_CERTIFICATES.md`.

Compositional admission (most of the directory, grouped by file-name prefix):
- `Call*`, `ClosedCall*`, `Parametric*`, `PrimitiveCall*`: gadget calls, call memory, frames.
- `Lifetime*`, `*Ownership*`, `Owned*`, `Borrowed*`: leases, lifetimes, borrowed ancillas.
- `*Service*`, `Factory*`, `ServiceSweep*`: decoder, factory and routing reservations.
- `Source*`, `PrimitiveSource*`: binding local proofs to the source traversal.
- `*Clock*`, `Protocol*`, `*Decode*`, `RecordChannel*`: clocks, decode protocol, records.
- `Closed*`, `Ready*`, `*Execution*`, `*SSA*`, `Register*`, `Identity*`: closed environments,
  ready ports, execution order, SSA of the trace, register offsets.

Guarded semantics and public interfaces (`Guarded*`, `System*`, `Public*`,
`ScopedInstrumentSchedule`): branch-sensitive execution of `SysProg` and the
`resource_interface` gadget contract. None are in either build target; consumers are under
`FormalRV/Examples` and `FormalRV/Compile`.

Tests and controls (`*Tests`, `*Controls`, `WitnessProofs`): leaf regression modules. Some are
built by drivers by name; some are named by nothing.

Notes: `CALLER_SCOPE_AUDIT.md`, `QUANTIFIED_FAMILIES.md`, `VM_CERTIFICATES.md` describe proof
paths, not a file map.

## Who builds the off-target modules

Drivers name modules by module name, and some by file path:
- `ftq_vm/audit*.py` (e.g. `ftq_vm/audit.py`, `ftq_vm/audit_compiled_maintenance.py`).
- `scripts/CheckSystemResources.ps1`, `scripts/CheckExampleSysSpecs.lean`,
  `.github/workflows/lean_action_ci.yml`.
- Per-example validators inside `FormalRV/Examples/*/`, e.g.
  `FormalRV/Examples/GE2021Const/proof_audit.py`.

A rename or move breaks these. Before changing a module, run
`python scripts/codemap/codemap.py dependents <path>` and `status <path>`, and search the
drivers above for the module name and the file path.

## Reusable entry points and where new code goes

Entry points: `Spec`, `Laws`, `Lifetimes`, `Protocol`, `Materialize`, `ParameterScope`,
`MachineContract`, `ResourceCertificateCommand`, `TextResourceAudit`, `ProgramResourceBounds`,
`CallMemory`, `SourceServices`, `ClockServices`, `DeclaredLowerBounds`.

- Extend an existing module of the right family before adding a file; tests and library code
  are mixed in this directory, so check consumers first.
- New `.sysprog` syntax or reader changes: `FormalRV/QParamSys` and `FormalRV/System/SysProg.lean`.
- Proofs about `.qec` to `.sysprog` passes: `FormalRV/Compile/SysPasses`.
- Files are read with `FormalRV.QParamSpec.Core.SourceLoad.loadProg`, which reads program
  stage folders (`docs/design/PROGRAM_STAGE_FOLDERS.md`).

Design: `docs/design/SYSTEM_LAYER_DESIGN.md`, `docs/design/SYSTEM_MODEL_ASSUMPTIONS.md`.
