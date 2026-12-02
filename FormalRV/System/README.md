# System: the .sysprog syntax, the machine record and the older Lean system layer

[FormalRV](../../README.md) · [Reader: QParamSys](../QParamSys/README.md) · [Specifications: QParamSpecSys](../QParamSpecSys/README.md) · [Resource VM](../../ftq_vm/README.md) · [System design](../../docs/design/SYSTEM_LAYER_DESIGN.md)

This is the older Lean system layer. Two of its modules are still the definitions the current pipeline
uses: [SysProg.lean](SysProg.lean), the syntax of a `.sysprog` listing that
[QParamSys](../QParamSys/README.md) reads into and that `compiler/lib/syntax/sys_ast.ml` mirrors, and
[Machine.lean](Machine.lean), one machine record with presets. The other modules come from before the
staged `.qec` → `.sysprog` compiler and the OCaml resource VM: a scheduler from the legacy `QecProgS`
programs of [QEC/Parametric](../QEC/README.md), an ownership model of the VM, and the arguments that a
listing must declare its times. The checks of current listings are the OCaml VM (`ftq_vm/ocaml`), the
certificates of [QParamSpecSys](../QParamSpecSys/README.md) and the checker proofs in
[Compile/SysPasses](../Compile/SysPasses/). New proofs and checks go there; this folder changes only
with the `.sysprog` syntax or the machine record.

## Example

The Lean ownership model in [VM.lean](VM.lean) sees an operation only as the qubits it occupies over a
half-open time interval, `Occ` (qubits, start, duration), and accepts a trace when no qubit has two
owners at once:

```
theorem rejects_simultaneous_use :
    traceOK [⟨[0, 1], 0, 5⟩, ⟨[0, 2], 3, 5⟩] = false := by decide

theorem accepts_sequential_reuse :
    traceOK [⟨[0, 1], 0, 3⟩, ⟨[0, 2], 3, 5⟩] = true := by decide
```

Both traces use qubit 0 twice. The first holds it on $`[0,5)`$ and $`[3,8)`$, which overlap; the second on
$`[0,3)`$ and $`[3,8)`$, which do not. [Schedule.lean](Schedule.lean) shows why the program, not the VM,
must fix these start times: laying operations back to back would make every trace pass
(`derived_sequential_time_is_vacuous`).

## Layout

| File | What it holds |
|---|---|
| [SysProg.lean](SysProg.lean) | The timed parametric syntax: operations `SysOp` with kinds `SysOpKind` (one- and two-qubit gates, `measure`, `request_ancilla`, `release_ancilla`, `route`, `ppm_rotate`, `request_magic`, `decode_syndrome`, `pauli_frame_update`, `idle_extract`), sites, record bands, times with units, the program `SysProg`, its printer `SysProg.prettyLines` and code-agnostic resource walks (`progSyscalls`, `physicalQubits`). |
| [Machine.lean](Machine.lean) | `Machine` and `MachineOK`, its device, hardware, system-call and factory projections (`projections_agree`), and the presets `ge2021_d27`, `surface_d3` and `surface_d3_bank`. |
| [VM.lean](VM.lean) | The ownership model: `Occ`, `traceOK`, the board check `admits`, and `loop_safe_of_body_safe` for loops of any trip count. |
| [Schedule.lean](Schedule.lean) | Parametric schedules, the period obligation `bodyFitsPeriod` and `body_fits_no_cross_trip_conflict`. |
| [Compile.lean](Compile.lean) | Legacy: the scheduler `sched` from `QecProgS` to `SysProg`, with `sched_draws`, `sched_matches_compiled` and `sched_period_dominates`. |
| [PhysicalLowering.lean](PhysicalLowering.lean) | Legacy: syndrome extraction as physical system calls in a parametric loop (`extractionLoop`), pinned on the distance-3 surface code. |
| [PPMBridge.lean](PPMBridge.lean) | What the VM can and cannot check about a layer of Pauli-product measurements: it refuses every layer the PPM compatibility check refuses (`vm_refuses_what_ppmCompat_refuses`), but cannot tell commuting from anticommuting products on the same wires (`good_and_bad_emit_the_same_trace`). Used by the Textbook audit. |

## Entry points

- `SysProg`, `SysOp`, `SysOpKind` in [SysProg.lean](SysProg.lean).
- `Machine`, `MachineOK`, `surface_d3` in [Machine.lean](Machine.lean).
- `traceOK` and `admits` in [VM.lean](VM.lean).

## Check

```
LEAN_NUM_THREADS=2 lake build FormalRV.System.PhysicalLowering FormalRV.System.Machine
LEAN_NUM_THREADS=2 lake build FormalRV.Targets.Textbook
```

The first command builds every module here except `PPMBridge`, which the second builds through the
Textbook audit.
