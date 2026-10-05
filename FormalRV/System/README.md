# FormalRV/System: system IR, machine record and VM model

Lean definitions of the system layer below `.qec`. Two modules are the live definitions used by
the `.sysprog` toolchain: `SysProg.lean` (the system IR that `.sysprog` text denotes) and
`Machine.lean` (the machine record). The other modules are proofs and bridges written against
them: a space/time/ownership VM model, why the program must declare time, a Lean scheduler for
the older parametric QEC IR, and listings of PPM schedules.

All nine modules are in the default build (`FormalRV.lean` imports `PhysicalLowering`; the rest
are reached through it or through `FormalRV/QParamSys` and `FormalRV/QParamSpecSys`). For current
importers run `python scripts/codemap/codemap.py area FormalRV/System`.

## Files

- `SysProg.lean`: the parametric system IR: Clifford gates, system calls, routing, decode, and
  a start time on every operation (an `IdxExpr`), with a printer. `compiler/lib/sys_ast.ml`
  mirrors it and `FormalRV/QParamSys/Parser.lean` reads `.sysprog` text into it.
- `Machine.lean`: one machine record (geometry, clocks, syscall latencies, factory bank,
  classical services, code distance) and `MachineOK`. `compiler/lib/machine_decl.ml` cites it;
  `FormalRV/QParamSpecSys/Spec.lean` imports it.
- `VM.lean`: the VM core. An operation occupies named qubits over a half-open time interval; a
  qubit has at most one owner at a time. It knows nothing about gates or codes.
- `Schedule.lean`: why time is part of the syntax. `derived_sequential_time_is_vacuous` shows
  that a back-to-back schedule passes the ownership check whatever qubits it names, so a VM
  that derived its own times would check nothing.
- `Compile.lean`: `sched`, which schedules the older parametric QEC program (`QecProgS`,
  `FormalRV/QEC/Parametric`) into a `SysProg`, deriving each loop period from the body's span.
  Imported by `PhysicalLowering.lean`.
- `PhysicalLowering.lean`: syndrome extraction as physical system calls inside a parametric
  loop. Used by `scripts/emitters/EmitPhysExtraction.lean`.
- `PPMBridge.lean`: what the VM can and cannot see about a parallel-PPM layer (anticommuting
  products cannot have disjoint support).
- `PPMListing.lean`: turns a layered PPM schedule into a `SysProg` listing with a provenance
  header.
- `RecordBands.lean`: syndrome volume written into the listing (`SysOp.writes`/`reads`) rather
  than reconstructed from machine parameters.
- `VM_AUDIT.md`: a 2026-06-11 audit of an earlier layout of this directory. The modules it
  names are gone; read it as history only.

Scripts that name these modules: `scripts/checks/check_system_ledger.py`, `scripts/checks/system_ledger.tsv`,
`scripts/emitters/EmitPhysExtraction.lean`; Python VM code in `ftq_vm/backend`.
`scripts/emitters/EmitQECCompiled.lean` and `scripts/emitters/EmitAdderDeviceProgram.lean` import
`FormalRV.System.Compile.QECScheduleToSystem` and `FormalRV.System.Compile.SurgeryGadgetToSysCalls`,
which do not exist, so those two scripts do not build.

## Reusable entry points

- `System.SysProg`: the IR. Change it only together with `compiler/lib/sys_ast.ml` and
  `FormalRV/QParamSys/Parser.lean`.
- `System.Machine`: the machine record.
- `System.VM`, `System.Schedule`: occupancy and the declared-time argument.

## Where new code goes

This directory does not take new `.sysprog` work:
- reader and round-trip checks: `FormalRV/QParamSys`;
- resource specifications and certificates: `FormalRV/QParamSpecSys`;
- proofs about `.qec` to `.sysprog` passes: `FormalRV/Compile/SysPasses`;
- executable VMs: `ftq_vm/` (`ftq_vm/ocaml`, `ftq_vm/backend`).

## Layering rules

`scripts/checks/check_layering.py` rule R1: "No file under FormalRV/QEC/ may directly import
FormalRV.System.* (hardware/scheduling must not leak into the demand layer)."

`scripts/checks/check_closure.py`: the functional Cuccaro adder
(`FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Functional`) must not reach
`FormalRV.Resource.*` or `FormalRV.System.*` ("correctness must not depend on resource
counting").

`scripts/checks/check_layering.py` still allowlists `FormalRV.System.Core.Architecture` and
`FormalRV.System.Core.CodedLayout` as leaf IRs for `FormalRV/Resource`; neither module exists
now.

Design: `docs/design/SYSTEM_LAYER_DESIGN.md`, `docs/design/SYSTEM_MODEL_ASSUMPTIONS.md`,
`docs/design/QEC_TO_SYS_PASSES.md`, `docs/design/STREAMED_DECODE.md`.
