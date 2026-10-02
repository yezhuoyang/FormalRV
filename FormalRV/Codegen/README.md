# FormalRV/Codegen — verified emitters: proved circuits → runnable OpenQASM / device-program text

## Purpose

The **code-emission layer**: it renders the repo's verified circuit IRs into textual artifacts
(OpenQASM 2.0, the `DEVICE-PROGRAM 1.0` schedule syntax) that an *independent* tool
(Qiskit, or the Python FTQ-VM) re-checks. Each emitter carries a **faithfulness theorem** — the
emitted program's semantics equals the verified IR's — so the rendered text is not a new,
unverified object but a machine-checked translation of the proved circuit. Rendering (ops → text)
is then a syntactic serialization on top of that proved op-level action.

## Canonical entry points

Read the faithfulness theorems first — they are the whole point of the layer:

- `FormalRV.Codegen.emitOps_applyNat` and `FormalRV.Codegen.emitCliffT_acts_on_basis` —
  [GateQasm.lean](GateQasm.lean): the `Gate`-IR OpenQASM emitter is faithful at both the native
  (`x`/`cx`/`ccx`) Boolean level and the Clifford+T unitary level (the `CCX` lowering reuses the
  repo's proven 7-T `gate_ccx_acts_on_basis`).
- `FormalRV.Codegen.emitEOps_applyNat` — [EGateQasm.lean](EGateQasm.lean): same contract for the
  measurement-augmented `EGate` IR (`mz` → `measure; reset`).
- `FormalRV.Codegen.uprogMat_emitUComOps` (+ `_toUCom`) — [UComQasm.lean](UComQasm.lean): faithful
  emitter for the full `BaseUCom` unitary IR (rotations/QFT/QPE), `progMat = uc_eval`.
- `FormalRV.Codegen.SysCallEmit.emitSchedule` — [SysCallEmit.lean](SysCallEmit.lean) with its
  parser [DeviceProgramParse.lean](DeviceProgramParse.lean): the `DEVICE-PROGRAM` serializer +
  Lean-side reader that closes the Lean ↔ FTQ-VM interop loop (round-trip `parse (emit s) = s`).

Proof status: the individual file headers state what is PROVEN/kernel-clean (there is no
`#verify_clean` marker in this folder); defer to those headers and to `../Codegen.lean` for the
build-membership boundary. The `Codegen` umbrella imports only the *library* modules — the
`#eval`-driven demos are deliberately excluded.

## Map

Library (in the umbrella build):
- **GateQasm.lean** — `Gate`-IR → OpenQASM 2.0, native + Clifford+T, proved.
- **EGateQasm.lean** — measurement-augmented `EGate` IR emitter, proved.
- **UComQasm.lean** — full `BaseUCom` unitary IR emitter (rotations), proved.
- **QASMEmit.lean** — uniform `Gadget` wrapper (`emitQASM`/`toQASM`) + exact resource readouts.
- **SysCallEmit.lean** — `Schedule` → `DEVICE-PROGRAM 1.0` text (gates + system calls).
- **DeviceProgramParse.lean** — parser + backend-JSON reader; reconstructs the invariant bundle.

Demos (NOT in the build; run with `lake env lean <file>`):
- **GateQasmDemo.lean**, **WindowedEmitDemo.lean**, **SysCallEmitDemo.lean** — write/print worked
  examples (windowed multiplier, Babbush QROM, magic-state schedules).

External re-checkers (Python, run on demand):
- **verify_emitted_qrom.py**, **verify_qasm.py**, **demo_modmult.py** — Qiskit re-checks of the
  emitted QASM.

## Naming

Load-bearing tokens (`Real`/`Faithful`/`Measured`/`Weld`/…) are defined in the repo-root
[`GLOSSARY.md`](../../docs/reference/GLOSSARY.md). Folder convention: library declarations live in the flat
namespace `FormalRV.Codegen`; the device-program serializer/parser use
`FormalRV.Codegen.SysCallEmit` / `FormalRV.Codegen.DeviceProgramParse`.

## Related

- **`../System/`** — the `SysCall`/`Schedule` IR and the `ScheduleInvariantsExplicit` checkers the
  device-program bundle re-verifies.
- **`../Arithmetic/`**, **`../Shor/`** — the `Gate`/`EGate`/`BaseUCom` circuits and their resource
  theorems that feed the emitters (e.g. the windowed multiplier and Babbush QROM).
