# Whole-program frame traversal

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

[SystemTraversal.lean](../../Compile/System/Protocol/SystemTraversal.lean) lifts a local instruction transformation through the existing
`Materialize` implementation. It covers every system syntax branch, including loops and nested
calls with lexical argument scopes, active-call stacks, fuel, and declaration validation.
The result is an equality of executable `Option` results, so failed expansion remains failure.
Guards remain refused by resource materialization; this theorem does not admit guarded resources.

The local transformation must preserve expression closure and commute with instruction
instantiation. [FrameTraversal.lean](../../Compile/System/Physical/FrameTraversal.lean) discharges both obligations for an outer frame
resolved in the caller before entering nested scopes. It preserves inclusive ranges, Pauli
annotations, allocation/release/workspace/consumption identities and classical bands. Declared
address extents are shifted with their registers; a generic theorem transports bounds for all
four declaration fields. Names and physical occupancy remain separate quantities.

This constructs all operation images for an arbitrary successful structured source. The existing
identity-transport framework supplies memory execution, protocol and service transport, and
historical SSA preservation. The whole-memory and SSA corollaries require the source proof,
not a newly executed target ledger or a per-occurrence image proof. The theorem applies to any
loop count and nesting accepted by the materializer, without a separate proof per expanded node.
It is still possible that computing a concrete materialization or certificate is expensive.

## Actual files and independent audit

The inputs are the actual compiler-produced `PublicCalls` examples. The Lean transformation moves
all ancilla addresses by 7 and both public record registers by 11, across the complete gadget table.
The exporter preserves the machine and resource specifications and updates declaration bounds.
All three resulting parsed files are definitionally equal to the transformed input files;
`Resources.lean` checks these equalities and their canonical resource certificates.

| Machine | Completion | Peak qubits | Reserved peak qubits |
|---|---|---|---|
| parallel | 4000 ns | 4 | 4 |
| decoder_limited | 8000 ns | 2 | 2 |
| slow_decoder | 5000 ns | 4 | 4 |

The independent VM compares all 28 expanded operations per case: opcode, start, duration,
operands, workspace, reads and writes. Every address moves exactly once. It also compares the
machine, call contracts, returned ancillas, peak occupancy, and every actual/reserved service
axis against the original execution. A control leaving the old declaration bounds in place
fails `REGISTER_BOUNDS`. `VM_AUDIT.json` binds the observations to hashes of both input and output.

`Controls.lean` checks a real binder-capture distinction: resolving the outer `i = 13` before a
loop binds `i = 2` yields address 15; injecting the unresolved frame expression yields address 4.
It also checks that guards and exhausted fuel remain refused.

## Lower and upper bounds

[FrameTraversalBounds.lean](../../Compile/System/Physical/FrameTraversalBounds.lean) reuses `ProgramResourceBounds` to preserve mandatory work
on every service axis. Its lower-bound theorem quantifies over independently certified candidate
schedules of the relocated instructions, without assuming the original timestamps.

`Bounds.lean` first relates the actual exported trace to the transformed source trace. It then
proves that preparing eight qubits requires `8000 ≤ ancilla_bandwidth × completion_ns`, with
bandwidth in qubits/us. At 4 qubits/us, every admitted schedule needs at least 2000 ns. The emitted
parallel example completes in 4000 ns. This establishes a non-tight interval, not optimality.

## Scope

This is a universal structural rule for a resolved uniform outer frame applied to a complete
system gadget table. It is not universal correctness of OCaml QEC lowering, arbitrary merging
of internal namespaces, or implicit public-call conventions. Independent relocation of overlapping
borrowed inputs remains invalid. Initial memory and classical state must follow the same identity
mapping; merely enlarging an input-data declaration does not prove unchanged physical occupancy.
Quantum channel correctness and runtime guard service accounting require their own proofs.

Reproduce from the repository root:

```sh
lake build FormalRV.Examples.FrameTraversal.Inputs
lake env lean --run scripts/emitters/export_frame_traversal.lean
lake build FormalRV.Examples.FrameTraversal.Bounds
python -m unittest ftq_vm.test_frame_traversal
python scripts/vm_audits/audit_frame_traversal.py FormalRV/Examples/FrameTraversal/VM_AUDIT.json
```

The final VM suite passes 321 tests. Build and audit logs are under
`compiler/_scratch/resource-review/frame-traversal-*`.

## Check this example

The local [Resources.lean](Resources.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.FrameTraversal.Resources
python -m unittest ftq_vm.test_frame_traversal
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
