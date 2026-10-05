# DJ system specifications

The declarations are directly in **DJ.sysprog**, immediately after the `resource` line:

**DJ.machine** is the matching, required input to the compiler. Lowering reads it before
emitting instructions; the `.sysprog` machine block records those inputs for verification.
The recursive example checker rejects disagreement between this input and the artifact.

- `machine { ... }`: 9,739 physical qubits, one factory job, one parallel gate, five decoders,
  64 bits/µs classical bandwidth and 16 qubits/µs routing bandwidth.
- A factory specification: nine output qubits and 819 workspace qubits, with explicit assumed
  internal service reservations. The footprint matches the existing 91-tile, distance-3 header.
- A program specification: a **target** of at most 9,739 live physical qubits and one second.
- A named specification for **each of the 14 gadgets**. `surfaceRound` has a 10-qubit,
  15,700-ns budget; the others initially have 9,739-qubit / 100-ms admission targets.
- An explicit small parameter point: `theta=0, phaseNum=0, phaseDen=1, n=2, a=1`.

This existing artifact uses the compiler's **test timing profile**: gate1q 25 ns, gate2q 50 ns,
measurement 550 ns, reset 250 ns, routing 1,000 ns, decode 10,000 ns, magic 135,000 ns and
frame update 25 ns. Those values are now printed in the machine block and checked against
the schedule header. There is no independent QEC-cycle input. Attaching the much slower reference
machine timings would invalidate this schedule; those require recompilation and rescheduling.
Capacities, bandwidth and factory internal reservations are provisional assumptions.

`SystemSpec.lean` uses QParamSys to read this exact file and QParamSpecSys to read its
declarations. It checks machine/header agreement, the parameter point, factory assumptions,
and budget coverage for every actual gadget name. It proves the actual `surfaceRound` at
`dbase=abase=cbase=0` peaks at ten physical qubits, finishes within 15,700 ns, fits every
machine service limit, and returns all its check ancillas while retaining nine data qubits.

That gadget returns **eight pending syndrome bits**. Its caller must decode them; the proof
explicitly establishes that its protocol state is not closed. This is a composable gadget
postcondition, not permission to omit the decoding syscall from the complete computation.

The whole DJ program and the other thirteen gadget budgets are **declared obligations, not
proved resource bounds**. Guarded operations, unresolved compiler operands and full call/frame
admission still need work. Factory encoding/fidelity also remains an implementation assumption.
No old reporting walk is used to label the complete DJ program certified.

The compiler preserves authored `machine { ... }`, named `spec name:` resource blocks and `witness` lines
when lowering. It may collect the named specification blocks near the top of the file; their
names preserve their association with gadgets. For example:

```text
spec surfaceRoundLogicalAncilla:
  resource { qubits: 9739 total, runtime: 100000000 ns }
```

`qubits` bounds maximum live physical qubits; `runtime` bounds total completion time. Both
carry explicit units. Instruction bodies and timestamps were
not changed to add these declarations.

Recheck from the repository root with `powershell -File scripts/drivers/CheckDJSystemSpec.ps1`.
