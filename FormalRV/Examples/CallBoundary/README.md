# Gadget entry and return coherence

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These text examples exercise the canonical resource certificates and the independent `ftq_vm`.
Each file contains a machine specification with explicit units, a factory specification, a complete
gadget resource specification, and a program resource specification.

| Example | Two concurrent calls | Physical/ reserved peak | Final time |
| --- | --- | --- | --- |
| `ancilla_outputs` | Each prepares and returns one ancilla | 4 qubits | 1,100 ns |
| `magic_outputs` | Each produces one magic state and releases its two workspace qubits | 8 qubits | 6,100 ns |

Both programs start with two data qubits. In the first, each call adds one ancilla for 1,000 ns.
The caller then applies two concurrent 100 ns gates to the returned outputs and releases them.
In the second, each call first prepares its output for 1,000 ns, then occupies one factory and
two additional workspace qubits for 5,000 ns. Both factories release workspace at 6,000 ns.
The caller's two output gates finish at 6,100 ns, when it releases the outputs. Historical peak
remains eight even though only four qubits are live at gadget return and two remain at program end.
These are concrete schedule observations and upper certificates, not new universal lower bounds.

`Proofs.lean` reads the actual text files. It constructs both entries with the general
`CallBoundaryCoherence.enter_preserves` rule, obtaining actual borrowed views and canonical locks.
For returns, it uses each gadget's canonical local certificate and an actual source prefix to
establish the physical snapshot. It tests returning either the first or last active frame, each
with a nonempty output, using `leave_coherent`. The remaining gadget keeps its actual borrowed
view and private ownership. The return changes ownership without allocating or duplicating output
qubits. This suite checks boundary composition; the separate CallReadiness example constructs a
sequence of internal snapshot updates. A general combined nested trace remains a further obligation.

Run from the repository root:

```powershell
python -m ftq_vm.audit_boundary --lean --report compiler/_scratch/resource-review/BOUNDARY_AUDIT.json
```

This supplements the existing suite auditor, using the same source/hand/VM comparison and fresh
Lean elaboration. It also requires all four general boundary rules and all authored boundary checks,
hashes the local Lean import closure, and runs the full Python regression suites. Negative VM tests
reject early output use, overlapping borrowed inputs, missing workspace release, and a seven-qubit
machine for the eight-qubit magic example.


Validated checkpoint: `BOUNDARY_AUDIT.json` and `BOUNDARY_VALIDATION.json` pass, including all
38 boundary example declarations and four general boundary rules. Together with the reconciled
existing suites, the checkpoint covers 89 text examples, 1,030 checked example declarations,
and 109 Python tests. The compiler is unchanged in this supplement.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.CallBoundary.Proofs
python -m unittest ftq_vm.test_call_boundary
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
