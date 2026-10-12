# Bounded source allocation capabilities

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The compiler previously resolved a physical QEC band using only its lower endpoint. The saved
`oversized_legacy.qec` allocates `[0,1)` and `[10,11)`, then prepares `[0,2)`. Its old system output
prepares physical qubits 0 and 1: physical qubit 1 belongs to the *other* source allocation.
The resource VM correctly accepts that physical trace. Resource readiness does not establish
source allocation ownership. This is an intentionally invalid source fixture, not a supported
program emitted by the fixed compiler.

No quantum-output difference is claimed after both
ancillas have been discarded; the demonstrated defect is source ownership during preparation.

The corrected compiler records physical extents, tied to their allocated bases. Preparation and
canonical surgery must stay within the matching allocation. Symbolic widths must normalize to
identical expressions, or be literal counts with a proved ordering. Unresolved inequalities are
refused. Loop contexts clear these capabilities; guard joins retain only unchanged entry/exit
capabilities. Canonical surgery additionally requires one carrier, two checks per code round,
and exactly the matching number of output records. Obsolete unnamed QEC request/release nodes
now produce explicit errors instead of an unnamed route or a skipped statement.

## Machine-sensitive examples

All three corrected inputs prepare only the first one-qubit allocation. Each output includes a
complete machine specification and an independently authored, exact program resource bound.

| Example | Ancilla bandwidth | H duration | Concrete time | Peak qubits |
| --- | --- | --- | --- | --- |
| parallel | 2 qubits/us | 100 ns | 1100 ns | 2 |
| prepare_limited | 1 qubit/us | 100 ns | 2000 ns | 2 |
| slow_gate | 2 qubits/us | 700 ns | 1700 ns | 2 |

Preparation takes 1000 ns. At bandwidth 2, both requests overlap; the single H follows the first
request. At bandwidth 1, the second request overlaps that H but cannot overlap the first request.
All allocations have explicit last-use releases, and historical names are distinct.

## Evidence and reproduction

- [AllocationExtent.lean](../../Compile/System/Protocol/AllocationExtent.lean): universal local count/containment/disjointness/refusal rules.
- `Source.lean`: exported actual compiler inputs.
- `compiler/test/allocation_extents.ml`: 15 compiler controls, including short/long surgery bands,
  stale physical bases, symbolic uncertainty and conditional ownership.
- `ftq_vm/ocaml/test/cases/allocation_extents.cases`: independent executions and capacity/latency mutations.

Run the compiler fixture with `--export FormalRV/Examples/AllocationExtents` and the machine
input `FormalRV/Examples/PhysicalRanges/fast.sysprog` (paths relative to the repository root;
when running from `compiler`, prefix both paths with `../`). Its test executable requires the
flag plus both paths. `--export-old` is historical and must fail under the corrected compiler.
Run
`dune runtest --root ftq_vm/ocaml`.

This closes the demonstrated physical-band escape and descriptor-width omissions. It does not
prove the complete OCaml compiler refines these rules for every source, establish encoded Y+
preparation semantics, prove universal SSA generation, or admit guarded resource execution.
## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
