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

`Resources.admitted_target_spills` checks this distinction in Lean using both actual source text
and the complete legacy resource certificate. No quantum-output difference is claimed after both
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

`Bounds.preparation_work_floor` proves, for every independently admitted schedule of the same
instructions, `2000 <= ancilla_bandwidth * completion_ns`. Thus the 2000 ns schedule is optimal
on the bandwidth-1 machine. This lower bound does not fix candidate timestamps or order.
The bandwidth-2 work floor is 1000 ns and need not equal its 1100 ns concrete upper bound.

## Evidence and reproduction

- [AllocationExtent.lean](../../Compile/System/Protocol/AllocationExtent.lean): universal local count/containment/disjointness/refusal rules.
- `Source.lean`: exported actual compiler inputs, checked against the QEC text in `Resources`.
- `Resources.lean`: four complete resource certificates, including the intentional legacy control.
- `Bounds.lean`: mandatory-work bound and constrained-machine optimality.
- `compiler/test/allocation_extents.ml`: 15 compiler controls, including short/long surgery bands,
  stale physical bases, symbolic uncertainty and conditional ownership.
- `ftq_vm/test_allocation_extents.py`: independent executions and capacity/latency mutations.
- `VM_AUDIT.json`: hashed QEC/system artifacts with actual VM results.

Run the compiler fixture with `--export FormalRV/Examples/AllocationExtents` and the machine
input `FormalRV/Examples/PhysicalRanges/fast.sysprog` (paths relative to the repository root;
when running from `compiler`, prefix both paths with `../`). Its test executable requires the
flag plus both paths. `--export-old` is historical and must fail under the corrected compiler.
Build `FormalRV.Examples.AllocationExtents.Bounds` with Lake. Run
`python -m unittest ftq_vm.test_allocation_extents`, then
`python scripts/vm_audits/audit_allocation_extents.py FormalRV/Examples/AllocationExtents/VM_AUDIT.json`.

This closes the demonstrated physical-band escape and descriptor-width omissions. It does not
prove the complete OCaml compiler refines these rules for every source, establish encoded Y+
preparation semantics, prove universal SSA generation, or admit guarded resource execution.
The comparison theorem applies to checked normalized expressions; the entire OCaml arithmetic
normalizer is not asserted equivalent to Lean's smaller artifact normalizer.

## Check this example

The local [Resources.lean](Resources.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.AllocationExtents.Resources
python -m unittest ftq_vm.test_allocation_extents
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
