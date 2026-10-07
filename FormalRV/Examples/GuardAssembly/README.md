# Automatic selector-boundary assembly

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`Certificate.lean` uses [SystemGuardAssembly.lean](../../Compile/System/Physical/SystemGuardAssembly.lean) to infer the read prefix,
its exact scoped event history, the original grouped parity predicate and the guarded
body. It exercises the actual R2 outputs in `GuardEmpty` and `GuardOverlap`, including
zero, one and overlapping selector payloads. The body is opaque to assembly: its own
local correctness contract is reused through `Plan.body_contract`.

The six local `.sysprog` files are **hand-scheduled variations** of the actual
`GuardEmpty/n` output, not new OCaml compilation results. They retain its QEC
selector and decode child. At the printed witness `n = 1`, the first listed selector
reads `c[0]` at 5200 ns; the second reads `c[1]` at 5000 ns. Their windows overlap.
The child must wait for the first selector even though that selector is printed first.

| Profile | Frame latency | Required overlapping classical capacity | Skipped finish | Taken finish | Peak |
|---|---:|---:|---:|---:|---:|
| `reordered_slow` | 1500 ns | 2 bits/us | 6700 ns | 8700 ns | 3 qubits |
| `reordered_fast` | 500 ns | 4 bits/us | 5700 ns | 7700 ns | 3 qubits |

Three physical measurements finish at 3000 ns; decoding their first two records
finishes at 5000 ns. The two one-bit selectors each reserve
`ceil(1000 / frame_latency_ns)` bits/us. The guarded child decodes the third record
for 2000 ns. There are no hidden ancilla or factory allocations in these examples.
Both machines declare all required parameters with units; their program budgets
are explicit. Each taken/skipped file has a canonical scheduled resource certificate.

`complete_program` proves successful physical execution for every input matrix and
record state. Every output's **printed-order** trace reifies to the exact raw operations;
an explicit indexed schedule preserves all named dependencies and admits the sorted
operations under the authored machine and 3-qubit/8700-ns budget. It does not identify
a reordered operation list with its original trace. The source predicate theorem and
the resource theorem are separate, checked parts of this result.

Negative checks cover a missing transfer, a captured loop selector, a one-nanosecond
early child, a longer machine frame latency, insufficient classical capacity and
non-read operations in the prefix. At `n = 2`, the first read also includes `c[1]`:
the reordered file then violates the canonical per-record order. Both Lean and the
independent VM reject that schedule. Giving both reads the same timestamp restores
admission, now requiring 3 bits/us (slow) or 6 bits/us (fast). Shared traffic is not
deduplicated.

Validation:

```sh
lake build FormalRV.Examples.GuardAssembly.Certificate
python -m unittest ftq_vm.test_guard_assembly
python -m unittest discover -s ftq_vm
```

The assembler is a checked local boundary reader, not a universal OCaml compiler
correctness theorem. Prefix loops are inspected at the supplied parameter point;
guarded bodies and gadget implementations are not expanded by this reader. It does
not infer arbitrary source invariants, prove globally optimal scheduling, or replace
the canonical machine, lifetime, protocol and SSA obligations.

## Check this example

The local [Certificate.lean](Certificate.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.GuardAssembly.Certificate
python -m unittest ftq_vm.test_guard_assembly
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
