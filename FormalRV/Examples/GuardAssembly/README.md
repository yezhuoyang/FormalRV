# Automatic selector-boundary assembly

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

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
are explicit.

Negative checks cover a missing transfer, a captured loop selector, a one-nanosecond
early child, a longer machine frame latency, insufficient classical capacity and
non-read operations in the prefix. At `n = 2`, the first read also includes `c[1]`:
the reordered file then violates the canonical per-record order. The
independent VM rejects that schedule. Giving both reads the same timestamp restores
admission, now requiring 3 bits/us (slow) or 6 bits/us (fast). Shared traffic is not
deduplicated.

Validation:

```sh
python3 -m unittest ftq_vm.test_guard_assembly
python3 -m unittest discover -s ftq_vm
```

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
python3 -m unittest ftq_vm.test_guard_assembly
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
