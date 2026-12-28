# GuardedNamedPorts: data ports borrowed by a call that may skip its gates

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

Two calls that may each skip their gate still pay for them: the budgets, spans and service rates of a call are reserved
for its whole interval, on every path. The listings are written by hand and are not compiled from a `.qec` program.

`fast.sysprog` measures `data[0]`, decodes the record, and calls `batch(1,0,2)` beside an independent gate:

```
gadget batch[data: 4, ancilla: 0, c: 1, syndrome: 0](q,base,n) spans 1000*n ns:
  for 0 <= j < n every 1000 ns:
    @0 ns  call optional(q+j,base)
gadget optional[data: 4, ancilla: 0, c: 1, syndrome: 0](q,base) spans 1000 ns:
  @0 ns  c[base] -> pauli_frame_update
  when c[base]:
    @250 ns  H  data[q]
program[data: 4, ancilla: 0, c: 1, syndrome: 0]:
  @0 ns  measure  basis=Z  data[0]  -> c[0]
  @300 ns  c[0] -> decode_syndrome  rounds=1
  @2300 ns  H  data[3]
  @2300 ns  call batch(1,0,2)
```

So `batch` calls `optional(1,0)` and then `optional(2,0)`. The program parameter `n` is 0; inside `batch`, `n` is the
argument 2. The two guards give four syntactic paths.

| Listings | What differs |
|---|---|
| `fast.sysprog`, `slow.sysprog` | Two machines |
| `scoped_fast.sysprog`, `scoped_slow.sysprog` | The call is in a loop with one trip, `i=3`, as `batch(i-2,0,i-1)` |
| `epoch_fast.sysprog`, `epoch_slow.sysprog` | The whole program starts 137 ns or 10,003 ns later |

## Resources

| Quantity | `fast` | `slow` |
|---|---:|---:|
| `H` | 125 ns | 275 ns |
| Measurement | 300 ns | 1,100 ns |
| Decoder | 2,000 ns | 7,000 ns |
| Selector read (1 bit) | 250 ns | 800 ns |
| Classical bandwidth, `ceil(1000/read)` | 4 bits/us | 2 bits/us |
| Span of `optional` | 1,000 ns | 1,600 ns |
| Start of `batch` | 2,300 ns | 8,100 ns |
| Latest finish of a gate | 3,675 ns | 10,775 ns |
| End of the reservation of `batch`, the written upper bound | 4,300 ns | 11,300 ns |
| Written lower bound | 2,000 ns | 7,000 ns |
| Physical qubits | 4 | 4 |

For `fast`: 300 + 2,000 = 2,300 ns, then two spans of 1,000 ns give 4,300 ns. The last possible gate is in the second
call, 2,300 + 1,000 + 250 + 125 = 3,675 ns.

| Listing | Latest finish of a gate | Upper bound | Lower bound | Qubits |
|---|---:|---:|---:|---:|
| `scoped_fast` | 3,675 ns | 4,300 ns | 2,000 ns | 4 |
| `scoped_slow` | 10,775 ns | 11,300 ns | 7,000 ns | 4 |
| `epoch_fast` | 3,812 ns | 4,437 ns | 2,000 ns | 4 |
| `epoch_slow` | 20,778 ns | 21,303 ns | 7,000 ns | 4 |

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
python3 -m ftq_vm.guard_paths FormalRV/Examples/GuardedNamedPorts/fast.sysprog
python3 -m ftq_vm.guard_paths FormalRV/Examples/GuardedNamedPorts/slow.sysprog
```

The resource VM validates the six listings; its times are the upper bounds of the tables. The last two commands run the
path analysis of the Python VM, which prints the latest finish over the four paths (`maximum_path_time_ns`) and a lower
bound from the dependencies, 2,300 and 8,100 ns.

The changed listings are in `ftq_vm/ocaml/test/cases/`:

| Change | Verdict | Cases |
|---|---|---|
| Qubit budget of `batch` too small | `GADGET_BUDGET` | `guarded_named_ports` |
| Gate slots, classical bandwidth or decoders too small | `CAPACITY_NOT_ADMITTED` | `guarded_named_ports` |
| Contract of `optional` that names the caller's loop variable | `UNBOUND_PARAMETER` | `guarded_named_ports` |
| Two overlapping calls of `optional` on one port | `LOOP_BORROW_OVERLAP` | `guarded_hierarchy` |
| Service rate of `optional` above that of `batch`, also when the gate is skipped | `GADGET_PROFILE_NOT_ADMITTED` | `guarded_hierarchy` |
| Undefined argument in the call | `UNBOUND_PARAMETER` | `guarded_registry` |

`guarded_clock` and `canonical_clock` repeat such checks on programs that start later. A delay changes no service peak
and repairs no violation; a loop of calls with no trip ends at time 0.

## What the resource VM does not check

These changes are validated by the resource VM. The Python VM refuses them, by rules listed in
[`VM_RULES_PYTHON_ONLY_2026-10-11.md`](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md).

| Change | Resource VM | Python VM |
|---|---|---|
| The independent `H` on `data[1]`, a port that `batch` borrows | Validated | `CALL_OWNERSHIP` |
| No decoder call before the selector is read | Validated, counted under `read_before_decode` | `DECODE_REQUIRED` |
| Unused private qubits of `optional` above the budget of `batch` | Validated | `GADGET_MEMORY_BUDGET` |
| The upper bound written as the lower bound | Validated | `LOWER_BOUND_UNSUPPORTED` |

No Lean module checks the files of this folder. The listings use no routing, ancilla or factory service.
