# Overlapping guard read groups

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

These listings guard one decoder call with two overlapping parity groups, after a prefix of
measurements and a decoder call. They keep both groups and use separate simultaneous read syscalls.

The predicate is `(c[b] XOR c[b+1]) AND c[b+1]`. It is true exactly when c[b] is false
and c[b+1] is true. The literal example uses b=1; the symbolic example retains b as
a caller parameter. Each individual read has unique records, while the two reads
together transfer c[b+1] twice. Combining them into one syscall violates the existing
duplicate-read invariant. Deduplicating them would instead understate traffic.

| Example | Decoder latency | Selector latency | Skipped time | Taken time | Peak | Selector rate |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `literal_fast` | 1500 ns | 400 ns | 4700 ns | 6200 ns | 4 qubits | 8 bits/us |
| `symbolic_slow` | 3200 ns | 1800 ns | 7800 ns | 11000 ns | 4 qubits | 3 bits/us |

Four measurements take 700 ns each. The first decoder then processes three records.
Both selector transfers occupy the same interval after that decoder. A taken body
performs one more decode. The rate is `ceil(2000/frame_ns) + ceil(1000/frame_ns)`:
integer reservations are rounded per service, and overlapping traffic is added.

Independent VM tests check both paths, b=0 and b=1, all sixteen measurement outcomes,
the invalid merged syscall, missing duplicate traffic, bandwidth thresholds,
decoder count/latency, selector latency and qubit capacity.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
python3 -m unittest ftq_vm.test_guard_overlap
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
