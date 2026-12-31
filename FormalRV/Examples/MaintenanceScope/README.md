# Maintenance loop scope and decoder batches

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

The listings maintain one block of the [[4,2,2]] code with checks +XXXX and +ZZZZ. They are
maintenance fragments without a `.qec` source.

A decoder binder `rv_maint_decode` that captured a rounds parameter of the same name would give the
first batch zero rounds instead of two. Both the round binder and the decoder binder therefore avoid
the names of the source and of all expressions used in their bodies.

The source count is five in each printed witness; the full extraction time is 5 * 7700 ns.
Every check owns one ancilla until its measurement completes, then explicitly releases it.
Four data qubits plus one check ancilla give a physical peak of five.

| SysProg | Decoder latency | Classical bandwidth | Rounds/job | Jobs | Finish |
|---|---:|---:|---:|---:|---:|
| `rv_maint_decode` | 2000 ns | 2 bits/us | 2 | 3 | 44500 ns |
| `rv_maint_round` | 1500 ns | 2 bits/us | 1 | 5 | 46000 ns |
| `ordinary` | 3000 ns | 2 bits/us | 3 | 2 | 44500 ns |

These are concrete admitted upper bounds, not optimality claims. Every file includes its
machine specification and program resource specification. Capacities for routing, ancilla
preparation, gates and decoding are checked together with classical bandwidth and lifetimes.

Independent VM tests exercise zero rounds, partial tails, three latency/batch regimes, all
used service capacities and premature decoder completion. They also compare the complete
ideal syndrome instrument across the three machines on an input with a nontrivial syndrome.
An unused shadow in a zero-origin round body happens to preserve execution; the tests record
that distinction rather than confusing VM admission with the stricter scope rule.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
python3 -m unittest ftq_vm.test_maintenance_scope
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
