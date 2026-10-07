# Maintenance loop scope and decoder batches

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`compiler/test/maintenance_scope.ml` exports the actual `Rules2.maintain_block` result and
its retirement pass for the [[4,2,2]] code with checks +XXXX and +ZZZZ. These are generated
maintenance fragments, not a claim of universal QEC-file compilation correctness.

The former fixed decoder binder `rv_maint_decode` captured a rounds parameter of the same name.
Its first batch then had zero rounds instead of two. Both the round binder and decoder binder
now avoid source scope and all inherited expressions used in their bodies. Direct compiler
regressions include a nonzero data base and inherited clock, where round-binder capture would
also change physical gates and times.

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

`SystemDecodeBatchScope` reuses `IndexScope.independent`, `RangeEncoding` and `DecodeBatching`.
It proves exact record operands, one batch per original record, original round count, inherited
start time, bandwidth, one decoder slot per job, slot separation, and successful ideal quantum
identity of nonempty decoder services. Source-authored atomic decoding still requires its own
semantics; this batching rule applies to compiler-owned complete maintenance rounds.

`Certificate.lean` reads the actual emitted decoder and proves its record coverage for every
natural round count, without enumerating iterations. The three whole-program resource
certificates use the printed witness and all canonical checks. The decoder's ideal identity
does not establish noisy decoder fidelity or justify ignoring protocol readiness.

Independent VM tests exercise zero rounds, partial tails, three latency/batch regimes, all
used service capacities and premature decoder completion. They also compare the complete
ideal syndrome instrument across the three machines on an input with a nontrivial syndrome.
An unused shadow in a zero-origin round body happens to preserve execution; the tests record
that distinction rather than confusing VM admission with the compiler's stricter scope rule.

Regenerate with `maintenance_scope.exe OUTPUT_DIRECTORY`. Validate with
`lake build FormalRV.Examples.MaintenanceScope.Certificate` and
`python -m unittest ftq_vm.test_maintenance_scope`.

## Check this example

The local [Certificate.lean](Certificate.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.MaintenanceScope.Certificate
python -m unittest ftq_vm.test_maintenance_scope
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
