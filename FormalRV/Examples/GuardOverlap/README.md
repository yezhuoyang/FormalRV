# Overlapping guard read groups

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These fixtures are exported by `compiler/test/guard_overlap.ml` from an actual QEC
guard helper, with a manually constructed measurement/decoder prefix. They preserve
two overlapping parity groups and use separate simultaneous read syscalls.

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

`SystemGuardTransfers.lean` provides generic successful read-prefix composition,
exact path-prefix assembly for arbitrary continuations, preservation of every record
occurrence, and a bound on the sum of simultaneous read rates from canonical machine
admission. The example's predicate proof quantifies over every b and every matrix and
record state. The printed resource bounds use witness b=1. The source files record the
exact exported QEC helper AST; they are not full source-program compilation proofs.

The retained symbolic program also has an end-to-end theorem: every input matrix and
record state executes successfully, and every outcome has a canonical resource
certificate for its exact trace, within 4 qubits and 11000 ns on the declared machine.
This reuses the existing lifetime, protocol, SSA and machine checks. The decoder child
is independently linked to its QEC instruction, and the body begins after both reads
finish under the machine's declared latency. These are upper bounds for the emitted
schedule, not lower bounds across all possible schedules.

The compiler keeps a combined transfer for provably disjoint constant intervals,
preserving original group order. It splits overlapping intervals or unknown bases.
Disjointness uses the emitted namespace: internal `CSeam`/`CSyn` tags both mean
`syndrome`, and `CScratch`/`CRec` both mean `c`. Neither pair can justify separation.
Aliased internal tags are kept separate even at different current offsets, because
their public/private origins can undergo different later relocation.
Its interval check sorts O(number of groups) data, never the payload records. Tests
include 100000 bands of 1000 bits each, namespace separation and arithmetic overflow.

Independent VM tests check both paths, b=0 and b=1, all sixteen measurement outcomes,
the old invalid merged syscall, missing duplicate traffic, bandwidth thresholds,
decoder count/latency, selector latency and qubit capacity. Timing headers come from
the production compiler's shared machine-header helper.

Validation: the final targeted Lean build passes all 4249 jobs, including 26 explicit
new proof gates and four canonical resource certificate bundles. The full isolated
OCaml suite passes after the alias/relocation correction. All 498 VM tests pass; the
final regenerated fixtures also pass the focused four-test audit. The proofs have no
admissions and use only the existing standard axioms.

## Check this example

The local [Certificate.lean](Certificate.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.GuardOverlap.Certificate
python -m unittest ftq_vm.test_guard_overlap
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
