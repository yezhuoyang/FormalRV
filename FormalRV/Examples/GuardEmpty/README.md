# Symbolic empty guard selectors

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The predicate `(xor c[0:n]) AND c[1]` is false at `n=0`. Omitting an empty transfer must preserve that empty predicate group. The current [certificate](Certificate.lean) links optional reads and explicit path certificates; the retired branch certificate is not current evidence.

## Current evidence boundary

The earlier checkpoint below names proof files that are no longer present: `BranchCertificate.lean`. Those claims do not provide a current certificate.

Current local source: [Certificate.lean](Certificate.lean), [n_source.lean](n_source.lean). File presence is an inventory check, not a fresh proof build.

## Check this example

The local [Certificate.lean](Certificate.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.GuardEmpty.Certificate
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.
Use the current source inventory and checks above for present evidence.

`compiler/test/guard_empty_scope.ml` exports the actual R2 lowering of the QEC helper
`Guard [c[0,n), c[1,2)] (Decode c[2,3))`. The accompanying `*_source.lean` files serialize
that exact source AST. The three measurements and initial decoder are a manually built
system prefix, so these fixtures are helper-lowering checks, not whole-QEC compiler certificates.

The original predicate is `(xor c[0..n)) AND c[1]`. At n=0 its first group is empty and
false. Removing that group would change the program. The compiler instead omits its
read syscall using a fresh zero-or-one loop, while retaining both predicate groups.
The fixed group and each present symbolic group transfer in the same selector interval.
The old implementation emitted a reached empty band at n=0, which the VM rejects.

| Machine / n=2 | Selector time | Skipped time | Taken time | Peak qubits | Selector bandwidth |
| --- | ---: | ---: | ---: | ---: | ---: |
| `rv_guard_read_present` | 500 ns | 5500 ns | 7500 ns | 3 | 6 bits/us |
| `n` | 1500 ns | 6500 ns | 8500 ns | 3 | 3 bits/us |

Each machine measures three data qubits in 1000 ns each, then decodes the first two
records in 2000 ns. Selector reads begin at 5000 ns. A taken body adds another 2000-ns
decoder. Data qubits remain allocated throughout; the reads allocate no qubits.
The skipped body still pays for selector latency and traffic. At n=2, c[1] is read in
both groups: three record occurrences transfer, not two unique records.

The current machine model reserves integer bits/us per service. Thus splitting transfers
uses `ceil(1000/latency) + ceil(n*1000/latency)` rather than rounding their combined
payload once. The 1500-ns machine conservatively reserves 3 bits/us instead of 2.
This quantization is explicit; these examples do not claim globally optimal scheduling.

`SystemGuardOptional` proves successful identity execution of the optional read, its
exact nonempty/empty trace, fresh-address preservation and payload/latency bandwidth.
`Certificate.lean` links the parsed guard to its original source groups for every n and
every input matrix/record state. It separately links and proves the decoder child.
Four canonical resource certificates check the explicit n=2 taken/skipped path files.
`BranchCertificate.lean` connects the original retained guard's actual traces to those
path certificates and proves the 3-qubit, 8500-ns printed bound on its declared machine.

The independent VM tests n=0,1,2 on both machines, all eight physical measurement outcomes,
fresh-name capture, the old empty read, missing decoder/transfer, early body starts,
changed latency, and bandwidth just below the required capacity. The guard-dependency
audit accepts read-only service sequences through loops, compares record multiplicities,
and checks body start times against every selected service's completion.

This work does not prove every OCaml lowering branch or universal SSA preservation.
The subsequent `GuardOverlap` examples address static overlapping groups and unknown bases:
the compiler splits transfers unless their record ranges are provably disjoint.

Validation: the targeted Lean build passes all 4250 jobs, including 28 explicit new
proof gates and four canonical resource certificate bundles. The full isolated OCaml
regression suite and all 494 VM tests pass. The final additional completion-order
mutation also passes the focused four-test VM run. No new proof uses admissions or
nonstandard axioms.

</details>
