# Compact guarded gadgets with fresh frames

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The six SysProg files are outputs of `compiler/test/compact_frames.ml`. Each retains one
symbolic loop and two opaque calls per iteration. Changing the witness from zero to one billion
does not change the compiled body. Each file declares its complete machine, gadget reservation,
and symbolic program upper and lower bounds with explicit units.

`guardedCell(q, slot)` measures its borrowed data qubit for 300 ns, decodes the record for
700 ns, and transfers the selector for 500 ns. If selected, it allocates one ancilla, prepares
it for 1000 ns, applies H for 1000 ns, and releases it at 3500 ns. The caller reserves the
gadget's complete 3500 ns window and service profile even when that branch is skipped.

Each iteration calls the gadget on data qubits 0 and 1 with slots `2*i` and `2*i + 1`.
Ancilla and record declarations reserve `2*n` identities. Those identities remain unique after
release; they do not imply `2*n` simultaneously live physical qubits. The two data qubits remain
allocated, and released physical ancilla capacity is available to later iterations.

| File | Capacity changed from fast | Scheduled upper bound | Maximum live qubits for n > 0 |
| --- | --- | --- | --- |
| `fast.sysprog` | Gates 2, decoders 2, classical 8 bits/us, ancilla 2 qubits/us, qubits 4 | 3500*n ns | 4 |
| `gates_one.sysprog` | Gates 1 | 7000*n ns | 3 |
| `decoder_one.sysprog` | Decoders 1 | 7000*n ns | 3 |
| `classical_four.sysprog` | Classical 4 bits/us | 7000*n ns | 3 |
| `ancilla_one.sysprog` | Ancilla 1 qubit/us | 7000*n ns | 3 |
| `qubits_three.sysprog` | Physical qubits 3 | 7000*n ns | 3 |

One gadget reserves one gate slot, one decoder, 4 bits/us of classical bandwidth and
1 qubit/us of preparation bandwidth. Thus each reduced service capacity serializes the two
full call windows. Three physical qubits also permit only one private ancilla reservation at
a time. Routing and factories are unused by this fixture. For zero iterations, time is zero
and the initial two data qubits still exist.

The written lower bounds are 2 physical qubits and `700*n ns`. Every call decodes one record before its guard.

## Compiler and proof scope

The compiler now permits one compact loop with positive, uniform affine pitches for each
private namespace. Data addresses remain fixed. It checks every local identity lies inside
its iteration frame, every frame fits the symbolic program declaration, and all local writes
and allocations are unique. It also requires all private storage to be returned. Changing the
counter may not change operation counts, operand widths, timestamps, gadget spans, or declared
resource profiles. The source call arguments and guard predicates are restored exactly after
scheduling the representative iteration; the witness does not participate in this analysis.

Unsupported nonlinear addresses, changing resource demands, overlapping frames and incomplete
declarations retain the original schedule with an explicit reason. Nested changing frame
layouts still need their own extension; the existing nested data-only compact path remains.
The scheduler tries three priorities and does not prove global optimality.

No Lean module checks the files of this folder.

The resource VM validates all six listings for `n=0,1,2,3` with the scheduled upper bounds and
peaks of the table, and with zero time and two qubits for `n=0`. It charges every guard as
taken and does not check the written lower bounds. It refuses the mutations that reuse earlier
frame identities (`LOOP_PRIVATE_ALIAS`), remove the release (`GUARD_RETURNS_STORAGE`), and
reduce a service capacity of the fast machine (`CAPACITY_NOT_ADMITTED`). These, and the verdicts
of the resource VM in the sections below, are the cases of
`ftq_vm/ocaml/test/cases/compact_guarded_frames.cases`.

These fixtures test scheduling after QEC lowering. They do not establish universal executable
QEC-to-SysProg quantum correctness or the paper proofs.

<details>
<summary>Detailed proofs and recorded checks</summary>

## Compositional resource proofs

The resource VM also validates the six listings for `n=4`, with the same bounds. On each machine
it refuses four one-nanosecond timing mutations: a longer measurement for producer readiness
(`RECORD_NOT_READY`), a longer decoder latency for decoding (`RECORD_UNDECODED`), a shorter
preparation for ancilla bandwidth (`GADGET_PROFILE_NOT_ADMITTED`), and a longer gate, which
outlasts the release at the end of the call (`QUBIT_BUSY`). It validates the fifth, a selector
transfer of 501 ns that completes after the guarded body starts, and counts nothing for it in
`protocol_findings`: guard-read completion is a rule of the Python guard analysis
(`GUARD_NOT_READY`), one of the rules listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

## Serial composition with a retained spectator

`LifetimeInputOrder` proves that private allocation and release preserve the caller's borrowed
key order. Its execution transport uses the existing canonical lease-permutation rules.

The resource VM validates the five serial listings for `n=0..5`. Its peak bound is three qubits
for positive counts and two for zero; its run-time bound is `7000*n ns`. On
`qubits_three.sysprog` it refuses three controls: reducing capacity to two qubits
(`CAPACITY_NOT_ADMITTED`), omitting the private release (`GUARD_RETURNS_STORAGE`), and reusing
a prior record identity (`LOOP_PRIVATE_ALIAS`).

## Opaque boundaries and guard dependencies

This stage has four controls: opaque call windows overlapping by one nanosecond, overlapping
calls borrowing the same data qubit, a guarded body starting before its selector transfer
finishes, and a selector reading the wrong record. The resource VM refuses two of them. The
overlapping windows on the three-qubit machine reserve both private slots, four qubits against
three (`CAPACITY_NOT_ADMITTED`). The selector transfer that reads `c[slot + 1]` is refused
because that operand leaves the declared record register (`REGISTER_BOUNDS`). The resource VM
validates the other two and counts nothing for them in `protocol_findings`. The ownership
control separates the actual data measurements into `[0,300)` and `[500,800)` ns, while the
full call windows overlap; whole-call ownership is a rule of the Python VM (`CALL_OWNERSHIP`).
The body that starts at 1499 ns violates the guard fence of the Python guard analysis
(`GUARD_NOT_READY`), which also holds the selector-service rule (`GUARD_SELECTOR_SERVICE`).
These rules are listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

## Recursive named contracts and caller scopes

The resource VM validates the six listings with the equivalent arithmetic call arguments
`guardedCell(0+0, i+i)` and `guardedCell(1, 1+i+i)`, with unchanged bounds. On
`qubits_three.sysprog` it refuses three invalid controls: a zero decoder budget in the
gadget clause (`GADGET_PROFILE_NOT_ADMITTED`), an unknown gadget name (`UNKNOWN_GADGET`),
and a reused record argument (`SSA_REALLOCATION`). It validates the fourth, the listing
without the `spec guardedCell` clause, by inferring that gadget's reservation, and counts
nothing for it in `protocol_findings`: a missing named contract is refused by the Python VM
(`MISSING_SPEC`), one of the rules listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

## Parallel opaque frames and changing block families

The resource VM validates `fast.sysprog` for `n=0..5`, with a bound of four qubits and
`3500*n ns` for positive counts. The Python guard-path analysis (`ftq_vm/guard_paths.py`)
separates the guard choices: for a single row, the four choices produce physical peaks of two,
three, three and four qubits. With both guards skipped, physical work finishes at 1500 ns;
otherwise it finishes at 3500 ns. All four cases reserve four qubits until 3500 ns, which is
the resource VM's bound for that row. The resource VM refuses six controls: reducing qubits,
gates, decoders, classical bandwidth or ancilla bandwidth below the parallel demand
(`CAPACITY_NOT_ADMITTED`), and two simultaneous calls borrowing the same data qubit
(`QUBIT_BUSY`).

</details>

## Check this example

Run the resource VM's tests from the repository root; this example's cases are
[compact_guarded_frames.cases](../../../ftq_vm/ocaml/test/cases/compact_guarded_frames.cases):

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
