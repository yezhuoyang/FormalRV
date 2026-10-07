# Calling gadgets with real input history

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These files contain explicit machine, factory, gadget, and program specifications. Their
figures are hand-calculated from 100 ns gates and 1000 ns ancilla preparation. Every callee
releases its private ancilla at return. The caller performs a final 100 ns gate after return.

| Case | Entry (ns) | Physical/reserved peak (qubits) | Final time (ns) |
| --- | ---: | ---: | ---: |
| zero_entry | 0 | 2 | 1100 |
| after_gate | 100 | 2 | 1200 |
| different_ready | 200 | 3 | 1300 |
| history_peak | 1100 | 4 | 2200 |
| two_calls | 100 | 4 | 1200 |

`different_ready` passes two qubits that became ready at 100 and 200 ns. `history_peak` first
allocates and releases three ancillas while retaining one data qubit: its earlier peak is four,
although the later callee uses only two. The call must preserve the historical maximum; it must
not charge the earlier allocation against its own two-qubit local budget. `two_calls` passes two
previously used data qubits into disjoint concurrent calls; each reserves one private ancilla.
These are concrete resource upper bounds, not new universal optimality claims.

The canonical `LifetimeReadiness` rule changes no interpreter. It normalizes only readiness and
clock history before entry, proves that every later canonical step respects this relation, and
constructs execution from the actual input ledger. `CallLifetimeContract.Certificate.run_ready`
uses the callee's own window and resource proofs. `ready_prefix` constructs every actual prefix
and bounds its peak by the maximum of the caller's previous peak and the local budget.

`CallEntryReadiness.enter` preserves the exact physical lease partition while adding an empty
private frame and locking borrowed inputs for the full call span. The accepted abstract entry
and the pre-entry ReadySnapshot imply physical input readiness. The examples apply this rule
both with no active call and while another disjoint call is active. They then construct a
canonical interleaving from the two independently proved local executions with real readiness
histories. No successful global callee run is a premise of that construction.

The negative Lean control has equal normalized ledgers, but the reference accepts an operation
at 99 ns while the actual ledger rejects it. This demonstrates that the start-after-entry premise
cannot be omitted. Independent VM mutations move each nonzero entry one nanosecond earlier and
must report CALL_OWNERSHIP. The historical-peak test compares the global peak of four to the
callee's peak of two. VM outputs are never Lean premises.

Run from the repository root:

```text
python -m unittest ftq_vm.test_call_readiness
python -m ftq_vm.audit --suite CallReadiness --lean
```

The remaining refinement is to maintain ReadySnapshot through each interleaved private/internal
step and nested call tree, including protocol state. Entry/return ownership rules and portable
local executions are ingredients of that proof, not a completed dynamic simulation.


The suite now also derives active-call separation at every abstract prefix. Its entry tests build
actual borrowed views from canonical admission. In two_calls, six internal steps use the generic
CallBorrowedView.internal_step theorem, preserving the other frame's qubits through gates,
allocations, and releases. These tests include simultaneous ownership of both private ancillas and
a rejected fabricated zero-ready borrowed view. The original intermediate witnesses remain as separate checks. The newer evolvingSnapshot chain
starts with one concrete snapshot and constructs all six successors through the generic update,
carrying actual borrowed agreement, private coverage, and capacity. Both calls then return through
the existing return rule. The final physical state has two live data qubits and historical peak four.
A generic mixed nested event trace, including arbitrary entry/return and caller steps, is still open.

The independent VM controls also check encapsulation: disjoint physical gate times do not permit
shared inputs between overlapping gadgets, and internal release does not permit early reuse of a
private identity. A corresponding flattened primitive schedule is admitted with four qubits and
1300 ns, demonstrating that this rejection comes from the gadget boundary.


CallBorrowedLocks derives exact return-time locks for borrowed keys at every admitted abstract
prefix. CallInternalSnapshot.step_preserves constructs the next physical execution and coherent
snapshot while bounding the new peak by max(previous peak, current opaque demand). The example
instantiates this combined rule as well as chaining the individual constructors. No successful
global step or global resource bound is supplied as a premise. The callee's source certificate
supplies its allocation scope, borrowed-input preservation, and operation time windows.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.CallReadiness.Proofs
python -m unittest ftq_vm.test_call_readiness
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
