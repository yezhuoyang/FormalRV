# Exact private leases through gadget calls

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Each file carries an explicit machine, factory, gadget, and program contract. Times and peaks
below are calculated from the text before running either checker.

| Case | Entry (ns) | Local peak | Program peak | Finish (ns) | Returned qubits |
| --- | ---: | ---: | ---: | ---: | ---: |
| reversed_inputs | 200 | 3 | 3 | 1300 | 0 |
| returned_ancilla | 100 | 2 | 2 | 1200 | 1 |
| returned_magic | 100 | 4 | 4 | 6200 | 1 |
| historical_peak | 1100 | 2 | 6 | 2200 | 1 |
| private_prefix | 200 | 4 | 4 | 1300 | 1 |
| nested_transfer | 100 | 2 | 2 | 1300 | 1 |

The two reversed-input cases use data[1] before data[0], although the caller allocation list is
[data[0], data[1]]. The private-prefix case allocates two ancillas before the second borrowed
qubit is used. At that prefix, the actual and reference full lease lists differ, but the two
private leases agree exactly, including readiness. One ancilla is released before return, and
the other is explicitly transferred and eventually released by the caller.

The magic case uses one borrowed data qubit, one magic output, and two factory workspace qubits.
The factory workspace is explicitly released at call return; the caller retains the output for
one gate and then releases it. The history case previously allocates five ancillas alongside its
data qubit, producing peak six. The later two-qubit callee retains that peak in the global ledger.
Its local frame uses its own proved peak of two; it does not reset the global peak.

`LifetimeLeaseRefinement` proves canonical execution transfer up to input-list permutation and
entry readiness history. Its private-step rule depends only on the previous private leases and
the same instruction. This yields exact private lease equality for the entire run, independent
of borrowed ordering/history. `CallLeaseRefinement` constructs the existing local snapshot with
actual leases and the callee's reference peak, and transports Finished to that snapshot.
Every actual prefix can be constructed with a bounded local frame. No alternate interpreter or
VM output is used as a Lean premise.

The private-prefix test builds its local actions with the existing SourceServices.compile and
CallMemory.certify, including their ordinary checks, and proves that its summary equals the
summary exported by the admitted program. It exercises the generic actual_snapshot_prefix rule;
it does not substitute a flattened anonymous memory model.

Independent VM mutations reject a wrong output count, missing factory release, and use before
return. Run from the repository root:

```text
python -m unittest ftq_vm.test_lease_transfer
python -m ftq_vm.audit --suite LeaseTransfer --lean
```

These are concrete upper-bound and ownership-refinement tests. They add no universal optimality
claim. A complete dynamic simulation still needs to preserve the shared caller/borrowed view and
clocks through interleaved internal steps and nested entry/return events, then compose protocol
state through that trace.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.LeaseTransfer.Proofs
python -m unittest ftq_vm.test_lease_transfer
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
