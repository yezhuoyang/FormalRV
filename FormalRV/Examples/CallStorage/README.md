# Local gadget qubit and return contracts

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These files use the same artificial physical machine as GadgetServices. Durations and bandwidths
are explicit source assumptions. Hand calculations precede VM execution and Lean proofs.

| Case | Local peak | Returned private qubits | Program peak | Primitive finish | Call return |
|---|---:|---:|---:|---:|---:|
| returned_ancilla | 1 | 1 | 1 | 1000 ns | 1000 ns |
| returned_magic | 3 | 1 | 3 | 6000 ns | 6000 ns |
| private_pair | 2 | 0 | 4 | 1000 ns | 1000 ns |
| borrowed_data | 1 | 0 | 3 | 100 ns | 1000 ns |
| nested_return | 1 | 0 | 1 | 1100 ns | 1100 ns |

Preparing one ancilla takes 1000 ns. A magic request then takes 5000 ns and opens two workspace
qubits: its local peak is three. The factory gadget releases those two workspace qubits and
explicitly transfers its one output to the caller. The caller releases that output. The nested
example transfers a prepared ancilla to its parent, which applies H for 100 ns and releases it.
The private_pair and borrowed_data cases retain unrelated caller data; local budgets exclude it,
while the program peak and framing theorem include it.

CallLifetimeContract uses the existing Lifetimes.run ledger, not another peak interpreter. The
local trace is stably ordered by start time using a kernel-evaluable library insertion sort with
a permutation theorem. Inputs are physical identities used before their first local allocation.
The contract forbids releasing borrowed inputs, checks that they remain present, checks every
remaining lease is ready at return, and binds the exact number of private returned leases to
returned_ancilla_qubits (default zero). It also checks the named local qubit/runtime budget.

SourceServices.Layout now carries this contract at every call, including nested calls and loop
trips. Both resource certificate commands therefore require it. The ordinary physical trace
certificate alone remains insufficient evidence of gadget boundary admission.

The general prefix theorem bounds all local prefixes. The framing theorem reuses a local proof
under any disjoint retained caller frame and any previous peak. Readiness of a real caller's
borrowed inputs and complete interleaving/protocol composition remain caller obligations in the
canonical full trace; these local certificates do not prove quantum state preservation.

Controls.lean shows that global allocation validity does not permit a callee to release a
borrowed input, even if it reallocates the same identity before returning. The two control
.sysprog files are not admitted program examples: the Python VM rejects both with GADGET_BORROW.
The resource VM refuses `borrowed_reallocation` (`SSA_REALLOCATION`) and validates
`borrowed_release` (1,100 ns, 1 qubit), counting nothing for it in `protocol_findings`: it reads a
callee's release as consumed storage, the call-storage rule of
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. Other controls understate factory workspace
(`GADGET_BUDGET`) and change a return count (`GADGET_RETURN_SPEC`), which the resource VM refuses;
an omitted return count is refused by the Python VM (GADGET_RETURN) and validated by the resource
VM, which checks the field only when it is written.

Run from the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

This closes the local qubit-budget/return gap. A unified parametric protocol contract, symbolic
and guarded scheduling, positive idle maintenance, and universal compiler quantum correctness
remain unfinished. The OCaml optimizer now carries transferred allocations through its live set; the SystemScheduling
returned-allocation examples check parallel scheduling, capacity pressure, and caller releases.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.CallStorage.Proofs
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
