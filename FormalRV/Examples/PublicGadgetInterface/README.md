# Public gadget resource interfaces

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`parallel_returns.sysprog` is an executable example. Two `prepareReturn` calls run concurrently
from 0 to 1000 ns, each returning one explicitly named ancilla. Two one-qubit gates then run
from 1000 to 1100 ns; explicit releases finish the program. Peak memory is 2 qubits.

The interface is part of the authored gadget specification, immediately after `resource`:

```text
spec prepareReturn:
  resource { qubits: 1 total, runtime: 1000 ns, gates: 0 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 1 qubits/us, returned_ancilla_qubits: 1 total }
  resource_interface { borrows: none; private: ancilla[base]; returns: ancilla[base]; private_qubits: 1 total; reads: none; controls: none; writes: none; pending: none; decodes: none; routing: local }
```

All ten interface fields are required when a clause is present. `none` means the empty set.
The current parser requires the complete `resource_interface` clause on one line.
Ranges use the existing **inclusive** SysProg endpoints. Scalar expressions use the gadget's
formals and program parameters, with the existing natural-number arithmetic.

| Field | Meaning | Unit |
| --- | --- | --- |
| `borrows` | Caller-owned qubits needed at entry, exclusively protected for the full call; never released by the gadget | Named qubit identities |
| `private` | Complete private identity footprint, including temporary ancillas, magic outputs, factory workspace, and nested child allocations | Named qubit identities |
| `returns` | Exactly the private allocations transferred to the caller at return; all other private allocations must have been explicitly released | Named qubit identities |
| `private_qubits` | Maximum private qubits reserved throughout the whole call, **in addition to** borrowed qubits | `total` |
| `reads` | Records consumed before any local production of those records | Named classical/syndrome identities |
| `controls` | Subset of `reads` requiring completed decoding: frame-update inputs and syndrome inputs of non-decoder instructions | Named classical/syndrome identities |
| `writes` | Exact set of records produced by the gadget, including nested calls | Named classical/syndrome identities |
| `pending` | Exactly the produced syndrome records still requiring decoding when the gadget returns | Named syndrome identities |
| `decodes` | Exact set of records decoded by the gadget; may include imported caller records | Named classical/syndrome identities |
| `routing` | Must be `local`: no incoming route is assumed, and no hidden child route is exported | Policy, no physical unit |

`private` is an address footprint, **not** the simultaneous allocation count. A gadget may use
728 distinct private identities over its implementation while needing only 629 simultaneous
private qubits. These must not be conflated. A caller must still retain its own other allocations.

The existing `resource` clause supplies time/qubit bounds and the six service reservations:
gates, factories, decoders, classical bandwidth, routing bandwidth and ancilla bandwidth.
Service reservations last for the full declared gadget span. Two disjoint gadgets may overlap
only when their summed reservations fit the machine on every axis. Borrowed memory is counted
once, and private reservations are added to resident caller memory. Returned allocations are
unavailable before the call finishes. Source span must fit the runtime upper bound; the upper
bound is not an assertion of an optimal schedule. Scheduling-independent lower bounds retain
their separate proof obligations.

## Implemented checks and trust boundary

* OCaml accepts, scope-checks and preserves the clause in explicit system contract inputs;
  conflicting carried interfaces are rejected. It does not claim to prove the declaration.
* The independent VM checks the footprint, returned identities, record interface, nested
  private reservation and all existing machine constraints against actual execution. Its
  call report includes the resolved authored interface. This audit still expands execution.
  `--require-public-interfaces` refuses every gadget lacking a declaration, including unused
  gadgets. JSON output always lists missing public interfaces so coverage is reviewable.

No Lean module checks the files of this folder.

## Work still required

Full whole-program instances and paper contracts remain
to be constructed. Existing files without the clause retain their prior admission path; they have
not been automatically migrated or newly certified. The VM still expands executions, and the
canonical whole-program physical certificate is still required; this extension alone does not
eliminate large-trace work in existing paper proofs.

These are **resource** contracts. They account for factory slots, physical workspace, latency,
outputs, and explicit allocation release through existing resource checks. They do not establish
the quantum state or fidelity of an output advertised as a magic state. No quantum-semantic
conclusion should be inferred from a qubit identity in `returns`.

No performance improvement is claimed for full GE2021 yet.

## Validation (2026-09-17)

* OCaml system-contract tests pass, including clause preservation through compilation and
  refusal of conflicting or malformed declarations.
* VM regressions cover public interfaces, nested routes, returned allocation readiness, ancilla
  preparation and variable decoder inputs. See `ftq_vm/test_public_interface.py` for deliberately
  false declarations and hidden-routing counterexamples.
  `test_public_interface` and `test_sized_decode` are Python suites; the call-storage,
  call-readiness, ancilla-preparation and gadget-service checks are cases of the resource VM
  (`ftq_vm/ocaml/test/cases`). The gadget-service cases refuse underdeclaring each of the six
  reservation axes (`GADGET_PROFILE_NOT_ADMITTED`).
* Strict VM admission of `parallel_returns.sysprog` passes at 2 physical/reserved qubits and
  1100 ns. This simulation has no lower-bound evidence; it is not a whole-program Lean theorem.
* These checks are not a measurement or a proof of full GE2021 performance. No complete paper
  resource theorem has been obtained from this extension yet.
