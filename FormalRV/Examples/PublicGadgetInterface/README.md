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
  call report includes the resolved authored interface. This audit still expands execution;
  it is not the scalable Lean proof algorithm.
  `--require-public-interfaces` refuses every gadget lacking a declaration, including unused
  gadgets. JSON output always lists missing public interfaces so coverage is reviewable.
* `sys_gadget_interfaces` parses the actual file into Lean declarations at elaboration time,
  using the project's existing expression and operand parsers. Parsing is the existing trusted
  text-import boundary, not a kernel theorem about the parser.
* `GadgetInterfaceSpec.MemoryEvidence` binds a public memory interface to an existing local
  proof. The caller obtains that saved proof by projection, without rerunning a checker.
  `Checks.lean` demonstrates this for the actual example's returned-ancilla interface.
* `PublicProtocolContract.Certificate` quantifies over ready caller inputs, preserves unrelated
  records through the canonical protocol frame rule, and proves the declared decoding and return
  effects. A well-formed entry has a witness, so the universal theorem cannot rely on an impossible
  entry condition. `PublicDecoderContract` supplies this proof for an arbitrary nonempty decoder
  input, including the size-dependent decoder instruction. It imposes no fixed input-size cap.
* `PublicRoutingContract` uses the existing primitive route predicate and transition over the
  existing opaque call actions. Child entry invalidates touching caller routes, child return
  exports none. Its sequential rule composes saved proofs without inspecting child bodies.
* `PublicGadgetContract.Certificate` requires memory, all six services, protocol, and routing
  evidence together. It closes through the existing `SymbolicCallContract.closeProved` rule.
  `Boundary.lean` binds this evidence to the actual parsed `prepareReturn(0)` implementation and
  proves the resulting caller has one opaque action. This is a concrete call certificate, not
  yet a complete certificate for the example's whole parallel program.
* `PublicVMResources.Certificate` additionally requires recursive public-contract coverage,
  including quantified loop bodies, and the existing full physical/source resource certificate.
  Authored minimum qubits/time must have a proof quantified over independently admitted retimings
  and reorderings of the same instruction multiset. A run of the emitted schedule cannot satisfy
  this lower-bound obligation by itself.
* The old resource-only Lean reader **rejects** files containing this clause. It cannot silently
  ignore the new obligations and claim a full resource certificate.

## Work still required

The public proof obligations now have a common call boundary, but they are not automatically
discharged for arbitrary compiled gadgets. Full whole-program instances and paper contracts remain
to be constructed. Existing files without the clause retain their prior admission path; they have
not been automatically migrated or newly certified. The VM still expands executions, and the
canonical whole-program physical certificate is still required; this extension alone does not
eliminate large-trace work in existing paper proofs.

These are **resource** contracts. They account for factory slots, physical workspace, latency,
outputs, and explicit allocation release through existing resource checks. They do not establish
the quantum state or fidelity of an output advertised as a magic state. No quantum-semantic
conclusion should be inferred from a qubit identity in `returns`.

No performance improvement is claimed for full GE2021 yet. The reusable memory bridge consists
of projections and interface equalities; it does not expand loops or evaluate physical bodies.
Only the one-instruction local example uses computation to establish its saved base proof.

## Validation (2026-09-17)

* OCaml system-contract tests pass, including clause preservation through compilation and
  refusal of conflicting or malformed declarations.
* Run the Lean manifest `proofs.json` with `scripts/system_resource_build.py` and `inputs.json`;
  this includes explicit clean-proof checks and the actual SysProg input hash.
  All eight registered modules pass. The subsequent freshness check reports zero stale modules
  in 0.66 seconds; this checks cached artifacts, not a fresh rebuild or a new machine instance.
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
