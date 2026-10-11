# Hierarchical proof scalability

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

This checkpoint reuses existing resource theorems. It adds no alternative resource semantics
and does not replay the expanded GE2021 preparation fragment.

`Proofs.lean` instantiates `NestedCompactRouting.FullAdmission.written_resource_bounds` with
two loop counts of one billion, representing 10^18 iterations. The saved theorem includes the
parsed machine and upper/lower program specifications, canonical VM resource admission, opaque
call obligations, and SSA. Its lower bound quantifies over independently admitted reschedulings.
The source retains two loops, one named call and caller routing/gate instructions.

The same file reuses the guarded named-call theorems at a billion iterations for six machines:
parallel, gate-limited, decoder-limited, classical-bandwidth-limited, ancilla-bandwidth-limited,
and qubit-limited. These results cover every guard outcome, using whole-call ownership and
reservations. They do not enumerate the outcomes at those large counts.

| Proof instance | Iterations | New proof-body nodes |
| --- | ---: | ---: |
| Nested routing, small | 2 times 3 | 23 |
| Nested routing, large | 10^9 times 10^9 | 23 |
| Parallel guarded calls, small | 2 | 11 |
| Parallel guarded calls, large | 10^9 | 11 |
| Each constrained guarded machine | 10^9 | 15 |

The new `Verifier.ProofSharing` gate inspects the elaborated proof body without unfolding the
saved theorem. It requires a direct application of the named theorem and bounds the number of
expression nodes, including arguments. Integer literals each occupy one expression node; their
encoded size still grows with their number of digits. The gate rejects a bypass and an oversized
instance. It complements kernel checking and `#verify_clean`; it is not a complexity theorem
about the saved proof, proof types, compiler, simulator, or arbitrary future gadget families.

## Compiler change and independent execution

Previously the compact scheduler required a symbolic loop bound. A literal bound selected the
expanding analysis even for an otherwise identical rectangular loop. Literal bounds now use the
same compact path: schedule the closed leaf once, retain the call, and derive enclosing periods.
Compiler controls cover zero dimensions, one billion literal iterations, and nested literal
counts whose product is one billion. Each output remains under 4,000 bytes.

Counter-dependent footprints and triangular loops still need suitable parametric summaries.
At this entry point their original schedules are retained; a known count no longer licenses
unrolling them. Retaining a schedule is not admission or a promise that its authored budget fits.
The old bounded-loop regression now explicitly expects this retained structure and its 400 ns
completion, instead of the former expanded 200 ns schedule.

The two local `.sysprog` files are actual compiler test outputs with literal dimensions 2 and 3.
They retain both loops and the named gadget, and declare machine, gadget and program specs.

| Output | Routing capacity | VM completion | VM peak | Written lower time |
| --- | ---: | ---: | ---: | ---: |
| `literal_fast.sysprog` | 4 qubits/us | 7,200 ns | 4 qubits | 6,000 ns |
| `literal_slow.sysprog` | 2 qubits/us | 12,000 ns | 4 qubits | 12,000 ns |

The resource VM validates both literal text variants at the completion and peak of the table.
Their own full Lean file certificates have not been constructed here; the large Lean instances
refer to the existing symbolic files.

## Repeating the audit

Build `Verifier/ProofSharing.lean`, then `Examples/HierarchicalScalability/Proofs.lean`, with
their exports under `.lake/build/lib/lean`. Build the compiler tests `nested_compact_routing`,
`compact_routing` and `resource_schedule` under `compiler/_build_resource_review`.
From the repository root, run the resource VM's tests and the VM on a literal listing:

```sh
dune runtest --root ftq_vm/ocaml
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/HierarchicalScalability/literal_fast.sysprog --json --validate-resources
```

The resource VM's cases for the families reused here are
[`nested_compact_routing.cases`](../../../ftq_vm/ocaml/test/cases/nested_compact_routing.cases),
[`compact_guarded_frames.cases`](../../../ftq_vm/ocaml/test/cases/compact_guarded_frames.cases),
[`machine_parameters.cases`](../../../ftq_vm/ocaml/test/cases/machine_parameters.cases) and
[`compact_boundary_memory.cases`](../../../ftq_vm/ocaml/test/cases/compact_boundary_memory.cases).
They include every machine parameter, variable-size bandwidth requests and explicit workspace
release. The resource VM validates the listing that uses borrowed qubits during a callee's
internal idle gap and counts nothing in `protocol_findings` (case
`test_unused_internal_time_does_not_release_borrowed_qubits`); whole-call exclusion is one of
the rules listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

## Remaining integration work

The large-count theorem reuse is established for the existing families. General scheduling and
interface inference inside compound callers/callees can still traverse concrete iterations or
distinct argument tuples. Replace those analyses with parameterized contracts and preserve
source, protocol, SSA, return-ownership and service obligations at each boundary. A saved local
memory proof alone is insufficient. Complete paper certificates remain 0/3.

The previously failing `scheduled_extraction` regression now passes: output syndrome summaries
let two opaque extraction calls use the expected 17,400 ns schedule. Parent response checks
consume the local readiness summaries. `../DecoderPorts` contains the general Lean contract
rules and nested machine-sensitive examples. Automatic
Lean certificate synthesis for these interfaces remains open; the OCaml metadata is untrusted.
The isolated old failure under `compiler/_scratch/resource-review/no-unroll-baseline` is a
historical reproduction, not the current result.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.HierarchicalScalability.Proofs
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
