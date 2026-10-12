# Compact routing loop audit

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`fast.sysprog` and `slow.sysprog` are actual outputs of `compiler/test/compact_routing.ml`.
The scheduler keeps the
symbolic count `n` and schedules one closed iteration. It does not expand the loop or
specialize it to the printed witness. Both files include explicit units, a machine
declaration, a gadget contract and program upper/lower bounds.

| Machine | Routing capacity | Written time lower bound | Written scheduled upper bound | Qubits |
| --- | --- | --- | --- | --- |
| `fast.sysprog` | 4 qubits/us | 1000*n ns | 1200*n ns | exactly 4 |
| `slow.sysprog` | 2 qubits/us | 2000*n ns | 2000*n ns | exactly 4 |

Each iteration routes caller qubits 0 and 1, calls `internalRoute(2, 3)`, and applies
a CNOT to caller qubits 0 and 1. Each two-qubit route lasts 1000 ns and reserves
2 qubits/us. The helper reserves qubits 2 and 3 throughout its call. The CNOT takes
200 ns after the caller route. With capacity 4, both routes overlap; with capacity
2, the helper route overlaps only the CNOT. The lower bound is obtained from total
routing work and machine capacity for every admitted schedule, independently of
the chosen loop period. The fast lower bound is conservative; global optimality
is not claimed.

## Proof scope

`Finite.lean` admits both actual files at their printed witness `n=3`, including
source call ownership, call completion, all service reservations, physical execution,
protocol rules, SSA, register bounds, and both written resource bounds.

`AllCounts.lean` proves physical/protocol admission, SSA, and upper/lower resource
bounds for every natural count. It composes one saved iteration proof without
running the expanded interpreter. `ClosedExecutionEpoch.lean` carries the actual
returned qubit readiness and protocol history into the next iteration;
`ClosedIterationResources.lean` checks all six service capacities and qubit capacity.

`SourceLink.lean` connects this trace family to expansion of the actual parsed
compiler outputs and evaluates their written machine and resource declarations.
`ScopedSourceAdmission.lean` assembles the original source service certificate and
completion check for every count. `ScopedOwnership.lean` adds whole-call ownership;
`FullAdmission.lean` combines these components into the original canonical VM
resource certificate for every count at the actual file environment. It also proves
SSA and the written lower bound in that same environment.

`BoundaryCounts.lean` additionally proves the canonical opaque caller memory ledger
and all six full child service reservations for every count on both machines. The
memory rule composes a saved local proof with the actual caller readiness, both
historical peaks, fresh call identifiers, and canonical event ordering. The service
rule retains the helper's declared reservation throughout its complete call window.
`ScopedSourceAdmission.lean` connects these families to the parsed source service
and completion structures for every count. The subsequent ownership and full-admission
modules complete their integration into an arbitrary-count VM resource certificate.

`history.sysprog` is a separate hand-calculated example. It prepares 25 ancillas
alongside four data qubits, releases them, and then performs two fast iterations.
`History.lean` proves full admission and both written bounds at its printed witness,
with an observed peak of 29 qubits and runtime of 4400 ns. The earlier allocation
remains part of the historical maximum after release. Preparing the 25 ancillas in
1000 ns requires the declared 25 qubits/us ancilla bandwidth.

The new scheduling path handles one root symbolic loop with a closed, data-only
iteration. Counter-dependent work/operands, repeated private identities, classical
record writes, nested symbolic scheduling and symbolic gadget resource fields
remain outside that path. Unsupported cases retain their original schedule and
still require independent admission. These fixtures exercise the SysProg scheduler
AST; they do not establish universal correctness of the QEC lowering frontend.

## Independent checks

The resource VM validates counts 0, 1, 2, 7, 64 and 2048 on both machines, with
`1200*n` and `2000*n` ns and 4 qubits. It refuses a halved routing capacity
(`CAPACITY_NOT_ADMITTED`) and an iteration period one nanosecond short
(`LOOP_BORROW_OVERLAP` on the fast machine, `CAPACITY_NOT_ADMITTED` on the slow
one). It validates the listing without the caller route and counts its three gates
in the report-only finding `gate_without_route` of `protocol_findings`. It also
validates a written lower bound of `1200*n` ns on the fast machine and counts
nothing for it. A missing route and unsupported lower-bound evidence are refused
by the Python VM (`ROUTE_REQUIRED`, `LOWER_BOUND_UNSUPPORTED`); both rules are
listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These are the
cases of `ftq_vm/ocaml/test/cases/compact_routing.cases`. At count 40000, the
resource VM counts 120000 instructions and 40000 opaque calls for each source
and bounds the run time at 48,000,000 ns on the fast machine and 80,000,000 ns on
the slow machine, with 4 qubits on both, without expanding the loop; these two runs
are cases of the same file. The VM measurements are audit evidence,
not Lean proofs.

The compiler test also confirms that changing the witness to one billion does not
expand or specialize the output. No complete paper resource proof is
established by this checkpoint.

At the subsequent memory/service composition checkpoint, the resource VM refuses
an insufficient ancilla preparation bandwidth (`CAPACITY_NOT_ADMITTED`) and a
missing release (`ANCILLA_LEAK`). It validates the listing that reuses borrowed
qubits during a helper's internal idle gap and counts nothing for it; whole-call
ownership is a rule of the Python VM (`CALL_OWNERSHIP`), listed in the same
document. For a valid longer helper window, whose physical work completes at
3200 ns, the VM's run-time bound is the reserved return horizon of 4000 ns. These
are the cases of `ftq_vm/ocaml/test/cases/compact_boundary_memory.cases`. This
checkpoint does not turn the earlier restricted scheduler into a general symbolic
scheduler.

## Source contract clock transport

`ClockReturns.lean` exercises three new generic rules: `LocalContractClock` moves
the saved storage and opaque memory proofs together; `SourceServicesClock` moves
the full source layout and registry through sequences, loops and nested calls;
`SourceCompletionTransport` proves the original completion checker is invariant
under a uniform shift and remains true under a larger enclosing deadline. The
existing guarded clock framework remains separate and unchanged.

The private return proofs preserve exact leases: a prepared ancilla ready at
1000 ns becomes ready at `1000 + delta` ns; a magic output ready at 6000 ns becomes
ready at `6000 + delta` ns. Nested reservations retain their qubit peak and all six
service profiles. These are universal clock-transport results with fixed source
bindings and specifications, not universal reconstruction across caller scopes.

The independent VM checks shifts of 0, 137 and one billion nanoseconds, including
nested ancilla returns and explicit factory workspace release. It rejects use of
a returned ancilla one nanosecond early and a machine with only two qubits for a
three-qubit magic production contract (cases of
`ftq_vm/ocaml/test/cases/source_clock_transport.cases`).

The attempted all-count source assembler exposed another construction bottleneck:
reducing the typed source compiler inside a symbolic caller scope took several
minutes and over two GB even for the three-operation seed. That experiment was
stopped without a proof and retained only under `compiler/_scratch/resource-review/`.
It is excluded from the verified artifacts. The scope-transport checkpoint below
resolves this bottleneck for source services and completion by transporting a saved
closed contract across caller bindings and named specification fields, then applying
the clock and iteration rules. The full-admission checkpoint below adds ownership;
the failed construction is not counted as a certificate.

## Source contract specification transport

`SourceServicesFields.lean` now transports the canonical source layout and typed registry
when unrelated specification fields change. Each declared gadget and each saved registry
name must retain the exact results of its budget, private-return and six-axis service
profile readers. The new block keeps groups and actions by direct projection. Source
admission retains its actual memory ledger, machine capacities and all child reservations;
a changed program qubit bound requires a new inequality against the saved peak. The
original completion checker also transports, with its deadline kept explicit.

`FieldReuse.lean` reuses the saved nested ancilla preparation/release example for every
natural program runtime allowance `1100 + slack` ns. Its actual execution still ends
at 1100 ns with one qubit. The saved groups and final memory state are equal literally.
The theorem quantifies over every service axis and every time, so no service reservation
is lost when only the program allowance changes. A duplicate named bandwidth field is
formally rejected, and the VM additionally rejects a genuinely decreased ancilla bandwidth,
an incorrect private return count, a zero program qubit budget, and a 1099 ns runtime bound
(cases of `ftq_vm/ocaml/test/cases/source_field_transport.cases`).

That checkpoint completes specification-field transport with fixed source bindings
and machine. The following checkpoint adds scope extension; neither establishes
universal compiler correctness or a complete paper proof.

## Source contract scope transport

`ScopedSourceAdmission.lean` proves the original source service certificate and
completion check for every natural iteration count on both actual compiler outputs.
One closed local contract per machine is reused inside the actual globals and loop
locals. The example module builds in 27.5 seconds; the proof quantifies over `n`
without compiling a new callee resource proof for each iteration.

`BindingExtension` preserves exact first lookups of existing bindings. The generic
environment rules preserve operation meanings, returned leases, the caller memory
ledger, source layouts, typed registries and all six child service reservations.
Named specification transport adjusts the program allowance while retaining gadget
contracts. Clock and iteration rules then assemble the complete source service
certificate and the original completion check. These rules cover the existing
sequence, loop and call constructors with their explicit premises.

Closure is essential: an unbound duration that happens to evaluate to zero cannot
be treated as an explicitly supplied zero duration. Source layout evidence alone
does not establish call-span closure, so scope transport also requires the saved
completion evidence. `ScopeControls.lean` checks this distinction and rejects changed
first lookups. Callee formals shadow globals; caller loop locals cannot leak into
a callee unless passed as actual arguments.

Four scope tests exercise formal and loop counter shadowing, missing duration
rejection, and rejection of caller-local leakage.

This extension retains previously bound values. Arbitrary changed argument values,
general symbolic or guarded scheduling, universal QEC/SSA compiler correctness and
continuous idle protection remain open. The existing written upper and lower bounds
are unchanged; this checkpoint establishes neither a new lower bound nor optimality.
At that checkpoint, all-count ownership and the final canonical VM resource wrapper
were still missing. They are completed by the following integration checkpoint.

## Full admission for every count

`FullAdmission.written_resource_bounds` now binds the written machine, upper and
lower program specifications to full canonical VM admission for every natural count
on both compiler outputs. Ownership, service reservations, exact caller memory,
source completion, physical/protocol execution, parameter declarations and register
bounds are retained. SSA and the lower bound use the actual file environment.
The final assembly module builds in 18.5 seconds; it does not execute an expanded
resource interpreter for each iteration.

`SourceOwnershipClock` shifts the existing source ownership derivation through
sequences, loops and nested calls. It keeps complete footprints, half-open call
windows and the ordering of zero-duration releases. `OwnershipLoopAssembly` then
composes iterations from local safety and ordered interval bounds, avoiding a
comparison of every pair of calls. `ClosedEnvironmentResources` transports the
saved physical certificate into the actual caller environment, preserving the
final ledger, all six service axes, factory contracts and the authored budget.

The ownership assembler also accepts unused caller variables whose local decisions
reduce without those values. Its open-context branch uses the ordinary decision
proof term checked by the kernel; the closed-context path is unchanged. A positive
scope control and a rejected shared-input call pair exercise this change, alongside
the original ownership assembly regression.

New tests translate calls by 0, 137 and one billion ns: release at return is
accepted, release one ns early and use during an internal idle gap are rejected,
and disjoint calls still require enough gate slots and ancilla preparation
bandwidth. Lean additionally checks the release ordering at call entry.

The slow configuration has matching written lower and upper bounds of `2000*n` ns.
The fast bounds remain `1000*n` through `1200*n` ns; its lower bound is conservative.
These results complete the two closed-body loop families. General symbolic/guarded
scheduling, universal QEC/SSA compiler correctness, continuous positive idle
protection and complete paper proofs remain open.

## Check this example

Run the resource VM's tests from the repository root; this example's cases are
[compact_routing.cases](../../../ftq_vm/ocaml/test/cases/compact_routing.cases):

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
