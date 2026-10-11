# Guarded calls with fixed borrowed data ports

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

A call borrows every declared data port for its whole interval, including branches that never touch a port. Two callers cannot become disjoint merely because one branch skipped its operations. These handwritten fixtures isolate named-port ownership and resource reservations.

## Current evidence boundary

The earlier checkpoint below names proof files that are no longer present: `Surface25CanonicalEpoch.lean`. Those claims do not provide a current certificate.

Current local source: [Assembly.lean](Assembly.lean), [Clock.lean](Clock.lean), [Epoch.lean](Epoch.lean), [EpochResources.lean](EpochResources.lean), [EpochSource.lean](EpochSource.lean), [Hierarchy.lean](Hierarchy.lean), [HierarchyChildren.lean](HierarchyChildren.lean), [HierarchyResources.lean](HierarchyResources.lean), [Interface.lean](Interface.lean), [Opaque.lean](Opaque.lean). See [the directory](./) for the remaining modules. File presence is an inventory check, not a fresh proof build.

## Check this example

The local [Resources.lean](Resources.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.GuardedNamedPorts.Resources
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.
Use the current source inventory and checks above for present evidence.

These hand-authored SysProg inputs isolate a boundary rule: a gadget borrows every declared
data port throughout its full call, including branches that never touch that port.
They are system-level tests, not outputs certified against a QEC source.

The caller measures data[0], decodes c[0], and calls batch(1,0,2). Batch calls optional(1,0)
and optional(2,0) sequentially. Each optional call reads the decoded selector, then either
applies H or skips it. An independent caller H on data[3] overlaps the batch reservation.
The global n=0 must not override the batch's actual n=2. There are four conservative
syntactic paths; actual quantum record correlations can restrict which paths occur.

| Quantity | fast.sysprog | slow.sysprog |
|---|---:|---:|
| Physical H | 125 ns | 275 ns |
| Measurement | 300 ns | 1,100 ns |
| Decode | 2,000 ns | 7,000 ns |
| Selector read | 250 ns | 800 ns |
| Classical capacity | 4 bits/us | 2 bits/us |
| One optional call span | 1,000 ns | 1,600 ns |
| Batch start | 2,300 ns | 8,100 ns |
| Latest physical finish | 3,675 ns | 10,775 ns |
| Written reservation upper bound | 4,300 ns | 11,300 ns |
| Written, Lean-proved lower bound | 2,000 ns | 7,000 ns |
| Initial and peak physical qubits | 4 | 4 |

The selector transfers one bit. Integer reservation rates are ceil(1000/250)=4 and
ceil(1000/800)=2 bits/us. Each rate is charged throughout that instruction's half-open
window. The Python guard-path analysis derives stronger causality floors of 2,300 and 8,100 ns.
Those stronger values are audit evidence; the Lean theorem proves the written decoder
latency floors for every admitted retiming/reordering with the same instruction payloads.
No scheduling optimality is asserted.

`Interface.lean` reads both files, their machine blocks and their symbolic resource clauses.
Automatic assembly finds a two-port parent interface, the one-port child interface, their
written budgets and their source scopes. One potential inventory proves historical SSA for
all source paths. This inventory is not treated as a physical execution or return state.

`Resources.lean` decomposes the actual parsed source into its two local guard choices and
reifies each exact path. It proves physical resource admission and both written bounds on
the two machines. A separate witness proves the all-skipped source path is inhabited, and
shows that both unused ports remain in the inferred interface. This small finite audit uses
eight machine/path checks; exhaustive enumeration is not the strategy for large proofs.

The resource VM validates both files with the written reservation upper bounds, 4,300 and
11,300 ns, and four qubits. It refuses a reduced parent qubit budget (`GADGET_BUDGET`), a
reduced gate capacity, classical capacity or decoder count (`CAPACITY_NOT_ADMITTED`), and
capture of a caller's loop variable in a callee specification (`UNBOUND_PARAMETER`). It
validates either file with the external H changed to data[1] and counts nothing for it, and it
validates the fast file without the decoding and counts the selector bit in the report-only
finding `read_before_decode` of `protocol_findings`. Full-window ownership of a borrowed port and
decoding before a read are rules of the Python VM (`CALL_OWNERSHIP`, `DECODE_REQUIRED`), listed
in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These are the cases of
`ftq_vm/ocaml/test/cases/guarded_named_ports.cases`. Routing, ancilla and factory parameters are
explicit but these particular fixtures do not execute those services; the broader regression
suite covers them.

`../GuardedInstrument/InferredCalls.lean` separately uses the new automatic named-call
assembly to seal the already-proved sense and nested batch state/service contracts. It
reuses those local proofs instead of rerunning their bodies at the caller.

Run from the repository root:

```text
python -m ftq_vm.guard_paths FormalRV/Examples/GuardedNamedPorts/fast.sysprog
python -m ftq_vm.guard_paths FormalRV/Examples/GuardedNamedPorts/slow.sysprog
dune runtest --root ftq_vm/ocaml
```

The prior 109,389-operation component certificate is imported without rebuilding it. This checkpoint
does not complete general guarded scheduling/proof synthesis, continuous idle protection,
universal QEC compiler quantum/SSA correctness, or any complete paper resource proof.

At the next checkpoint, `Opaque.lean` proves immediate caller admission using
the existing `CallMemory` ledger: the caller's three primitives surround one opaque batch
reservation. Both borrowed ports remain unavailable for the whole batch window, including
the all-skipped path. Lean also rejects overlap on an unused borrowed port and reduced
gate/classical capacities. Admission uses the existing verified service sweep and converts
its result to the canonical reservation theorem covering all six service axes at every time.

`GuardedBoundarySource.lean` supplies a structural planner for sequences, guards and counted
loops. Its call callback must provide one fixed interface, a return-count contract and a
proved implementation for every permitted path; it cannot substitute a flattened caller
block for a call. `GuardedNamedBoundary.lean` binds that family to the actual gadget table,
argument snapshot and written resource fields. `Assembly.lean` builds the parsed caller
using this named family without reopening the batch body. A missing family is rejected.

`GuardedBoundaryResources.lean` joins immediate caller admission with separately proved
physical/protocol execution through the canonical resource certificate. The example proves
that every actual source path has an admitted boundary block, the written physical upper
bound, and a lower bound for every admitted retiming/reordering with the same instruction
payloads. This theorem selects the explicit example blocks by source choices; it does not
yet synthesize admission for arbitrary blocks returned by the structural planner.

This extension verifies the root caller boundary. Its call leaf does not yet carry recursive
admission evidence for all descendant gadget boundaries. The VM audits those descendants,
and the earlier nested example has separate local composition proofs, but a general recursive
connection remains open. The joining theorem also deliberately requires a separate physical
execution proof. These finite examples do not establish universally quantified contract
synthesis, general optimized guarded scheduling, continuous idle protection, universal
QEC compiler correctness or any of the three complete paper resource conclusions.

The recursive extension completes the missing descendant connection for these two files.
`HierarchyChildren.lean` saves each optional gadget's local
physical, protocol and boundary proofs. `Hierarchy.lean` retains both child receipts inside
the batch and then retains that batch receipt at the root. Every receipt checks the canonical
memory peak, complete child service windows, containment of full child footprints, and returned
qubit identities against the actual local physical result. Immediate children are charged once
at each level; their internal reservations are not added again to the caller's charge.

`GuardedBoundaryHierarchy.Layout` requires this evidence at each actual source call, including
its resolved name, arguments, resource clause, source body and decreasing call fuel. Replacing
that call with its flat instruction list cannot satisfy the call constructor. The generic
`GuardedHierarchyPlanning.from_plan` rule reuses the existing structural planner for sequences,
guards and counted loops, with recursive contracts supplied at call leaves. Its `Leaves` premise
is a quantified proof obligation, not an inference procedure for missing gadget contracts.

`HierarchyResources.every_path_resources` joins the complete recursive hierarchy with the same
root admission and physical resource certificate for every conservative source path on both
machines. The written upper/lower bounds in the table remain unchanged. The all-skipped path
is explicitly inhabited and admitted. The resource VM refuses two overlapping children
borrowing the same skipped port (`LOOP_BORROW_OVERLAP`) and a child service profile exceeding
the parent's profile even when its gates are skipped (`GADGET_PROFILE_NOT_ADMITTED`). It
validates the files in which idle private child workspace exceeds the parent's budget, and
counts nothing for them in `protocol_findings`; that budget rule is the Python VM's
(`GADGET_MEMORY_BUDGET`), one of those listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These are the cases of
`ftq_vm/ocaml/test/cases/guarded_hierarchy.cases`.
Lean separately checks the overlap rejection and the private-workspace peak of three qubits
against the parent's two-qubit budget.

The generic recursive relation supports arbitrary finite nesting, but automatic synthesis of
its local contracts and receipts remains open. The concrete hierarchy is assembled explicitly;
arbitrary registry integration and automatic enclosing-scope admission still need work. The
physical/protocol proof remains a separate premise of the generic resource joining rule.
General symbolic scheduling, end-to-end scalability, continuous idle protection, universal
QEC quantum/SSA compiler correctness and all three complete paper resource proofs remain open.

The next extension reuses a saved recursive gadget family by name, evaluated arguments and
absolute start time. `GuardedNamedTransport` transports the
named certificate to any explicitly closed caller scope with that same normalized key. Its
interface, budget, service profile, return count and physical potential are preserved exactly.
`GuardedRecursiveRegistry` connects this reuse to the existing structural source planner and
source audit, requiring recursive contracts only at the registered call sites. Neither lookup
nor caller assembly rechecks a registered gadget's body or reconstructs its child receipts.

The actual files `scoped_fast.sysprog` and `scoped_slow.sysprog` replace the original root call
with a one-iteration caller loop at i=3 and arguments (i-2,0,i-1). Their machines, gadget tables,
witnesses and written upper/lower bounds are formally checked against the original files.
`Registry.lean` assembles their recursive source contracts automatically from the saved parent
family. Missing contracts, changed arguments, changed starts and unbound arguments are rejected.
An additional accepted call uses an offset plus `2 us` for the same absolute nanosecond start.

`GuardedExactRebinding` preserves exact boundary entries when moving a call between equivalent
scopes. `RegistryResources.lean` uses this rule to reuse the original caller admission and physical
certificate, retaining all descendant ownership, workspace and service obligations. It also
transfers the existing all-path SSA proof. The table's bounds remain unchanged; no optimality
claim follows from this caller rewrite. The causal floors of the Python guard-path analysis remain
stronger than the written, proved decoder-latency floors.

`RegistryExecution.lean` separately proves equality of the actual branch-sensitive executor for
every leaf algebra, quantum payload type and call fuel. This preserves record outcomes, branch
order and failures, rather than relying on resource-event equality to establish execution equality.
It certifies this specific caller rewrite, not arbitrary quantum reordering or external QEC lowering.

The Python guard-path analysis admits all four conservative paths of each scoped file, and the
resource VM validates both with the bounds of the original files (4,300 and 11,300 ns, four
qubits; cases of `ftq_vm/ocaml/test/cases/guarded_registry.cases`). The independent Lean import
also checks the saved symbolic example and the 109,389-operation component certificate without
rebuilding that component.

The registry still receives proved local families. It does not synthesize missing proofs for new
work/time parameters, and lookup uses a linear list. Counted loops are still instantiated by the
source planner and audit. The scoped example reuses its exact existing caller entries; automatic
admission of arbitrary newly assembled enclosing scopes remains open. General symbolic optimized
scheduling, continuous idle protection, universal compiler correctness and the three full paper
proofs therefore remain unfinished.

The next checkpoint extends local reuse to every nonnegative time shift. `SystemPathClock` proves
that the actual source language and potential inventory translate through guards, loops and call
fuel with unchanged lexical environments. `GuardedCallClock` reuses the canonical execution and
readiness rules to move a complete guarded implementation. It preserves the exact local peak,
full borrowed/private footprint, private slot count, returned identities/count and all six service
loads. Canonical borrowed inputs still start ready at zero; the saved shifted lifetime run is
transferred by the existing readiness equivalence rather than rerun. Protocol readiness moves
explicitly with the call and must still be supplied by its caller.

`GuardedNamedClock` also transports the inferred interface, source inventory and named resource
fields. One saved local family now supplies all later epochs. `Clock.lean` applies this rule to
the two machine profiles and connects the delayed calls to the ordinary source planner. It
separately proves SSA preservation and that the existing lower-bound theorem's candidate domain
is unchanged by the chosen delay. No added delay is inserted into the causal lower bound.

| Delayed source | Added delay | Latest physical finish | Written upper | Written lower | Peak |
|---|---:|---:|---:|---:|---:|
| epoch_fast.sysprog | 137 ns | 3,812 ns | 4,437 ns | 2,000 ns | 4 qubits |
| epoch_slow.sysprog | 10,003 ns | 20,778 ns | 21,303 ns | 7,000 ns | 4 qubits |

The latest physical finish is the largest finish over the guard paths, as the Python guard-path
analysis computes it. The resource VM validates both delayed sources; its run-time bounds are
the written upper bounds, 4,437 and 21,303 ns, with four qubits. Shifted by 137 ns, the 25
existing single-parameter cases keep their service peaks under the resource VM, and each shifted
parameter violation is still refused, including variable-size bandwidth requests. The resource
VM validates the delayed guarded sources without the decoding, counting the selector bit in the
report-only finding `read_before_decode`, and with overlapping borrowed ports, counting nothing;
both are refused by the Python VM (`DECODE_REQUIRED`, `CALL_OWNERSHIP`), under rules listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These are the cases of
`ftq_vm/ocaml/test/cases/guarded_clock.cases`. The stronger causal floors of the Python
guard-path analysis remain 2,300 ns and 8,100 ns.

The new files have complete VM admission. Their Lean results establish input binding, local call
families, source assembly and invariant lower-bound domains; they do not yet establish complete
admission of the delayed whole programs. At that checkpoint, translating recursive child
receipts and the enclosing caller memory proof remained open. The original full-file certificates
remain unchanged. Time translation also does not justify quantum evolution through added idle
time, optimize a schedule, synthesize changed-work families, or close universal QEC correctness.

The next checkpoint closes that recursive receipt and caller memory transport step. Exact private
return leases now move with their ready times. The canonical caller memory certificate preserves
the stable ordering of primitive, enter and leave events, including shared timestamps and
zero-duration calls. Parent receipts and caller admission reuse their existing proofs, retaining
the peak qubit count, full borrowed ports, idle private slots and all six service reservations.

`GuardedEpochRegistry` resolves one saved recursive family at any later start with the same
evaluated arguments. It invokes the existing source planner and audit; child resource proofs
are transported rather than reconstructed. `Epoch.lean` establishes recursive source assembly
for both actual delayed files, plus boundary layouts and admission for every uniform later
epoch of the original source. Earlier starts, changed arguments and unbound arguments are
explicitly rejected. The previously proved lower-bound candidate domain remains unchanged.

The added controls move all existing GadgetServices positive cases by 137 ns and 10,003 ns,
preserving private workspace, physical completion, reservation horizons and service peaks.
They reject each deficient factory service axis and a parent budget below its child reservations.
The independent Lean import also checks the saved 109,389-operation component certificate.

At that checkpoint the actual delayed files still needed the whole-source physical/protocol join;
recursive source assembly and boundary admission alone are not that certificate. Registry lookup
remains linear, counted loops still instantiate, and changed-work families need their own proofs.
General optimized symbolic scheduling, continuous idle protection, universal executable QEC/SSA
correctness and all three full paper resource proofs remain open.

The following checkpoint closes the whole-program resource/protocol join for both delayed
files. `CanonicalClock` reuses the existing earlier-clock protocol rule and lifetime readiness
equivalence to start from the canonical initial state. It preserves exact peak qubits, final
ownership and record/route effects. The empty trace keeps its initial clock and has no invented
completion time. `GuardedEpochResources` joins this execution with the saved opaque admission.

`EpochSource.lean` links the actual root timestamp syntax to the transported nested entries.
`EpochResources.lean` proves, for every conservative source path, recursive gadget boundaries,
caller admission, physical/protocol admission, SSA, register bounds, the written upper bound
and a lower bound over independently admitted candidate schedules. All source paths have
explicit inhabitants. Machine/program inputs are bound by `Clock.written_inputs`; a separate
proof binds every named gadget specification in the actual delayed files. Parameter witnesses
and declared register widths are checked as well. Both files retain the bounds in the table above.

New controls remove an allocation, a release, a route and a decoding at three epochs. The
resource VM refuses the missing allocation (`USE_BEFORE_ALLOCATION`) and the missing release
(`ANCILLA_LEAK`) at each epoch. It validates the listings without the route and without the
decoding and counts them in the report-only findings `gate_without_route` and
`read_before_decode` (with `syndrome_never_decoded`). A zero-trip call loop keeps a zero
completion horizon. The resource VM also validates both delayed guarded files when their chosen
upper horizon is written as the lower bound, and counts nothing for them. Routes, decoding
before a read and lower-bound evidence are rules of the Python VM (`ROUTE_REQUIRED`,
`DECODE_REQUIRED`, `LOWER_BOUND_UNSUPPORTED`), listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These are the cases of
`ftq_vm/ocaml/test/cases/canonical_clock.cases`.

`CanonicalVerifiedClock` transports an arbitrary saved strict physical certificate without
replaying its operations. `Surface25CanonicalEpoch.lean` applies it to the saved 109,389-operation
component at every nonnegative epoch. The resulting physical peak is exactly 1,133 qubits and
completion is `4455675 + delta` ns; the 3,969,000 ns routing-work lower bound is unchanged. All six
physical service bounds hold at every time. The large module built in 26.35 seconds using the
saved memory proof. A separate VM run of a 137 ns delayed copy took 5.58 seconds and returned
1,133 physical/reserved qubits, completion 4,455,812 ns, and the same lower bound.

That large result is a physical certificate family for an engineering component. A newly authored
large delayed source still needs its source ownership/completion binding; the original parsed
component certificate remains available unchanged. These results preserve an existing schedule
and fixed actual arguments. They do not optimize a schedule or synthesize changed-work gadget
families. Continuous idle/noise protection, general scalable symbolic scheduling, universal
executable QEC/SSA compiler correctness, parser certification and the three full paper resource
proofs remain open.

</details>
