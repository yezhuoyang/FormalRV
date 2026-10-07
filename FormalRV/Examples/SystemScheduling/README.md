# Scheduling and universal lower bounds

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These 26 small files are OCaml scheduler output. Every file declares its machine and program
budget; every retained gadget has a named resource specification. `expected.json` records the
hand calculations authored in `compiler/test/resource_schedule.ml`. The independent Python VM
does not import that compiler or Lean. `Proofs.lean` reads the actual files, checks canonical
resource admission in Lean, and proves the hand observations without using VM results as premises.

The numbers describe an artificial physical test machine, not a fault-tolerant hardware estimate.
`reset_ns = 1000 ns` includes preparation; bandwidth remains reserved until preparation completes,
and the qubits remain allocated until explicit release. There is no `cycle_ns` or `factory_tiles`.

| Example | Peak qubits | Completion (ns) | Hand calculation |
|---|---:|---:|---|
| parallel_gates | 4 | 200 | Four 100 ns gates, two gate slots |
| gate_capacity | 4 | 400 | The same gates, one slot |
| dependency_chain | 2 | 200 | Two successive uses of data[0], alongside data[1] |
| parallel_preparation | 4 | 1100 | Two disjoint two-qubit preparations, then parallel H gates |
| preparation_bandwidth | 4 | 2100 | Preparation bandwidth 2 qubits/us serializes the requests |
| live_qubit_capacity | 2 | 2200 | The second request waits for explicit release |
| parallel_routing | 4 | 1200 | Two routes in parallel, followed by two CNOTs |
| routing_bandwidth | 4 | 2200 | Routing capacity admits only one two-qubit route at a time |
| parallel_readout | 2 | 2300 | Parallel 300 ns measurements and 2000 ns decodes |
| decoder_capacity | 2 | 4300 | One decoder serializes the two jobs |
| classical_bandwidth | 2 | 2600 | Both measurements finish by 600 ns, then parallel decodes |
| parallel_magic | 6 | 6000 | Prepare two outputs; run two factories with two workspace qubits each |
| factory_capacity | 4 | 11000 | One factory slot; release its workspace before the next job |
| disjoint_calls | 2 | 1000 | Two independent, retained 1000 ns calls |
| shared_call_exclusion | 1 | 2000 | The same borrowed qubit requires disjoint whole-call intervals |
| private_calls | 4 | 1100 | Two calls, each with two private ancillas |
| private_call_capacity | 2 | 2200 | Only one private call frame fits |
| returned_preparation | 2 | 1100 | Two returned ancillas, then parallel H gates and explicit caller release |
| returned_capacity | 1 | 2200 | One physical slot; a returned output stays live until caller release |
| returned_magic | 6 | 6100 | Two factories release workspace and transfer outputs, then parallel H gates |
| recycled_private_parallel | 2 | 2000 | Two calls reuse one private slot each; previously 4000 ns |
| recycled_private_capacity | 1 | 4000 | One slot still serializes the whole calls |
| nested_recycled_private | 2 | 4000 | Recursive one-slot summaries; previously 8000 ns |
| bounded_loop | 4 | 200 | Four constant loop trips on distinct qubits, two gate slots |
| compiled_prepare_two | 2 | 1100 | QEC allocation/preparation lowered through Rules2; both H gates overlap |
| compiled_prepare_five | 5 | 1300 | QEC preparation, then three rounds of at most two H gates |

The last two fixtures exercise the real `Rules2.compile` entry point, including physical lowering,
loop expansion, and release insertion. Their `.qec` files show the AST inputs constructed by the
OCaml test. Their sibling `.machine` files record the supplied machine and factory assumptions.
They are not evidence of an OCaml `.qec` text parser: the existing OCaml entry point
consumes a QEC AST, and the production CLI obtains that AST through its QPPM frontend.

## What the lower bounds prove

Eight files have matching universal runtime lower bounds in `Proofs.lean`: `parallel_gates`,
`gate_capacity`, `dependency_chain`, `parallel_routing`, `bounded_loop`,
`compiled_prepare_two`, `returned_preparation`, and `returned_magic`. Their concrete feasible schedules attain those bounds, establishing
optimal runtime under the stated machine and scheduling semantics. Optimality is not claimed for
the remaining eighteen files.

`CausalLowerBounds.lean` derives finish-before-use directly from the canonical lifetime
interpreter, including across unrelated operations, releases, and reallocations.
`SourceScheduleBounds.lean` assigns immutable IDs to every source occurrence and allows every
start time to change and independent occurrences to reorder. Named qubit/record streams retain
their source order; a dependency path uses the machine's instruction durations, never the source
timestamps or printed loop periods. Generic path and uniform repeated-use theorems are kernel
checked. Existing canonical service-work inequalities supply independent capacity lower bounds.

`ParametricLoop.lean` proves that the actual loop syntax expands to its trace for every natural
iteration count `n` and every printed period. Every legal retiming takes at least
`n * gate1q_ns`. This includes zero iterations and a zero printed period; the latter is a source
schedule choice, not permission to execute overlapping uses of the same qubit.

## Scheduler and audit scope

[resource_schedule.ml](../../../compiler/lib/legacy_r2/resource_schedule.ml) tries three event-driven list schedules, using critical-path,
source-order, and duration priorities, and selects the shortest result. Dependencies cover every
named quantum and classical stream. Live qubit capacity and all six shared services constrain
placement. Zero-duration releases can enable later allocations at the same timestamp. Calls remain
atomic to this pass: their entire footprint is exclusive, private identities are conservatively
reserved throughout the call, and service peaks are reserved over the full span.

This search currently handles closed finite regions, including bounded loops and calls whose
arguments and footprints can be resolved. Symbolic regions, guards, recursive calls, oversized
expansions, and opaque operations retain their input schedule with an explicit diagnostic comment.
The compiler does not silently instantiate a parametric source using its witness, and does not
claim global optimality from trying three heuristics. Universal quantum correctness of this
OCaml pass remains a separate proof obligation; tests check payload multiplicity and named streams.

The Lean upper certificates still validate expanded primitive execution. The VM additionally
checks named gadget budgets and ownership transfers. All retained gadgets in these fixtures now
have complete six-axis service profiles. Both Lean commands require source ownership, return,
and service certificates. Full-call service checks retain every nested reservation even when
primitive work is idle. The OCaml scheduler honors declared reservations and refuses missing or
under-declared profiles. Source-call admission now checks local qubit budgets, full-call private memory, and returned
ownership through the shared CallMemory/SourceServices framework. A complete compositional
refinement theorem for physical ownership and protocol state remains open. Positive idle-maintenance,
runtime branch semantics, general symbolic scheduling, and complete DJ/Shor certificates remain
open. The examples establish physical resources/protocol, not stabilizer quantum correctness.

From the repository root:

```powershell
python -m unittest ftq_vm.test_scheduling_audit ftq_vm.test_sysprog
python -m ftq_vm.audit --suite SystemScheduling --lean --report compiler/_scratch/resource-review/SCHEDULER_RESOURCE_AUDIT.json
```

The combined audit checks 26 VM/hand pairs and clean Lean declarations, including source completion,
the eight matching lower bounds, and the parametric source proof. It hashes the inputs listed in its report before and
after verification and refuses a changing snapshot. Fresh Lean elaboration is required because
Lake alone does not track external `.sysprog` file dependencies. The mutation tests reduce every
capacity, move a use before preparation finishes, shorten a program budget, and overlap calls
inside an otherwise unused gadget interval; those inputs must be refused.

Returned allocations now remain live in the OCaml scheduler after a gadget returns. The caller
must release them explicitly. The scheduler checks the declared transfer count and its unit,
and follows local allocation events in chronological order, including a release followed by
reallocation of the same private identity. Nested transfers propagate to the parent. Releasing a
borrowed identity is refused. Full-call footprints and service reservations remain exclusive.

The returned_preparation and returned_magic examples have matching universal source-path lower
bounds of 1100 ns and 6100 ns. Their costs use physical preparation, production, and gate durations;
printed timestamps and declared runtime upper budgets are not lower-bound premises. Alongside the
six existing examples, these establish eight small optimal schedules under the stated machine.
returned_capacity has a checked upper schedule of 2200 ns; this suite does not yet prove its tight
capacity-dependent lower bound. The general search remains heuristic. It retains the union of private identities for full-call
exclusion, but now reserves only the recursively summarized private peak for capacity. The
three recycling examples test this distinction without exposing internal idle gaps to callers.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.SystemScheduling.Proofs
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
