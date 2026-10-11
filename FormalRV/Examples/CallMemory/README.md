# Full-call private memory

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Every file has explicit machine, gadget, and program contracts. The small machine values are test
assumptions. The expected numbers below were calculated before VM/Lean execution.

| Case | Physical peak | Reserved peak | Physical finish (ns) | Call horizon (ns) |
|---|---:|---:|---:|---:|
| borrowed_private | 3 | 4 | 2000 | 3000 |
| borrowed_private_reverse | 4 | 4 | 2000 | 3000 |
| overlap | 2 | 4 | 2000 | 3000 |
| touching | 2 | 2 | 3000 | 4000 |
| reverse_touching | 2 | 2 | 3000 | 4000 |
| outside | 4 | 6 | 4000 | 4000 |
| borrowed | 2 | 2 | 600 | 1500 |
| nested | 2 | 4 | 2000 | 3000 |
| loop | 2 | 4 | 3000 | 4000 |

`delayedPair` allocates two qubits for its first 1000 ns but reserves two private slots for its
whole 2000 ns call. Calls starting 1000 ns apart therefore reserve four. Touching calls reuse two
slots at return, including when the later call is written first. `outside` adds one data qubit and
one caller-owned ancilla to the four reserved slots. `borrowed_private` keeps two data qubits
live and reserves one private slot per call, so its reserved peak is four, not six. `borrowed` reserves no extra private slots.
`nested` requires four slots in the parent's own contract despite a physical peak of two. Three
loop trips have at most two active calls, so reserve four slots.

The Lean proofs read these actual text files, check physical/resource/source companions, prove
both observed peaks, and establish a reachable bounded state for every event prefix. Controls
reject a two-qubit machine, an understated program budget, and an understated parent budget.
Python also tests the one-nanosecond overlap at a return boundary. Existing CallStorage cases
cover transferred outputs and magic factory workspace; they use the same strengthened admission.

Run from the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

The cases of `ftq_vm/ocaml/test/cases/call_memory.cases` run the nine files. For eight of them
the resource VM's bounds are the reserved peak and the call horizon of the table. It refuses
`reverse_touching` (`CAPACITY_NOT_ADMITTED`: a reservation of 4 on the 2-qubit machine): where
the later call is written first it does not reuse the two slots at the shared return boundary,
a difference from the Python VM recorded in section 8 of
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md` (call storage held from first to last use).
It refuses the two-qubit machine for `overlap` (`CAPACITY_NOT_ADMITTED`), the understated
program and parent budgets (`PROGRAM_BUDGET`, `GADGET_BUDGET`), and a call that starts one
nanosecond before the return boundary of `touching` (`CAPACITY_NOT_ADMITTED`).

These are concrete schedule upper/admission proofs, not universal runtime lower bounds or a
quantum-correctness proof. The scheduler lower-bound examples remain in SystemScheduling.

## Physical refinement of active calls

`CallMemoryRefinement` connects each exported private reservation to every prefix of the canonical
local allocation interpreter. Source admission now carries the proof that the computed physical
local peak is no larger than the opaque reservation peak. The independent VM checks this relation
separately, reporting CALL_MEMORY_REFINEMENT if its two interpretations disagree.

The `borrowed_private` proof constructs a real canonical global run from two local prefix proofs
for every chronological weave with disjoint complete footprints. It constructs a physical ownership
snapshot, counts borrowed inputs exactly once, and inherits the actual source machine/program
limits. No successful global run is a premise. The theorem reuses `LifetimeInterleaving.run_weave`.

The reversed file changes only source order of the independent calls. At the shared 1000 ns
boundary it allocates the second private ancilla before releasing the first, so physical peak is
four rather than three. The reservation remains four. Lean also constructs that boundary weave
from local proofs and proves its exact peak of four. This witnesses why a caller cannot use the
printed physical peak of three as a bound across all permitted interleavings. It is not a universal
lower bound on optimal qubit usage: the original three-qubit physical ordering still exists.

`CallMixedExecution.Plan.execute` now extends physical construction through arbitrarily many
entries, internal/caller steps, and returns. `Constructed.lean` applies it to the complete
`borrowed_private` text program, including stepping the second frame while the first is active.
Its compositional bound is four reserved qubits; the VM observes three physical qubits and a
2,000 ns primitive completion, with reservations continuing until 3,000 ns. The construction
requires no whole-program physical-run premise. Automatic source-to-ordering-plan assembly and
general protocol-state composition still remain necessary for full refinement.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.CallMemory.Proofs
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
