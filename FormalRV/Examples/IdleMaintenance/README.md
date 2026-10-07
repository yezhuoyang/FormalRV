# Explicit maintenance and nested execution composition

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These small programs maintain the `+XXXX` and `+ZZZZ` checks of a [[4,2,2]] block, accounting for repeated extraction, decoder readiness, and workspace. Saved faster schedules illustrate feasible upper bounds. The retired optimality/alternative-contract modules below are not current certificates.

## Current evidence boundary

The earlier checkpoint below names proof files that are no longer present: `AlternativeContracts.lean`, `AtomicDecodeOptimal.lean`, `BoundedDecode.lean`, `BoundedDecodeQuantum.lean`, `BoundedDecodeScheduled.lean`. Those claims do not provide a current certificate.

Current local source: [Composition.lean](Composition.lean), [Controls.lean](Controls.lean), [Proofs.lean](Proofs.lean). File presence is an inventory check, not a fresh proof build.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.IdleMaintenance.Proofs
python -m unittest ftq_vm.test_idle_maintenance
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.
Use the current source inventory and checks above for present evidence.

These text programs maintain the two declared checks `+XXXX` and `+ZZZZ` of a
`[[4,2,2]]` block. They test resource and protocol execution, not quantum-state
correctness or a logical error-rate guarantee. No positive case contains `idle_extract`.

Every check prepares a named ancilla, completes routing before its controlled gates,
measures a fresh syndrome record, explicitly releases the ancilla, and decodes the
record. `maintain` loops over `maintainRound`, which calls `checkX` and `checkZ`.
All four gadgets have named resource specifications; every file has a machine and
program specification with explicit units.

## Hand calculations

One X check takes `1000 + 100 + 1000 + 4*200 + 1000 + 2000 = 5900 ns`.
One Z check takes `1000 + 1000 + 4*200 + 1000 + 2000 = 5800 ns`.
The chosen schedule therefore takes `11700 ns` per decoded round. These are concrete
schedule costs, not claims that every possible schedule needs this much time.

| File | Rounds per block | Blocks | Peak physical qubits | Completion |
|---|---:|---:|---:|---:|
| `one_round.sysprog` | 1 | 1 | 5 | 11700 ns |
| `three_rounds.sysprog` | 3 | 1 | 5 | 35100 ns |
| `parallel_nested.sysprog` | 2 | 2 | 10 | 23400 ns |
| `staggered_nested.sysprog` | 2 | 2 | 10 | 25400 ns |

The staggered case starts its second call at 2000 ns. Four borrowed data qubits
stay allocated per block. Only one private extraction ancilla is live per block
at a time. Fresh virtual ancilla names across rounds do not accumulate live space.
Borrowed data is charged once, including through all three call levels. The parallel
case has fourteen call occurrences but still reserves only ten physical qubits.

The machine provides 1000 ns ancilla preparation and routing, 100/200 ns physical
gates, 1000 ns measurements, and 2000 ns decoding. A one-qubit preparation reserves
`ceil(1000*1/1000) = 1 qubits/us`; a route covering the ancilla and four data qubits
reserves `5 qubits/us`. Measurement traffic reserves `1 bits/us`; decoding one bit
over 2000 ns also reserves `1 bits/us` under the conservative integer-rate model.
Rates are summed on overlapping half-open intervals. Batch operands become ready
at completion, not partway through their service interval.

Each opaque maintenance call reserves one decoder for its entire declared span.
The staggered case's actual decoder jobs do not overlap, but the calls' decoder
reservations do overlap. Both the VM and the final Lean source certificate must
therefore require two decoders. This is the intended cost of encapsulation.

## Proof path

`Proofs.lean` reads the actual files and checks physical execution, named budgets,
source completion, ownership, recursive memory, and service reservations. It also
checks the hand observations and that no opaque idle operation was substituted.

`Composition.lean` independently reads `parallel_nested.sysprog`. Its leaf proofs
check individual round transformers. The left call uses `ExecutionIterations.iterations`
and the right call uses `ExecutionComposition.sequential`; each passes exact returned
leases, records, and routes to the next invocation. `ChronologicalMerge.weave` supplies
the occurrence-preserving merged order. `ExecutionComposition.parallel` constructs
the global lifetime and protocol runs from the local proofs and disjoint footprints.
It does not take a checked global run as a premise.

The final `complete_source_certificate` has type `ComposedSourceResources.Certificate`.
It includes the composed physical resource certificate and the mandatory source
completion, ownership, and recursive reservation companions. Its reusable conclusions
include physical and reserved service capacity at every instant, the authored upper
qubit/time budget, and completion of nested returns and loop events.

The generic framing, interleaving, repetition, and sequential/parallel rules are
unbounded in trace length, iteration count, and composition depth. Concrete text
instances still supply source linkage, footprints, local contracts, and boundary
states. Automatic extraction of arbitrary mixed entry/internal/return/caller plans
from every `SourceServices.Layout/Trips` remains separate work.

## Independent audit and invalid controls

From the repository root:

```text
python -m ftq_vm run-sysprog FormalRV/Examples/IdleMaintenance/parallel_nested.sysprog --json
python -m ftq_vm.audit_composition --lean --report compiler/_scratch/resource-review/COMPOSITION_AUDIT.json
```

The audit freshly elaborates all proof files, requires every `#verify_clean` gate,
runs the independent VM and Python regressions, and checks source hashes before
and after validation. VM output is never a Lean proof premise.

The current `COMPOSITION_AUDIT.json` checkpoint is PASS: 20 generic composition rules,
47 clean example/control declarations, four positive programs, seven negative controls,
and 126 Python tests. All 266 recorded input hashes were rechecked after the run.
The separate OCaml scheduler regression passed its 26 cases in `composition-compiler.log`;
this audit does not claim a new compiler correctness theorem. Recheck hashes before
using the report after further edits.

Seven controls remove decoding or release, start a controlled gate before routing
completes, overlap calls sharing data or records, or reduce decoder capacity. The
`hidden_decoder_gap` control fails only at whole-call reservation admission; its
physical decoder peak alone would misleadingly appear sufficient. `Controls.lean`
retains ownership and service companions as well as the physical checker.

Current R2 replaces the legacy count-only idle paths with addressed checks and
explicit physical operations; see `../CompiledMaintenance/README.md`. Canonical
admission still refuses executable count-only idle instructions. These finite
examples do not establish a continuous-protection insertion policy, universal
compiler quantum correctness, or complete DJ/Shor resource bounds.

## Compiler-emitted bounded decoder jobs (2026-09-11)

`bounded_decode.sysprog` is actual `Rules2.maintain_block` output followed by the compiler's
retirement pass, with symbolic round count and witness 5. It maintains the declared [[4,2,2]]
code with +XXXX/+ZZZZ checks. Each round costs 7700 ns before decoding. At 2 bits/us and
2000 ns decoder latency, one job can read four records, hence two complete rounds. The five
rounds require batches [2,2,1], finishing at 44500 ns with five live physical qubits.

`bounded_decode_scheduled.sysprog` is the compiler scheduler's output for a concrete five-round
input. Decoder starts are 15400, 30800 and 38500 ns; completion is 40500 ns with the same
five-qubit peak. Both files retain all ten measurements and ten explicit ancilla releases.
The scheduled file's authored 44500 ns budget is satisfied by its stronger 40500 ns observation.
40500 ns is a concrete upper bound; global schedule optimality is not asserted.

`BoundedDecode.lean` and `BoundedDecodeScheduled.lean` provide the standard whole-source,
resource, service, SSA and retirement certificates. `BoundedDecodeQuantum.lean` checks the
actual extraction circuits against the shared code declaration and applies the existing
ideal codespace-preservation theorem, including every outcome. It identifies all remaining
operations as decoder jobs. This is not a proof of noisy decoding or of every QEC lowering.

[DecodeBatching.lean](../../QParamSpecSys/Machine/DecodeBatching.lean) proves symbolic batch/record uniqueness, bandwidth admission,
maximal complete-round batch size, and refusal when one complete round cannot fit. Its
subtraction-based formulas agree with the emitted natural arithmetic. The OCaml implementation
also refuses integer overflow. Production contexts receive capacity from the mandatory machine
declaration; all gadget compilation contexts receive it too.

Reproduce the independent checks with `python -m unittest ftq_vm.test_decode_batching -v`.
They cover zero through nine rounds, partial tails, reduced capacities, varied decoder latency,
missing protocols, overlapping decoder jobs and actual optimized output. Sparse quantum replay
preserves an encoded state entangled with a spectator and detects a missing check gate.

The batching fix covers compiler-inserted maintenance. Explicit source `Decode` lowering is a
separate path and is not automatically batched by this change. Fully symbolic scheduling,
guarded resource admission and universal QEC/SSA compiler correctness remain open.

## Atomic source decode and matching upper/lower bounds (2026-09-11)

The separate explicit source decode now receives an atomic bandwidth check whenever its input
size is statically known. A coupled decoder problem is preserved as one job; partitioning it
requires an algorithm-specific equivalence contract. Oversized known bands are refused with
the input size, bandwidth, latency and maximum allowed size. Symbolic bands retain the existing
parametric syntax and require resource admission at their instantiation.

[SystemDecode.lean](../../Compile/System/Physical/SystemDecode.lean) validates the exact source round count and ordered input keys,
including register namespace, against the existing strict executable leaf reader. It proves
the canonical operation accepted for arbitrary source expressions under explicit nonempty,
positive-round premises. Accepted operations preserve the ideal quantum state and record values;
the protocol theorem requires every source input ready. The bandwidth equivalence uses actual
record count and is independent of the chosen start time.

`atomic_decode.sysprog` contains four measurement producers and actual lowering of
`decode rounds=2 c[7,11)`, with a 6000 ns initial schedule. The compiler's optimized
`atomic_decode_scheduled.sysprog` runs two measurements at a time and finishes in **4000 ns**.
`AtomicDecodeOptimal.lean` proves this upper bound and a matching lower bound for every
independently admitted ordering/retiming of the same instructions, as well as the four-qubit
floor. The classical work is 8000 bits/us·ns and capacity is 2 bits/us. This establishes optimal
time for these instruction occurrences on this machine, not optimal compilation of an algorithm.

The independent VM agrees. A deliberate dropped classical input remains resource-admissible
but fails the Lean source-link check; resource admission alone is not source correctness.
The full checkpoint passed 407 VM tests and the OCaml regression suite. These atomic rules do
not assert equivalence between a coupled source decoder and independently decoded batches,
noisy decoding correctness, or universal whole-compiler correctness.


### Opaque alternatives with a shared service envelope (2026-09-11)

[AlternativeServices.lean](../../QParamSpecSys/Services/AlternativeServices.lean) adds symbolic families of locally certified service
implementations. Each family exposes one full-window reservation. The binary constructor derives
its profile by taking the maximum independently on all six service axes; simultaneous calls add
those profiles. The generic machine theorem proves admission for every selection across a list
of calls from a single envelope admission, retaining exact occurrence accounting, valid durations
and an independently proved qubit bound. It reuses the canonical machine checker.

`IdleMaintenance/AlternativeContracts.lean` instantiates the rules using both actual compiler
schedules of atomic decoding. The 4000 ns implementation keeps its opaque 6000 ns reservation.
Both implementations have the same complete quantum/record execution. Lean controls distinguish
alternative maximum from concurrent sum and reject overlapping borrowed data even when service
capacity is available. The VM separately wraps both real files as gadgets, verifies their full
reservations, rejects reclaiming the fast implementation's unused tail without extra bandwidth,
and rejects overlapping calls on the same data. All 410 VM tests pass.

This is a reusable service component for guarded contracts, not guarded source admission itself.
It neither defines selector-evaluation cost nor proves the selected implementation is the branch
chosen by a particular source guard. Those source/control links, selector resource costs, local
memory/protocol return contracts and whole-call ownership remain required. Envelope maxima are
upper reservations and must not be used as lower-bound work. No runtime guard was silently made
free or enabled in the production VM.

</details>
