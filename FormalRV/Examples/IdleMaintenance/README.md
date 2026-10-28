# Explicit maintenance and nested execution composition

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These small programs maintain the `+XXXX` and `+ZZZZ` checks of a [[4,2,2]] block, accounting for repeated extraction, decoder readiness, and workspace. Saved faster schedules illustrate feasible upper bounds.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
python3 -m unittest ftq_vm.test_idle_maintenance
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.

<details>
<summary>Earlier design notes and hand calculations</summary>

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
reservations do overlap. The VM must
therefore require two decoders. This is the intended cost of encapsulation.

## Independent audit and invalid controls

From the repository root:

```text
python3 -m ftq_vm run-sysprog FormalRV/Examples/IdleMaintenance/parallel_nested.sysprog --json
python3 -m unittest ftq_vm.test_idle_maintenance
dune runtest --root ftq_vm/ocaml
```

Seven controls remove decoding or release, start a controlled gate before routing
completes, overlap calls sharing data or records, or reduce decoder capacity. The
`hidden_decoder_gap` control fails only at whole-call reservation admission; its
physical decoder peak alone would misleadingly appear sufficient.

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

[DecodeBatching.lean](../../QParamSpecSys/Machine/DecodeBatching.lean) proves symbolic batch/record uniqueness, bandwidth admission,
maximal complete-round batch size, and refusal when one complete round cannot fit. Its
subtraction-based formulas agree with the emitted natural arithmetic. The OCaml implementation
also refuses integer overflow. Production contexts receive capacity from the mandatory machine
declaration; all gadget compilation contexts receive it too.

Reproduce the independent checks with `python3 -m unittest ftq_vm.test_decode_batching -v`.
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

`atomic_decode.sysprog` contains four measurement producers and actual lowering of
`decode rounds=2 c[7,11)`, with a 6000 ns initial schedule. The compiler's optimized
`atomic_decode_scheduled.sysprog` runs two measurements at a time and finishes in **4000 ns**.
The full checkpoint passed 407 VM tests and the OCaml regression suite. These atomic rules do
not assert equivalence between a coupled source decoder and independently decoded batches,
noisy decoding correctness, or universal whole-compiler correctness.

### Opaque alternatives with a shared service envelope (2026-09-11)

The 4000 ns implementation keeps its opaque 6000 ns reservation.
The VM separately wraps both real files as gadgets, verifies their full
reservations, rejects reclaiming the fast implementation's unused tail without extra bandwidth,
and rejects overlapping calls on the same data. All 410 VM tests pass.

</details>
