# Machine sensitivity of the nested mixed workload

`MachineSensitivity.lean` reuses the canonical `VerifiedResources.Certificate` and the existing
`AutomaticInterfacesMixed.Two.resources` composition proof. It re-reads `mixed_two.sysprog` and
checks its program, machine fields and resource specifications against the imported definitions.
There is no second resource interpreter in the Lean extension.

## Positive schedule and active constraints

The actual text has 54 primitive instructions inside mixed nested gadget calls and loops. Its
admitted schedule finishes at 23,800 ns with a peak of 6 physical qubits. Data, caller ancillas,
magic outputs and private factory workspace are accounted for by the same physical ledger.
Workspace and outputs are explicitly released.

The actual flattened service peaks are:

| Machine field | Peak | Unit |
| --- | ---: | --- |
| factories | 1 | total |
| max_parallel_gates | 2 | total |
| decoders | 2 | total |
| classical_data_bandwidth | 21 | bits/us |
| qubit_routing_bandwidth | 4 | qubits/us |
| ancilla_bandwidth | 2 | qubits/us |

These are instantaneous execution peaks. Encapsulated gadget contracts also reserve services
throughout each call interval: the parent calls reserve up to 40 bits/us. The declared machine
supplies 40. A flattened peak of 21 does **not** authorize weakening that opaque call reservation.

`fixed_schedule_service_requirements` proves that every canonical certificate for this same timed
trace, even with reordered independent operations, must meet all six service peaks.
`fixed_schedule_qubit_requirement` ties the six-qubit requirement to the executed lifetime ledger.
`capacity_controls` checks rejection after reducing each of the seven capacities independently.
`latency_controls` increases each of the eight latency fields by one nanosecond and checks the
canonical physical/protocol/service admission directly, without using header mismatch as a refusal.

## Bounds for every admissible retiming

Let T be any admitted schedule's completion time in ns. Let P be its machine timing and S its
service capacities. `all_service_lower_bounds` proves all the following together:

| Resource | Required inequality |
| --- | --- |
| Gate slots | 4 P.gate1qNs + 8 P.gate2qNs + 2 P.magicLatencyNs <= S.gates * T |
| Decoder slots | 6 P.decoderLatencyNs + 2 P.magicLatencyNs <= S.decoders * T |
| Factory slots | 2 P.magicLatencyNs <= S.factories * T |
| Classical bandwidth | 18000 + 2 P.magicLatencyNs <= S.classicalBitsPerUs * T |
| Routing bandwidth | 16000 + 2 P.magicLatencyNs <= S.routedQubitsPerUs * T |
| Ancilla bandwidth | 10000 <= S.ancillaQubitsPerUs * T |

The two factory requests each reserve one gate slot, one decoder slot, 1 bit/us of classical
traffic, and 1 qubit/us of routing for the full production interval. They have no additional
internal ancilla bandwidth reservation: their workspace preparation is already explicit.
The explicit payload totals are 18 classical bits, 16 routed qubits, and 10 prepared ancillas.
Those 10 include four factory workspace qubits and six explicit preparation requests; magic
output allocation is counted once. The factor 1000 converts microseconds to nanoseconds.

The canonical bandwidth model reserves ceil(1000 * batch_size / duration_ns) units/us over each
request interval and adds overlapping reservations. It charges input size, not merely request
count. Integer rounding can make the work bound stronger than the volume formula displayed here.
`ServiceWork.transfer_with_internal` proves that the explicit volume plus factory reservations
is covered by the canonical charge. Adjacent, overlapping, fractional-rate and submicrosecond
cases are separately exercised by `Examples/MachineParameters`.

`all_latency_lower_bounds` additionally proves that T is at least each of the eight primitive
latencies used by the program, including measurement, preparation, routing and frame updates.
At the printed machine point the displayed service bounds imply T >= 11,000 ns (decoders).
The concrete admitted schedule gives T <= 23,800 ns for the optimum. These bounds are not claimed
tight: additional dependency and encapsulation bounds can strengthen the lower bound.

Retiming preserves all instruction fields except start times. It does not silently substitute
a different algorithm, different factory contract, or different QEC lowering. The general
OCaml-to-QEC quantum-semantic refinement and the full paper audits are separate obligations.

## Independent executable audit

Run from the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

The cases of `ftq_vm/ocaml/test/cases/machine_sensitivity.cases` change precisely one machine
field of `mixed_two.sysprog` and retain the identical scheduled body, gadgets, and specifications.
The resource VM refuses each of the 14 (`CAPACITY_NOT_ADMITTED` 7, `QUBIT_BUSY` 5, `CALL_SPAN` 2).
It validates the baseline at 23,800 ns with 6 qubits.

## Validated checkpoint

The focused audit passed on 2026-09-08: 47 VM cases, 162 Python tests, 264 clean declarations
across the five selected proof roots, and 12 reproduced compiler artifacts. The separate mixed
workload audit passed all 15 single-parameter controls. Both reports passed a final source-hash
comparison; no watched source changed during the audit.

Reports are `compiler/_scratch/resource-review/MACHINE_SENSITIVITY_AUDIT.json`,
`MIXED_MACHINE_SENSITIVITY.json`, and `MACHINE_SENSITIVITY_VALIDATION.json`.
