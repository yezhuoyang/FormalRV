# Machine-parameter audit

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These handwritten programs vary machine assumptions independently of compiler scheduling. For example, overlapping ancilla preparations must fit their summed bandwidth demand, even when the qubit pool is large enough. Current checks are [Proofs](Proofs.lean), [Controls](Controls.lean), and [Sweep](Sweep.lean).

## Current evidence boundary

The earlier checkpoint below names proof files that are no longer present: `PassiveSuffix.lean`, `PermutedInputs.lean`. Those claims do not provide a current certificate.

Current local source: [Controls.lean](Controls.lean), [Proofs.lean](Proofs.lean), [Sweep.lean](Sweep.lean). File presence is an inventory check, not a fresh proof build.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.MachineParameters.Proofs
python -m unittest ftq_vm.test_machine_parameters
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.
Use the current source inventory and checks above for present evidence.

These are hand-authored physical system programs. They test the machine contract independently
of OCaml scheduling, using the text VM and the canonical Lean resource/protocol certificates.
Each positive file declares every machine field with a unit, a factory implementation assumption,
and an exact program resource budget. There are no gadget calls in these isolated tests;
black-box gadget composition is tested by the existing GadgetServices/CallMemory suites.

Run from the repository root:

```powershell
python -m unittest ftq_vm.test_machine_parameters
dune runtest --root ftq_vm/ocaml
python -m ftq_vm.sysprog FormalRV/Examples/MachineParameters/ancilla_overlap.sysprog
```

The first command executes all 25 valid files and 25 invalid counterparts with the Python VM and
checks that all current machine fields are covered. Its VM parser, arithmetic, service sweep, and
lifetime/protocol simulation are independent of Lean. The second runs the same files as cases of
the resource VM (`ftq_vm/ocaml/test/cases/machine_parameters.cases`).

## Bandwidth semantics and units

For a request of N service units lasting D > 0 nanoseconds, reserve
`ceil(1000 * N / D)` service units per microsecond throughout `[start, start + D)`.
Sum simultaneous reservations and check that sum against the corresponding machine capacity.
The payload counts are:

- Classical: all bits read plus all bits written; reading a recorded syndrome is additional traffic.
- Routing: all routed physical qubits; a route must have at least two distinct operands.
- Ancilla: all prepared physical qubits; magic-factory workspace acquisitions count as preparation
  over the production interval. A previously prepared magic output is not acquired twice.

Factory-declared internal classical/routing traffic is additional to explicit operand traffic.
The integer ceiling is conservative: two 2-qubit routes of duration 1500 ns each need a combined
reservation of 4 qubits/us, even though their rational rates sum to only 8/3 qubits/us.
The current compiler does not automatically lengthen an oversized request to make it fit.

Service is spread across the request interval; the batch is usable only at completion.
This model bounds service work within every time interval. It does **not** interpret bandwidth
as counting all batch results at their completion timestamps in an arbitrarily short window.
For example, preparing three qubits over 1500 ns at 2 qubits/us delivers a ready batch of three
at the end. Charging all three as instantaneous service at that endpoint would be a different model.
Half-open windows allow one reservation to end exactly when another begins; moving the second
request one nanosecond earlier is rejected when the overlap exceeds capacity.

`BandwidthVolume.lean` proves volume coverage, preservation under retiming/reordering, and the
universal lower bound `1000 * payloadVolume <= capacity * completionTime`. It reuses the existing
machine weights and interval admission theorem rather than introducing another resource semantics.
Every example also proves all six service capacities over **every** nanosecond interval.

The lower-bound theorems quantify over independently admitted schedules with the same non-time
instructions and multiplicities. Their completion horizon is arbitrary; printed start times and
program upper budgets are not lower-bound premises. These work bounds need not be tight and do
not replace CFG/dependency lower bounds. Positive certificates supply concrete feasible uppers.
These fixtures do not claim every authored schedule is optimal.

## Isolated machine fields

In each `controls/NAME.sysprog`, only the indicated machine field changes. The instruction body
stays identical. Matching timing headers (and the factory latency declaration where applicable)
are kept consistent so that the error comes from resource/protocol admission, not stale metadata.
`Controls.lean` proves the same checker accepts each positive file and rejects its counterpart.

| Parameter | Unit | Focused example | Positive -> invalid value |
|---|---|---|---|
| `qubits` | total | [qubit_capacity](qubit_capacity.sysprog) | 2 -> 1 |
| `max_parallel_gates` | total | [gate_slots](gate_slots.sysprog) | 2 -> 1 |
| `factories` | total | [factory_slots](factory_slots.sysprog) | 2 -> 1 |
| `decoders` | total | [decoder_slots](decoder_slots.sysprog) | 2 -> 1 |
| `classical_data_bandwidth` | bits/us | [classical_fractional](classical_fractional.sysprog) | 2 -> 1 |
| `qubit_routing_bandwidth` | qubits/us | [routing_fractional](routing_fractional.sysprog) | 2 -> 1 |
| `ancilla_bandwidth` | qubits/us | [ancilla_fractional](ancilla_fractional.sysprog) | 2 -> 1 |
| `gate1q_ns` | ns | [gate1_latency](gate1_latency.sysprog) | 137 -> 138 |
| `gate2q_ns` | ns | [gate2_latency](gate2_latency.sysprog) | 230 -> 231 |
| `measure_ns` | ns | [measure_latency](measure_latency.sysprog) | 750 -> 751 |
| `reset_ns` | ns | [ancilla_latency](ancilla_latency.sysprog) | 1250 -> 1251 |
| `route_latency_ns` | ns | [routing_latency](routing_latency.sysprog) | 700 -> 701 |
| `decoder_latency_ns` | ns | [decoder_latency](decoder_latency.sysprog) | 1700 -> 1701 |
| `magic_state_latency_ns` | ns | [magic_latency](magic_latency.sysprog) | 3700 -> 3701 |
| `pauli_frame_update_ns` | ns | [frame_latency](frame_latency.sysprog) | 75 -> 76 |

## Hand calculations

The manifest is authored expected data, not a VM-generated estimate. Each transfer volume below
counts explicit instruction payloads; reserved factory-internal rates are separately checked.
Classical examples first write individual syndrome bits with sequential measurements, then read
variable-size batches with decoder system calls. Physical measurement arity remains one qubit.

| Example | Physical peak | Finish (ns) | Calculation |
|---|---:|---:|---|
| [qubit_capacity](qubit_capacity.sysprog) | 2 | 100 | Two initial data qubits; a single 100 ns gate. |
| [gate_slots](gate_slots.sysprog) | 2 | 100 | Two independent gates overlap for 100 ns; two slots. |
| [factory_slots](factory_slots.sysprog) | 6 | 6000 | Two outputs plus four workspace qubits; two factories for 5000 ns after 1000 ns preparation. |
| [decoder_slots](decoder_slots.sysprog) | 2 | 3000 | Two measurements finish at 1000 ns; two independent decoder jobs run for 2000 ns. |
| [classical_fractional](classical_fractional.sysprog) | 3 | 4500 | 3 sequential 1000 ns one-bit writes; decoder batches [(0, 3)] with 1500 ns duration, peak 2 bits/us. Each bit is written and read once. |
| [classical_submicrosecond](classical_submicrosecond.sysprog) | 2 | 2500 | 2 sequential 1000 ns one-bit writes; decoder batches [(0, 2)] with 500 ns duration, peak 4 bits/us. Each bit is written and read once. |
| [classical_overlap](classical_overlap.sysprog) | 4 | 6000 | 4 sequential 1000 ns one-bit writes; decoder batches [(0, 3), (500, 1)] with 1500 ns duration, peak 3 bits/us. Each bit is written and read once. |
| [classical_adjacent](classical_adjacent.sysprog) | 6 | 9000 | 6 sequential 1000 ns one-bit writes; decoder batches [(0, 3), (1500, 3)] with 1500 ns duration, peak 2 bits/us. Each bit is written and read once. |
| [routing_fractional](routing_fractional.sysprog) | 3 | 1500 | 3 units / 1.5 us = 2 units/us. |
| [routing_submicrosecond](routing_submicrosecond.sysprog) | 2 | 500 | 2 units / 0.5 us = 4 units/us. |
| [routing_overlap](routing_overlap.sysprog) | 5 | 2000 | 3 routed qubits at 0 ns and 2 at 500 ns, each for 1500 ns; ceil(3/1.5)+ceil(2/1.5)=4 qubits/us on the overlap. |
| [routing_adjacent](routing_adjacent.sysprog) | 6 | 3000 | Each 3/1.5 batch needs 2 units/us; half-open adjacent windows do not overlap. |
| [ancilla_fractional](ancilla_fractional.sysprog) | 3 | 1500 | 3 units / 1.5 us = 2 units/us. |
| [ancilla_submicrosecond](ancilla_submicrosecond.sysprog) | 2 | 500 | 2 units / 0.5 us = 4 units/us. |
| [ancilla_overlap](ancilla_overlap.sysprog) | 4 | 2000 | 3/1.5 -> 2 and 1/1.5 -> 1 reserved units/us; overlap needs 3. |
| [ancilla_adjacent](ancilla_adjacent.sysprog) | 3 | 3000 | Each 3/1.5 batch needs 2 units/us; half-open adjacent windows do not overlap. |
| [classical_decode_batch](classical_decode_batch.sysprog) | 5 | 6500 | 5 sequential 1000 ns one-bit writes; decoder batches [(0, 5)] with 1500 ns duration, peak 4 bits/us. Each bit is written and read once. |
| [gate1_latency](gate1_latency.sysprog) | 1 | 274 | Two dependent 137 ns gates. |
| [gate2_latency](gate2_latency.sysprog) | 2 | 1330 | 1000 ns route + 230 ns CNOT + 100 ns H. |
| [measure_latency](measure_latency.sysprog) | 1 | 2750 | 750 ns measurement followed by 2000 ns decoding. |
| [ancilla_latency](ancilla_latency.sysprog) | 1 | 1350 | 1250 ns preparation plus 100 ns H; explicit release. |
| [routing_latency](routing_latency.sysprog) | 2 | 900 | 700 ns route before 200 ns CNOT. |
| [decoder_latency](decoder_latency.sysprog) | 2 | 2750 | 1000 ns measurement + 1700 ns decoding + 50 ns frame update. |
| [magic_latency](magic_latency.sysprog) | 3 | 4800 | 1000 ns preparation + 3700 ns production + 100 ns output gate; workspace released explicitly. |
| [frame_latency](frame_latency.sysprog) | 2 | 3175 | 1000 ns measurement + 2000 ns decode + 75 ns frame + 100 ns H. |

## Scope

`Sweep.lean` independently recomputes the service check on all 25 printed positive programs.
Its 99 clean proof gates include exact materialization, equality with the canonical machine
check, and rejection of all 17 qubit/service-supply controls. The eight latency/protocol controls
remain covered by `Controls.lean` and the independent VM; a service check alone cannot detect
all readiness violations. Additional tests preserve half-open boundaries, duplicate occurrences,
unordered input and zero-duration/reversed service windows. The numerical qubit arguments here
are the authored observations; lifetime proofs remain in `Proofs.lean`.

`PassiveSuffix.lean` and `PermutedInputs.lean` add 25 clean gates on the parsed decoder and
ancilla examples. They preserve the exact memory ledger when factoring the decoder suffix,
including measurement readiness at 1000 ns, and transport the execution under an exact input
permutation. Missing, duplicate and wrong-namespace identities are rejected. The preparation
control keeps two caller inputs plus one private ancilla, with peak three and readiness at
1250 ns. These are local memory proofs; complete programs still require decoding and release.
Four cases of `ftq_vm/ocaml/test/cases/passive_suffix.cases` keep those protocol obligations
visible. The resource VM validates the full source and refuses a prefix whose data readiness is
reset (`QUBIT_BUSY`). The two listings with a decoder removed are refused by the Python VM
(`PENDING_SYNDROME`); the resource VM validates them and counts them under
`syndrome_never_decoded` in `protocol_findings`, one of the rules listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

This suite checks physical resource and protocol admission. It is not a quantum-state proof or
a complete proof of arbitrary recursive source compilation. Positive idle-maintenance admission,
the generic nested source/protocol execution construction, and larger algorithm certificates remain
separate obligations; see [the canonical handoff](../CallMemory/HANDOFF.md).

</details>
