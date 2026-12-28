# MachineParameters: one listing per field of the machine

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md) ·
[Machine format](../../../MachineSpectable.md)

Each of the 25 listings uses one capacity, rate or duration of the machine exactly. Its partner in
[`controls/`](controls/) has the same instructions on a machine where that one field is worse by one step, and
is refused. All listings are written by hand. `expected.json` holds the hand calculations below.

## Rates

A request for `N` units that takes `D` ns reserves `ceil(1000 * N / D)` units per microsecond during
`[start, start + D)`. Reservations that overlap are added, and the sum is compared with the machine. The units
are:

- classical: bits read plus bits written, so a syndrome bit counts when it is measured and again when it is
  decoded;
- routing: all qubits of a route, at least two;
- ancilla preparation: all prepared qubits, including the workspace of a magic factory during production, but
  not its output, which was prepared before.

`ancilla_overlap.sysprog` reserves `ceil(3000/1500) + ceil(1000/1500)` = 2 + 1 = 3 qubits/us between 500 and
1,500 ns:

```
@0 ns     request_ancilla  count=3  ancilla[0:2]
@500 ns   request_ancilla  count=1  ancilla[3]
@1500 ns  release_ancilla  count=3  ancilla[0:2]
@2000 ns  release_ancilla  count=1  ancilla[3]
```

- Each request is rounded up on its own: two routes of 2 qubits in 1,500 ns reserve 4 qubits/us together,
  although their exact rates add to 8/3.
- A batch is ready when its request ends. The rate bounds the work during the request, not the number of results
  at its end.
- A request may start at the instant another ends; one nanosecond earlier the two are added.
- The traffic that a factory contract declares is added to that of the operands.

## One field at a time

| Field | Unit | Listing | Value, refused value | Refusal |
|---|---|---|---|---|
| `qubits` | total | [qubit_capacity](qubit_capacity.sysprog) | 2, 1 | `QUBIT_CAPACITY` |
| `max_parallel_gates` | total | [gate_slots](gate_slots.sysprog) | 2, 1 | `CAPACITY_NOT_ADMITTED` |
| `factories` | total | [factory_slots](factory_slots.sysprog) | 2, 1 | `CAPACITY_NOT_ADMITTED` |
| `decoders` | total | [decoder_slots](decoder_slots.sysprog) | 2, 1 | `CAPACITY_NOT_ADMITTED` |
| `classical_data_bandwidth` | bits/us | [classical_fractional](classical_fractional.sysprog) | 2, 1 | `CAPACITY_NOT_ADMITTED` |
| `qubit_routing_bandwidth` | qubits/us | [routing_fractional](routing_fractional.sysprog) | 2, 1 | `CAPACITY_NOT_ADMITTED` |
| `ancilla_bandwidth` | qubits/us | [ancilla_fractional](ancilla_fractional.sysprog) | 2, 1 | `CAPACITY_NOT_ADMITTED` |
| `gate1q_ns` | ns | [gate1_latency](gate1_latency.sysprog) | 137, 138 | `QUBIT_BUSY` |
| `gate2q_ns` | ns | [gate2_latency](gate2_latency.sysprog) | 230, 231 | `QUBIT_BUSY` |
| `measure_ns` | ns | [measure_latency](measure_latency.sysprog) | 750, 751 | `RECORD_NOT_READY` |
| `reset_ns` | ns | [ancilla_latency](ancilla_latency.sysprog) | 1250, 1251 | `QUBIT_BUSY` |
| `route_latency_ns` | ns | [routing_latency](routing_latency.sysprog) | 700, 701 | `QUBIT_BUSY` |
| `decoder_latency_ns` | ns | [decoder_latency](decoder_latency.sysprog) | 1700, 1701 | `RECORD_UNDECODED` |
| `magic_state_latency_ns` | ns | [magic_latency](magic_latency.sysprog) | 3700, 3701 | `QUBIT_BUSY` |
| `pauli_frame_update_ns` | ns | [frame_latency](frame_latency.sysprog) | 75, 76 | `QUBIT_BUSY` |

The other ten listings vary the size and the overlap of the requests of one of the three rates; their partners
in `controls/` lower that rate by one and are refused with `CAPACITY_NOT_ADMITTED`.

## Hand calculations

The classical listings write each syndrome bit by its own measurement of 1,000 ns, one after the other, and then
read the bits in decoder calls.

| Listing | Peak qubits | Finish (ns) | Calculation |
|---|---:|---:|---|
| [qubit_capacity](qubit_capacity.sysprog) | 2 | 100 | Two data qubits, one gate of 100 ns |
| [gate_slots](gate_slots.sysprog) | 2 | 100 | Two gates of 100 ns at once |
| [factory_slots](factory_slots.sysprog) | 6 | 6000 | Two outputs and four workspace qubits; preparation 1000 ns, then two factories for 5000 ns |
| [decoder_slots](decoder_slots.sysprog) | 2 | 3000 | Two measurements at once, 1000 ns; two decoder calls at once, 2000 ns |
| [classical_fractional](classical_fractional.sysprog) | 3 | 4500 | 3 bits, one call of 1500 ns: 2 bits/us |
| [classical_submicrosecond](classical_submicrosecond.sysprog) | 2 | 2500 | 2 bits, one call of 500 ns: 4 bits/us |
| [classical_overlap](classical_overlap.sysprog) | 4 | 6000 | 4 bits; calls of 1500 ns for 3 bits, and 500 ns later for 1 bit: 2 + 1 = 3 bits/us |
| [classical_adjacent](classical_adjacent.sysprog) | 6 | 9000 | 6 bits; two calls of 1500 ns for 3 bits, one after the other: 2 bits/us |
| [classical_decode_batch](classical_decode_batch.sysprog) | 5 | 6500 | 5 bits, one call of 1500 ns: 4 bits/us |
| [routing_fractional](routing_fractional.sysprog) | 3 | 1500 | 3 qubits in 1500 ns: 2 qubits/us |
| [routing_submicrosecond](routing_submicrosecond.sysprog) | 2 | 500 | 2 qubits in 500 ns: 4 qubits/us |
| [routing_overlap](routing_overlap.sysprog) | 5 | 2000 | 3 qubits at 0 ns and 2 at 500 ns, 1500 ns each: 2 + 2 = 4 qubits/us |
| [routing_adjacent](routing_adjacent.sysprog) | 6 | 3000 | 3 qubits in 1500 ns, twice, one after the other: 2 qubits/us |
| [ancilla_fractional](ancilla_fractional.sysprog) | 3 | 1500 | 3 qubits in 1500 ns: 2 qubits/us |
| [ancilla_submicrosecond](ancilla_submicrosecond.sysprog) | 2 | 500 | 2 qubits in 500 ns: 4 qubits/us |
| [ancilla_overlap](ancilla_overlap.sysprog) | 4 | 2000 | 3 qubits at 0 ns and 1 at 500 ns, 1500 ns each: 2 + 1 = 3 qubits/us |
| [ancilla_adjacent](ancilla_adjacent.sysprog) | 3 | 3000 | 3 qubits in 1500 ns, twice, one after the other: 2 qubits/us |
| [gate1_latency](gate1_latency.sysprog) | 1 | 274 | Two gates of 137 ns on one qubit |
| [gate2_latency](gate2_latency.sysprog) | 2 | 1330 | Route 1000 ns, `CNOT` 230 ns, `H` 100 ns |
| [measure_latency](measure_latency.sysprog) | 1 | 2750 | Measurement 750 ns, decoder 2000 ns |
| [ancilla_latency](ancilla_latency.sysprog) | 1 | 1350 | Preparation 1250 ns, `H` 100 ns |
| [routing_latency](routing_latency.sysprog) | 2 | 900 | Route 700 ns, `CNOT` 200 ns |
| [decoder_latency](decoder_latency.sysprog) | 2 | 2750 | Measurement 1000 ns, decoder 1700 ns, frame update 50 ns |
| [magic_latency](magic_latency.sysprog) | 3 | 4800 | Preparation 1000 ns, production 3700 ns, gate on the output 100 ns |
| [frame_latency](frame_latency.sysprog) | 2 | 3175 | Measurement 1000 ns, decoder 2000 ns, frame update 75 ns, `H` 100 ns |

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/MachineParameters/ancilla_overlap.sysprog --json --validate-resources
```

The resource VM validates the 25 listings with the numbers of the table. `machine_parameters.cases` in
`ftq_vm/ocaml/test/cases/` refuses the 25 controls, requests that overlap by 1 ns, and a request of four qubits
in 1,500 ns on a machine with 2 qubits/us. `guarded_clock.cases` runs the listings, also with a start 137 ns
later. The Python VM, a test oracle, runs the same listings:

```sh
python3 -m unittest ftq_vm.test_machine_parameters
python3 -m ftq_vm.sysprog FormalRV/Examples/MachineParameters/ancilla_overlap.sysprog
```

No Lean module checks the files of this folder. The VM does not stretch a request that is too large for the
machine; it refuses the listing.
