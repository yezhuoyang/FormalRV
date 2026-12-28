# System programs by hand

[Examples](../README.md) · [Resource VM](../../../ftq_vm/README.md) · [Compiler](../../../compiler/README.md)

These small listings show what preparation, routing, measurement, decoding, factories and concurrent work cost. Each
excerpt gives the contract and the body; the linked listing also has the machine. Work out the qubits and the completion
time, then run the resource VM:

```sh
dune build --root ftq_vm/ocaml ./resource_vm.exe
ftq_vm/ocaml/_build/default/resource_vm.exe FormalRV/Examples/SystemAudit/prepare_release.sysprog
```

It prints `RESOURCE_VALIDATED: 3 qubits; 1100 ns` among other lines, or the code of a refusal.

## The machine

All listings here use one machine. Its numbers are examples, not those of a paper or a device.

| Capacity | Value | | Operation | Duration |
|---|---:|---|---|---:|
| Physical qubits | 8 | | One-qubit gate, two-qubit gate | 100, 200 ns |
| Gate slots, decoders, factories | 2 each | | Measurement | 300 ns |
| Classical bandwidth | 32 bits/us | | Ancilla preparation, route | 1,000 ns each |
| Routing bandwidth | 4 qubits/us | | Decoding | 2,000 ns |
| Ancilla preparation | 10 qubits/us | | Magic state | 5,000 ns |
| | | | Frame update; release | 50 ns; 0 ns |

Start times count from the start of the program. A range includes both ends: `ancilla[0:2]` names three qubits. Data
qubits are present from the start, ancillas from their allocation to their release, also while they are being prepared.

A request for `n` items in `t` ns takes `ceil(1000 * n / t)` items per us. The rates of requests that overlap are added
and must fit the machine at every moment; an average over the program does not count.

## 1. Preparation, release and reuse

[`prepare_release.sysprog`](prepare_release.sysprog) prepares three qubits, uses one and releases all:

```
spec program:
  resource { qubits: 3 total, runtime: 1100 ns }
program[data: 0, ancilla: 3, c: 0, syndrome: 0]:
  @0 ns  request_ancilla  count=3  ancilla[0:2]
  @1000 ns  H  ancilla[0]
  @1100 ns  release_ancilla  count=3  ancilla[0:2]
```

Peak 3 qubits, 3 prepared qubits/us, completion 1,000 + 100 = 1,100 ns.

In [`reuse.sysprog`](reuse.sysprog) two batches follow each other:

```
spec program:
  resource { qubits: 4 total, runtime: 2000 ns }
program[data: 0, ancilla: 8, c: 0, syndrome: 0]:
  @0 ns  request_ancilla  count=4  ancilla[0:3]
  @1000 ns  release_ancilla  count=4  ancilla[0:3]
  @1000 ns  request_ancilla  count=4  ancilla[4:7]
  @2000 ns  release_ancilla  count=4  ancilla[4:7]
```

At 1,000 ns the release comes before the allocation, so eight names need 4 physical qubits. A release frees the qubit,
not the name: a name is allocated only once.

| Change | Refusal |
|---|---|
| `prepare_release`: `H` at 999 ns | `QUBIT_BUSY` |
| `reuse`: `ancilla[0:3]` also in the second batch | `SSA_REALLOCATION` |

## 2. Routing, measurement, decoding and feedback

[`gates_decode_frame.sysprog`](gates_decode_frame.sysprog) is a chain in which each step waits for the one before:

```
spec program:
  resource { qubits: 2 total, runtime: 3650 ns }
program[data: 2, ancilla: 0, c: 1, syndrome: 0]:
  @0 ns  H  data[0]
  @0 ns  S  data[1]
  @100 ns  route  data[0:1]
  @1100 ns  CNOT  data[0], data[1]
  @1300 ns  measure  basis=Z  data[1]  -> c[0]
  @1600 ns  c[0] -> decode_syndrome  rounds=1
  @3600 ns  c[0] -> pauli_frame_update  X data[0]
```

| Interval | Ready at its end | Rate |
|---|---|---|
| 0–100 ns | Both one-qubit gates, in two gate slots | |
| 100–1,100 ns | The route for the `CNOT` | 2 qubits/us |
| 1,100–1,300 ns | The `CNOT` | |
| 1,300–1,600 ns | The record `c[0]` | 1 bit in 300 ns: 4 bits/us |
| 1,600–3,600 ns | The decoded record | 1 bit in 2,000 ns: 1 bit/us |
| 3,600–3,650 ns | The X correction, if `c[0]` is 1 | 1 bit in 50 ns: 20 bits/us |

The completion is 100 + 1,000 + 200 + 300 + 2,000 + 50 = 3,650 ns, the peak 2 qubits. A measurement does not release its
qubit.

| Change | Verdict |
|---|---|
| Decoding at 1,599 ns | `RECORD_NOT_READY` |
| Frame update at 3,599 ns | `RECORD_UNDECODED` |
| Classical bandwidth 19 bits/us | `CAPACITY_NOT_ADMITTED` |
| No route | validated; `gate_without_route` is counted in the `protocol_findings` of the JSON report |

### A classical parity

`parity` computes the parity of records without a qubit. As an example, suppose that `c[0]` and `c[1]` are decoded at
2,300 ns and `c[2]` is not written yet:

```
  @2300 ns  c[0:1] -> parity bits=2 ⊕ v < 2 . (c[v] ∧ 1) -> c[2]
```

This writes `c[2] = c[0] XOR c[1]`. It takes the duration of a frame update, so `c[2]` is ready at 2,350 ns. It moves
two bits in and one out: `ceil(3 * 1000 / 50)` = 60 bits/us. The machine above has only 32 and refuses it
(`CAPACITY_NOT_ADMITTED`); one with 60 accepts it, one with 59 does not. A start at 2,299 ns gives `RECORD_UNDECODED`.
`python3 -m unittest ftq_vm.test_ocaml_record_parity` runs a parity of three bits, at 80 bits/us, in the resource VM.

## 3. A factory needs workspace

[`factory.sysprog`](factory.sysprog) states what its factory needs and requests one magic state:

```
spec factory:
  resource { output_qubits: 1 total, workspace_qubits: 2 total, latency: 5000 ns, gates: 1 total, decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us }
spec program:
  resource { qubits: 4 total, runtime: 6000 ns }
program[data: 1, ancilla: 3, c: 0, syndrome: 0]:
  @0 ns  request_ancilla  count=1  ancilla[0]
  @1000 ns  ancilla[0] request_magic  state=|T>  with ancilla[1:2]
  @1000 ns  H  data[0]
  @6000 ns  release_ancilla  count=2  ancilla[1:2]
  @6000 ns  release_ancilla  count=1  ancilla[0]
```

- The request allocates the two workspace qubits itself: 1 data + 1 output + 2 workspace = 4 qubits.
- The completion is 1,000 + 5,000 = 6,000 ns.
- During the request the factory holds one factory slot, one decoder and one gate slot. With the `H` that makes two gate
  slots.

| Change | Refusal |
|---|---|
| `with ancilla[1]` | `FACTORY_WORKSPACE` |
| No release of the workspace | `ANCILLA_LEAK` |
| A machine with one gate slot | `CAPACITY_NOT_ADMITTED` |

The contract is an assumption. The check does not show that the factory delivers a good magic state.

## 4. Overlap determines demand

In [`overlap_preparation.sysprog`](overlap_preparation.sysprog) the second preparation starts before the first ends:

```
spec program:
  resource { qubits: 7 total, runtime: 1500 ns }
program[data: 0, ancilla: 7, c: 0, syndrome: 0]:
  @0 ns  request_ancilla  count=4  ancilla[0:3]
  @500 ns  request_ancilla  count=3  ancilla[4:6]
  @1000 ns  release_ancilla  count=4  ancilla[0:3]
  @1500 ns  release_ancilla  count=3  ancilla[4:6]
```

From 500 to 1,000 ns there are 7 live qubits and 4 + 3 = 7 prepared qubits/us. A machine with 6 qubits/us is refused,
although the average over the program is only 7 / 1.5 ≈ 4.67.

The other listings:

| Listing | Calculation | Qubits | Completion | Refused with |
|---|---|---:|---:|---|
| [`parallel_routes`](parallel_routes.sysprog) | Two routes of two qubits: 2 + 2 = 4 qubits/us; then two gates | 4 | 1,200 ns | 3 qubits/us |
| [`parallel_decoders`](parallel_decoders.sysprog) | Two measurements: 4 + 4 = 8 bits/us; then two decoder calls | 2 | 2,300 ns | 1 decoder or 7 bits/us |
| [`parallel_factories`](parallel_factories.sysprog) | Two outputs and 2 × 2 workspace qubits; 1,000 + 5,000 ns | 6 | 6,000 ns | 1 factory |
| [`parallel_calls`](parallel_calls.sysprog) | Two calls with one gate each, on different qubits | 2 | 100 ns | |
| [`nested_calls`](nested_calls.sysprog) | 2 × 2 loop iterations with a call of 100 ns | 1 | 400 ns | |
| [`private_calls`](private_calls.sysprog) | Two calls of 1,100 ns, one after the other, with two ancillas each | 2 | 2,200 ns | |
| [`parallel_private_calls`](parallel_private_calls.sysprog) | The same calls at the same time | 4 | 1,100 ns | |
| [`empty_loop`](empty_loop.sysprog) | A loop from 5 to 3 runs no iteration; its data qubit is present | 1 | 0 ns | |
| [`time_units`](time_units.sysprog) | A gate at `1 µs`, then two more | 1 | 1,300 ns | |

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
python3 -m unittest ftq_vm.test_sysprog
```

`ftq_vm/ocaml/test/cases/sysprog.cases` runs all 14 listings and changed copies of them through the resource VM; the
unit test does the same with the Python VM. The Python VM uses the codes `DECODE_REQUIRED` and `SERVICE_CAPACITY` for
`RECORD_UNDECODED` and `CAPACITY_NOT_ADMITTED`, and refuses the listing without a route with `ROUTE_REQUIRED`.
[`expected.json`](expected.json) lists the qubits, the completion and the calculation of each listing;
`ftq_vm/small_cases.py` writes it and the listings.

These checks concern resources, not the quantum state or the quality of a decoder or factory, and no Lean module checks
the files of this folder. [`BOUND_SEMANTICS.md`](BOUND_SEMANTICS.md) explains the difference between one schedule and a
claim about all of them, [PublicFrames](../PublicFrames/README.md) the reservations of a gadget call.
