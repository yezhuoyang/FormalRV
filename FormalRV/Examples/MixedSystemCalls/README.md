# MixedSystemCalls: a call and its caller at the same time

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

While a gadget works on `data[0]`, the caller runs a magic-state factory, routes, measures and decodes for
`data[1]`. The listings are written by hand to test the resource rules. They do not implement a particular
algorithm or a T injection, and they claim no error rate.

## The program

`mixed_two` runs this loop twice (`main.sysprog`):

```
for 0 <= i < 2 every 11900 ns:
  @0 ns  call checkedPair(0, 2*i, 2*i)
  @0 ns  request_ancilla  count=1  ancilla[4 + 3*i]
  @1000 ns  ancilla[4 + 3*i] request_magic  state=|T>  with ancilla[5 + 3*i:6 + 3*i]
  @6000 ns  release_ancilla  count=2  ancilla[5 + 3*i:6 + 3*i]
  @6000 ns  route  data[1], ancilla[4 + 3*i]
  @7000 ns  CNOT  data[1], ancilla[4 + 3*i]
  @7200 ns  measure  basis=Z  ancilla[4 + 3*i]  -> c[i]
  @8200 ns  release_ancilla  count=1  ancilla[4 + 3*i]
  @8200 ns  c[i] -> decode_syndrome  rounds=1
  @10200 ns  c[i] -> pauli_frame_update  X data[1]
  @10700 ns  route  data[0], data[1]
  @11700 ns  CNOT  data[0], data[1]
```

`checkedPair` has a loop of two trips. Each trip calls `probe`, updates the frame of `data[0]` with the
decoded syndrome and applies `H`. `probe` prepares an ancilla, routes it, applies a CNOT, measures it,
releases it and decodes the result.

| Time | Length |
|---|---|
| `probe` | 1000 + 1000 + 200 + 1000 + 2000 = 5200 ns |
| One trip of `checkedPair`: `probe`, frame update, `H` | 5200 + 50 + 100 = 5350 ns |
| `checkedPair` | 2 · 5350 = 10700 ns |
| One trip of the program: `checkedPair`, route, CNOT | 10700 + 1000 + 200 = 11900 ns |

The latencies are 100 ns for a one-qubit gate, 200 ns for a two-qubit gate, 1000 ns for measurement,
preparation and routing, 2000 ns for decoding, 5000 ns for a magic state and 50 ns for a frame update.

| Listing | Trips | Peak qubits | Runtime | Classical bandwidth |
|---|---:|---:|---:|---:|
| `mixed_two` | 2 | 6 | 23800 ns | 40 bits/us |
| `mixed_three` | 3 | 6 | 35700 ns | 40 bits/us |
| `bandwidth_tradeoff` | 2 | 6 | 23900 ns | 21 bits/us |

## What each capacity is for

| Resource | Capacity | Use |
|---|---:|---|
| Qubits | 6 | 2 data qubits, the ancilla of `probe`, the magic output, 2 workspace qubits |
| Factories | 1 | one production of 5000 ns at a time |
| Gate slots | 2 | one reserved by the call, one for the factory or a gate of the caller |
| Decoders | 2 | one reserved by the call, one for the factory or the caller |
| Classical bandwidth | 40 bits/us | 20 reserved by the call, 20 for the frame update of the caller |
| Routing bandwidth | 4 qubits/us | 2 reserved by the call, 2 for a route of the caller |
| Ancilla bandwidth | 2 qubits/us | 1 reserved by the call, 1 for the caller |

The program uses 10 ancilla names, but at most 4 ancillas are live at the same time. The workspace of the
factory stays occupied until its release at 6000 ns.

**Bandwidth.** A frame update reads one bit in 50 ns, which is 20 bits/us. The contract of `checkedPair`
reserves this rate for the whole 10700 ns. The frame update of the caller at 10200 ns needs another 20, so the
machine must supply 40 bits/us. The instructions alone never need more than 21 bits/us, but the caller may not
look for gaps inside the call.

`bandwidth_tradeoff` moves this frame update to 10700 ns, after the return. Then 21 bits/us are enough: 20 for
the call and 1 for other transfers. The route starts 50 ns later, so a trip takes 11950 ns.

**Lower bounds.** Any schedule of these instructions needs 5 qubits, because the two data qubits are never
released and a magic request holds its output and two workspace qubits. One factory with 5000 ns for each trip
needs at least 10000 ns for two trips and 15000 ns for three. These bounds follow by hand and are not tight.

## The smaller listings

`boundary_release` puts a return, a release and a reuse at one instant. A gadget `inner`, called by `outer`,
holds an ancilla until 1000 ns and applies `H` to a data qubit at the start. At 1000 ns the ancilla is
released, `inner` returns, `outer` returns, and the caller applies `H` to the data qubit. The program needs 2
qubits and ends at 1100 ns. The caller cannot use the data qubit at 999 ns, although the `H` inside the call
ends at 100 ns.

| Listing | Shows |
|---|---|
| `boundary_relocated` | `boundary_release` with another ancilla address |
| `mixed_renamed` | `mixed_two` with the data qubits exchanged and other ancilla and record addresses |
| `classical_return` | a call returns a decoded record, which the caller uses in a frame update: 3050 ns, 1 qubit |
| `classical_loop` | three trips in which one call writes and decodes a record and a second call uses it: 9450 ns, 1 qubit |

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
python3 -m ftq_vm run-symbolic FormalRV/Examples/MixedSystemCalls/mixed_two.sysprog --json
python3 -m unittest ftq_vm.test_mixed_calls ftq_vm.test_compiled_maintenance
```

[`mixed_calls.cases`](../../../ftq_vm/ocaml/test/cases/mixed_calls.cases) contains ten changed copies of
`mixed_two`, in the folder `controls`:

| Listing | Change | Resource VM |
|---|---|---|
| `early_join` | the caller routes `data[0]` 1 ns before the return | `QUBIT_BUSY` |
| `hidden_data_gap` | the caller applies `H` to `data[0]` at 9000 ns, during the call | `QUBIT_BUSY` |
| `shared_data` | the caller routes `data[0]` instead of `data[1]` at 6000 ns | `QUBIT_BUSY` |
| `early_frame` | the frame update starts 1 ns before the decoding ends | `RECORD_UNDECODED` |
| `early_workspace_release` | the workspace is released 1 ns before the production ends | `QUBIT_BUSY` |
| `missing_workspace_release` | the workspace is not released | `NONCONTIGUOUS_RETURN` |
| `qubit_capacity` | 5 qubits | `CAPACITY_NOT_ADMITTED` |
| `classical_capacity`, `routing_capacity`, `ancilla_capacity` | less of one bandwidth than the program needs | `CAPACITY_NOT_ADMITTED` |

[`machine_sensitivity.cases`](../../../ftq_vm/ocaml/test/cases/machine_sensitivity.cases) changes one field of
the machine at a time and keeps the schedule. All 14 changes are refused. The seven capacities, each reduced
below the use in the table, give `CAPACITY_NOT_ADMITTED`. Seven of the eight latencies (all but that of the
magic state), each 1 ns longer, give `QUBIT_BUSY` or `CALL_SPAN`.

The cases of the smaller listings are in `compiled_maintenance.cases`, `ordering_transport.cases`,
`identity_transport.cases` and `automatic_composition.cases` of the same folder. No Lean module checks the
files of this folder.
