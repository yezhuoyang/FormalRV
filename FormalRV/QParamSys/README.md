# QParamSys: the .sysprog reader

[FormalRV](../../README.md) · [Previous layer: QParamQEC](../QParamQEC/README.md) · [Specifications: QParamSpecSys](../QParamSpecSys/README.md) · [Syntax: System](../System/README.md) · [Resource VM](../../ftq_vm/README.md)

A `.sysprog` listing is the last language of the pipeline: timed system calls on an explicit machine.
Every operation has a start time (`@t ns`), loops have a period (`every P ns`), and the file declares
the machine it runs on in a `machine { ... }` line; durations come from that machine. The staged OCaml
compiler (`compiler/lib/qec_to_sys`) emits it from `.qec`, and the OCaml resource VM in `ftq_vm/ocaml`
checks it. This folder reads a listing into the Lean syntax `SysProg` of
[System/SysProg.lean](../System/SysProg.lean), defines the command that binds a file to a Lean constant,
and checks that printing and reading agree. The resource specifications and certificates over the
parsed listing are in [QParamSpecSys](../QParamSpecSys/README.md).

## Example

[Examples/Primer/primer.sysprog](../Examples/Primer/primer.sysprog/primer.sysprog) declares its machine on
the line after its `resource` line:

```
machine { qubits: 4096 total, decoders: 8 total, factories: 1 total, bandwidth: 1024 bits/us, routes: 4 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, ancilla_bandwidth: 64 qubits/us, max_parallel_gates: 4 total, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }
```

Its gadget `mz` ([mz.sysprog](../Examples/Primer/primer.sysprog/mz.sysprog)) is the measure-and-reset
gadget of the [`.qec` example](../QParamQEC/README.md#example) on the same surface code. Its first lines
request the surgery helper, prepare it, request the six seam-check qubits and start the three seam
rounds; `rv_pabase` and `rv_database` are bases the caller passes (its ancilla cursor and the data
block):

```
  @0 ns  request_ancilla  count=1  ancilla[rv_pabase]
  for 0 <= rv_plus < 1 every 25 ns:
    @250 ns  H  ancilla[rv_pabase + rv_plus]
  @275 ns  request_ancilla  count=6  ancilla[rv_pabase + 1:rv_pabase + 6]
  for 0 <= rv_s < 3 every 3400 ns:
    @525 ns  H  ancilla[rv_pabase + 2*rv_s + 1]
    @550 ns  route  ancilla[rv_pabase + 2*rv_s + 1], ancilla[rv_pabase], data[9*q0 + 9*rv_database:9*q0 + 9*rv_database + 2]
    @1550 ns  CZ  ancilla[rv_pabase + 2*rv_s + 1], Z data[9*q0 + 9*rv_database]
```

A `route` groups qubits before a two-qubit gate acts on them, and its 1000 ns are the machine's
`route_latency_ns`. The gadget ends with `decode_syndrome` jobs on the syndrome and seam records, the
final `measure`, `pauli_frame_update` and the `release_ancilla` calls.

## Layout

| File | What it holds |
|---|---|
| [Parser.lean](Parser.lean) | The reader, written against the grammar rather than the printer: times, sites, bands, opcodes, loops, gadget headers and calls, `params` and `witness` lines (`parseProg`, `parseFile` into `SysFile`); the `machine { ... }` fields (`machineEntries`, `machineField`); the associativity normal form `seqNorm`. The body reader skips the `resource`, `spec` and `machine` lines, which [QParamSpecSys](../QParamSpecSys/README.md) reads. |
| [FromSys.lean](FromSys.lean) | `sys_def name from "f.sysprog"` (a constant equal to the parse of the file) and `#sys_roundtrip "f.sysprog"` (the reader prints back the bytes it was given; `certifyText`, `checkText`). |
| [RoundTrip.lean](RoundTrip.lean) | Print then read gives the program up to `seq` association: every opcode, the clauses no shipped listing uses, expression precedence, nested loops, gadgets and calls, with negative controls on malformed text. |
| [ChunkedRoundTrip.lean](ChunkedRoundTrip.lean) | The same check run gadget by gadget for large files, compared with the whole-file check. |
| [TableMaxRoundTrip.lean](TableMaxRoundTrip.lean) | Commas inside table maxima and brackets inside table reads do not split fields. |

A syntax change touches [System/SysProg.lean](../System/SysProg.lean), its OCaml mirror
`compiler/lib/syntax/sys/sys_ast.ml` and the reader here, and adds a case to `RoundTrip.lean`.

## Entry points

- `Parser.parseFile` and `Parser.parseProg` in [Parser.lean](Parser.lean).
- `sys_def` and `#sys_roundtrip` in [FromSys.lean](FromSys.lean); for instance
  [Examples/CallRecords/Audit.lean](../Examples/CallRecords/Audit.lean) binds and round-trips
  `Incoming.sysprog`.

## Check

```
LEAN_NUM_THREADS=2 lake build FormalRV.QParamSys.RoundTrip FormalRV.QParamSys.ChunkedRoundTrip
LEAN_NUM_THREADS=2 lake build FormalRV.QParamSys.TableMaxRoundTrip
```

Every module but `TableMaxRoundTrip` is in the default target; `TableMaxRoundTrip` is built by
`FormalRV.Targets.All` through the examples. A listing is not tracked by Lake, so a module that reads
one with `sys_def` or `#sys_roundtrip` is re-checked after an edit with `lake env lean <module file>`.
The resource VM's own reader and checks are described in [ftq_vm/README.md](../../ftq_vm/README.md).
