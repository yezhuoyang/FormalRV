# IdleMaintenance: error correction of an idle block, written out

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

A `[[4,2,2]]` block that waits must keep measuring its two checks, `XXXX` and `ZZZZ`. These listings write every round
of it as physical operations: prepare an ancilla, route it, four controlled gates, measure, release, decode. They test
qubits, time and services, not the encoded state or a logical error rate.

`maintain` repeats `maintainRound`, which calls `checkX` and then `checkZ`:

```
gadget checkX[data: 8, ancilla: 8, c: 0, syndrome: 8](d, a, s) spans 5900 ns:
  @0 ns  request_ancilla  count=1  ancilla[a]
  @1000 ns  H  ancilla[a]
  @1100 ns  route  ancilla[a], data[d:d + 3]
  @2100 ns  CNOT  ancilla[a], data[d + 0]
  @2300 ns  CNOT  ancilla[a], data[d + 1]
  @2500 ns  CNOT  ancilla[a], data[d + 2]
  @2700 ns  CNOT  ancilla[a], data[d + 3]
  @2900 ns  measure  basis=X  ancilla[a]  -> syndrome[s]
  @3900 ns  release_ancilla  count=1  ancilla[a]
  @3900 ns  syndrome[s] -> decode_syndrome  rounds=1
```

The X check takes 1,000 + 100 + 1,000 + 4·200 + 1,000 + 2,000 = 5,900 ns. The Z check has no `H` and takes 5,800 ns. A
round takes 11,700 ns.

| Listing | Rounds per block | Blocks | Peak qubits | Completion |
|---|---:|---:|---:|---:|
| `one_round.sysprog` | 1 | 1 | 5 | 11,700 ns |
| `three_rounds.sysprog` | 3 | 1 | 5 | 35,100 ns |
| `parallel_nested.sysprog` | 2 | 2 | 10 | 23,400 ns |
| `staggered_nested.sysprog` | 2 | 2 | 10 | 25,400 ns |

Each block has four data qubits and one live ancilla. The data is counted once, although it passes through three levels
of calls, and the ancilla names of later rounds add no qubits. The second block of `staggered_nested` starts 2,000 ns
later.

A preparation reserves 1 qubit/us, a route of the ancilla and four data qubits 5 qubits/us, a measurement 1 bit/us, and
a decoder call for one bit 1 bit/us (1 bit in 2,000 ns, rounded up). Rates of overlapping operations are added.

A call reserves its services for its whole span. The decoder jobs of the two blocks of `staggered_nested` never
overlap, but the calls do, so the machine must have two decoders.

## Listings that must not pass

The listings of [`controls/`](controls/) each change one thing:

| Control | Change | Resource VM |
|---|---|---|
| `missing_release` | The ancilla of `checkX` is not released | `GADGET_BUDGET` |
| `route_early` | A `CNOT` 1 ns before the end of its route | `QUBIT_BUSY` |
| `shared_data` | Both blocks on the same data | `QUBIT_BUSY` |
| `shared_records` | Both blocks write the same records | `RECORD_NOT_READY` |
| `decoder_capacity` | One decoder for two parallel blocks | `CAPACITY_NOT_ADMITTED` |
| `hidden_decoder_gap` | One decoder for two staggered blocks | `CAPACITY_NOT_ADMITTED` |
| `missing_decode` | The syndrome of `checkX` is never decoded | Validated; counted under `syndrome_never_decoded` |

`controls/expected.json` holds the codes of the Python VM, which refuses all seven (`PENDING_SYNDROME` for
`missing_decode`).

## Decoder jobs of several rounds

`bounded_decode.sysprog` is maintenance as the compiler emits it, with the parameter `rounds` (witness 5). A round takes
7,700 ns and is not followed by its own decoder call. At 2 bits/us and a latency of 2,000 ns, one job can read four
records, which are two rounds. Five rounds need three jobs, of 2, 2 and 1 rounds:

| Listing | Decoder calls start at | Completion | Peak qubits |
|---|---|---:|---:|
| `bounded_decode.sysprog` | 38,500, 40,500, 42,500 ns | 44,500 ns | 5 |
| `bounded_decode_scheduled.sysprog` | 15,400, 30,800, 38,500 ns | 40,500 ns | 5 |

The first runs all jobs after the last round: 5·7,700 + 3·2,000 ns. The second is the output of the compiler's
scheduler for five rounds. Both keep the written budget of 44,500 ns.

[`DecodeBatching.lean`](../../QParamSpecSys/Machine/DecodeBatching.lean) proves the formulas for every number of rounds:
each round and each record is in exactly one job (`unique_batch`, `unique_record_batch`), each job fits the bandwidth
(`batch_fits`), no larger job would (`maximal`), and a job is refused when not even one round fits
(`zero_capacity_refuses`).

A `decode` written in the source is not split, because a decoder may need all its rounds together. If its input does
not fit the decoder latency, the call gets an input interval of its own ([`SizedDecode`](../SizedDecode/README.md)).

| Listing | Schedule | Completion | Peak qubits |
|---|---|---:|---:|
| `atomic_decode.sysprog` | Four measurements one after the other, then `decode rounds=2` of four bits | 6,000 ns | 4 |
| `atomic_decode_scheduled.sysprog` | Two measurements at a time | 4,000 ns | 4 |

The second time is the shortest possible: two bits/us allow two measurements of 1,000 ns at once, and the decoder needs
all four records.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
(cd compiler && dune build @test/runtest-decode_batch @test/runtest-atomic_decode)
lake build FormalRV.QParamSpecSys.Machine.DecodeBatching
```

The cases are `idle_maintenance.cases`, `decode_batching.cases` (0 to 9 rounds, other decoder latencies, each capacity
one too small) and `atomic_decode.cases` of `ftq_vm/ocaml/test/cases/`. The Python VM, a test oracle, has its own tests:

```sh
python3 -m ftq_vm run-sysprog FormalRV/Examples/IdleMaintenance/parallel_nested.sysprog --json
python3 -m unittest ftq_vm.test_idle_maintenance ftq_vm.test_decode_batching -v
```

[`CompiledMaintenance`](../CompiledMaintenance/README.md) shows maintenance that the compiler inserts into a program. No
Lean module reads the listings of this folder.
