# SizedDecode: a decoder call that takes time to receive its input

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

`decode_syndrome` normally takes the decoder latency of the machine. With `input_ns` the call has two phases: it first
receives its records, then computes. From `fast_scheduled.sysprog`:

```
  @0 ns  measure  basis=Z  data[0]  -> c[7]
  @0 ns  measure  basis=Z  data[1]  -> c[8]
  @1000 ns  measure  basis=Z  data[2]  -> c[9]
  @2000 ns  c[7:9] -> decode_syndrome  rounds=27  input_ns=1500 ns
```

The call receives 3 bits in 1,500 ns, which is `ceil(3 × 1000 / 1500)` = 2 bits/us, computes for 700 ns and ends at
4,200 ns. It holds one decoder and reserves the 2 bits/us until it ends. Its records count as decoded only then.

The compiler writes `input_ns` when the input does not fit into the decoder latency at the machine's bandwidth, or when
its size is symbolic. It never splits an input into several calls.

| Listing | Classical bandwidth | Decoder latency | Completion | `runtime_min` | Peak qubits |
|---|---:|---:|---:|---:|---:|
| `fast` | 2 bits/us | 700 ns | 5,200 ns | 3,700 ns | 3 |
| `fast_scheduled` | 2 bits/us | 700 ns | 4,200 ns | 3,700 ns | 3 |
| `slow`, `slow_scheduled` | 1 bit/us | 1,300 ns | 7,300 ns | 7,300 ns | 3 |
| `parallel` | 2 bits/us | 700 ns | 6,700 ns | 6,700 ns | 6 |

The `_scheduled` listings come out of the compiler's scheduler. On the fast machine it runs two measurements together;
on the slow one there is bandwidth for only one. `parallel` runs two calls together, each with 3 bits in 3,000 ns, and
needs both decoders and both bits/us.

`runtime_min` is the classical work divided by the bandwidth. In `fast` three measurements of 1,000 ns take 1 bit/us
each and the decoder call 2 bits/us for 2,200 ns: (3,000 + 4,400) / 2 = 3,700 ns. In `slow` the sum is 3,000 + 4,300 and
in `parallel` 6,000 + 7,400. The slow and the parallel schedules reach the bound.

## Check this example

From the repository root:

```sh
(cd compiler && dune build @test/runtest-sized_decode)
dune runtest --root ftq_vm/ocaml
python3 -m unittest ftq_vm.test_sized_decode
```

`ftq_vm/ocaml/test/cases/sized_decode.cases` runs all listings but `slow_scheduled`, and changed copies:

| Change | Refusal |
|---|---|
| `fast` with an input time of 1,499 ns | `CAPACITY_NOT_ADMITTED`: 3 bits/us, although 3 bits in 2,199 ns would be 2 |
| `fast` without a decoder, `parallel` with one | `CAPACITY_NOT_ADMITTED` |
| `parallel` with an input time of 1,500 ns in one call | `CAPACITY_NOT_ADMITTED` |
| A frame update that reads `c[7]` at 4,500 ns, after the input but before the end | `RECORD_UNDECODED` |
| An input time of 0 ns | `DURATION` |
| An input time without a unit | `UNIT` |

[`SizedDecode.lean`](../../QParamSpecSys/Decode/SizedDecode.lean) proves for every program that a call cannot end before
its input has arrived at the full bandwidth and the decoder latency has passed (`every_duration_lower`,
`certificate_lower`). No Lean module checks the files of this folder.

To write the listings again, use a scratch folder:

```sh
mkdir -p compiler/_scratch/sized-decode
(cd compiler && dune exec test/sized_decode.exe -- _scratch/sized-decode)
```
