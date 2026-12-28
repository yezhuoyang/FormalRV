# DecodeResponse: a faster schedule may not leave a syndrome waiting

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

The source measures qubit 0, decodes its record, then measures qubit 1 and decodes its record. A measurement
takes 1000 ns and a decode 2000 ns, so the source runs for 6000 ns, and each decode ends 2000 ns after its
measurement. A scheduler may overlap the work, but it must not make either syndrome wait longer than in the
source.

| Listing | Decoders | Measurements start | Decodes start | Time | Longest delay after a measurement |
| --- | ---: | --- | --- | ---: | ---: |
| `queued_source` | 1 | 0, 3000 ns | 1000, 4000 ns | 6000 ns | 2000 ns |
| `queued_unsafe` | 1 | 0, 0 ns | 1000, 3000 ns | 5000 ns | **4000 ns** |
| `queued_checked` | 1 | 0, 2000 ns | 1000, 3000 ns | 5000 ns | 2000 ns |
| `parallel_checked` | 2 | 0, 0 ns | 1000, 1000 ns | 3000 ns | 2000 ns |

`queued_unsafe` fits its machine, but the second syndrome waits for the decoder from 1000 to 3000 ns. The
compiler starts the second measurement later instead, and the total time stays 5000 ns. `parallel_source` is the
source for the machine with two decoders. All listings use two qubits. The two checked listings state equal
upper and lower time bounds.

If a syndrome is written in one call and decoded in another, without a contract for its delay, the compiler
keeps the order of the source.

## Check

From the repository root:

```sh
python3 -m ftq_vm.decode_response FormalRV/Examples/DecodeResponse/queued_source.sysprog \
  FormalRV/Examples/DecodeResponse/queued_checked.sysprog
python3 -m unittest ftq_vm.test_decode_response
dune runtest --root ftq_vm/ocaml
```

The first command compares the delays of two listings and prints `"maximum_response_ns": 2000`. With
`queued_unsafe` as the second file it answers `RESPONSE_BOUND`. The resource VM does not compare delays: it
validates all five listings at the times above
([`decode_response.cases`](../../../ftq_vm/ocaml/test/cases/decode_response.cases)).

No Lean module checks the files of this folder. Bounded delays do not bound the time between two rounds of
extraction, and they say nothing about a logical error rate.
