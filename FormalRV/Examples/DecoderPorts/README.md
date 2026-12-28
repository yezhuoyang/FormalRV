# DecoderPorts: a syndrome that leaves a gadget before it is decoded

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

This example extends [DecodeResponse](../DecodeResponse/README.md) to calls: a gadget measures, and its caller
decodes.

```
gadget sample[data: 2, ancilla: 0, c: 0, syndrome: 2](q, slot) spans 1000 ns:
  @0 ns  measure  basis=Z  data[q]  -> syndrome[slot]
gadget wrapped[data: 2, ancilla: 0, c: 0, syndrome: 2](q, slot) spans 1500 ns:
  @500 ns  call sample(q, slot)
```

For each gadget the compiler records which syndrome it writes and when that is ready. A parent uses the summary
of its child, and the caller schedules with these summaries, without opening the calls.

## The schedules by hand

The program calls `wrapped` on two data qubits and decodes both syndromes; a decode takes 2000 ns.

| Listings | Measurement | Decoders | Source | Schedule | Stated lower bound |
| --- | ---: | ---: | ---: | ---: | ---: |
| `nested_1000_*` | 1000 ns | 2 | 7000 ns | 3500 ns | 3000 ns |
| `nested_1700_*` | 1700 ns | 2 | 8400 ns | 4200 ns | 3700 ns |
| `queued_*` | 1000 ns | 1 | 7000 ns | 5500 ns | 5000 ns |

- **Two decoders.** Both calls start at 0 ns and both decodes at the return: 500 + 1000 + 2000 = 3500 ns. For
  the source, two such units run one after the other: 7000 ns.
- **One decoder.** `queued_unsafe` starts both calls at 0 ns. It also ends at 5500 ns, but the second syndrome
  is decoded only 4000 ns after its measurement. `queued_checked` starts the second call at 2000 ns. The time is
  the same, and each decode ends 2000 ns after its measurement, as in the source.

The program of `queued_checked.sysprog`:

```
@0 ns  call wrapped(0, 0)
@1500 ns  syndrome[0] -> decode_syndrome  rounds=1
@2000 ns  call wrapped(1, 1)
@3500 ns  syndrome[1] -> decode_syndrome  rounds=1
```

All listings use two qubits. The lower bounds add the measurement and the decodes that cannot overlap, and leave
out the 500 ns before the measurement; so they stay below the schedules.

The compiler does not pair a call with its decode when the gadget allocates private qubits or returns qubits. It
refuses to summarize a syndrome that is written under a condition or that comes from outside.

## Check

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
python3 -m unittest ftq_vm.test_decoder_ports
```

The cases in [`decoder_ports.cases`](../../../ftq_vm/ocaml/test/cases/decoder_ports.cases) validate the seven
listings. They refuse fewer decoders or less bandwidth (`CAPACITY_NOT_ADMITTED`), one qubit (`QUBIT_CAPACITY`),
two calls on one data qubit (`QUBIT_BUSY`) and a decode 1 ns early (`RECORD_NOT_READY`). The resource VM also
validates `queued_unsafe`: the delay is checked by the [Python test](../../../ftq_vm/test_decoder_ports.py), not
by the resource VM. No Lean module checks the files of this folder.
