# Decoder response preservation

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These small compiler scheduling fixtures expose a resource-valid schedule that worsens a
syndrome response bound. All files contain an explicit machine and a program resource contract.
There are no gadget calls in these fixtures, so no gadget contract is needed.

| Machine | Measurement latency | Decoder latency | Decoders | Optimal runtime | Peak qubits |
| --- | ---: | ---: | ---: | ---: | ---: |
| queued | 1000 ns | 2000 ns | 1 | 5000 ns | 2 |
| parallel | 1000 ns | 2000 ns | 2 | 3000 ns | 2 |

The source measures qubit 0, decodes its record, then measures qubit 1 and decodes its record.
Its runtime is 6000 ns. Each syndrome is decoded within 2000 ns of measurement completion.

`queued_unsafe.sysprog` is an intentional negative comparison: both measurements start at 0 ns,
then the decoder runs at 1000 and 3000 ns. All physical resource constraints hold, but the second
syndrome waits 4000 ns. Ordinary resource admission alone cannot establish response preservation.

`queued_checked.sysprog` starts the second measurement at 2000 ns. The decoder starts at
3000 ns, so both delays remain 2000 ns and runtime remains 5000 ns. The compiler schedules the
two adjacent measurement/decoder protocols using their individual service phases, while keeping
each protocol's data footprint exclusive throughout its whole interval.

`parallel_checked.sysprog` starts both measurements at 0 ns and both decoders at 1000 ns.
The two checked outputs explicitly declare matching runtime upper and lower bounds.

The compiler uses hash-based producer inference,
tested on 100000 events. Cross-call syndrome dependencies without response port contracts cause
the optimizer to retain the source schedule. This is a supported-scope limitation, not a proof
of arbitrary cross-call optimization or of universal OCaml compiler correctness.

The independent comparison can be run from the repository root:

```text
python3 -m ftq_vm.decode_response FormalRV/Examples/DecodeResponse/queued_source.sysprog FormalRV/Examples/DecodeResponse/queued_checked.sysprog
python3 -m unittest ftq_vm.test_decode_response
```

The resource VM validates all five listings at 2 qubits: both sources at 6000 ns, the checked
outputs at 5000 and 3000 ns, and the intentional negative comparison at 5000 ns. These are cases
of [`decode_response.cases`](../../../ftq_vm/ocaml/test/cases/decode_response.cases), run by
`dune runtest --root ftq_vm/ocaml`. Response preservation is the separate comparison above.

Still open: automatic response contracts across arbitrary gadget ports; continuous maintenance
coverage of every live encoded block; a universal correctness proof connecting executable OCaml
lowering, reordering, and SSA to QEC semantics; and the three complete paper resource theorems.
Response preservation alone does not bound gaps between successive syndrome extractions or
establish any logical error-rate guarantee.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
python3 -m unittest ftq_vm.test_decode_response
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
