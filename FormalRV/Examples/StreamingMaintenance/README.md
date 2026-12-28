# StreamingMaintenance: decoding in batches

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

If a long idle period measures all its rounds first and decodes afterwards, the first syndrome waits longer with every
additional round. The compiler therefore extracts and decodes a few rounds at a time. The example is the maintenance of
one `[[4,2,2]]` block with the checks `+XXXX` and `+ZZZZ`. The loops of `ordinary.sysprog`, which has three rounds in a
batch:

```
  for 0 <= rv_maint_decode < 1 - (1 - ordinary) + (ordinary - 1)/3 every 26100 ns:
    for 0 <= rv_maint_round < 3 - (3 - (ordinary - rv_maint_decode*3)) every 7700 ns:
      …
```

The parameter `ordinary` is the number `n` of rounds. Since subtraction stops at 0, the outer bound is `ceil(n/3)` and
the inner one `min(3, n - 3j)` in batch `j`; the last batch may be shorter.

## Times

A round takes `P` = 7,700 ns: two checks with a preparation, a route and a measurement of 1,000 ns each and four
two-qubit gates of 200 ns, and one `H` of 100 ns. A batch has `K` rounds, as many as the classical bandwidth of 2
bits/us can send during the decoder latency `L`; a round has 2 bits. For `n` rounds the program takes
`n*P + ceil(n/K)*L`. The stored listings have `n = 5`:

| Listing | `L` | `K` | Completion | Longest wait | Limit `K*P + L` |
|---|---:|---:|---:|---:|---:|
| `rv_maint_round` | 1,500 ns | 1 | 5 × 7,700 + 5 × 1,500 = 46,000 ns | 5,300 ns | 9,200 ns |
| `rv_maint_decode` | 2,000 ns | 2 | 5 × 7,700 + 3 × 2,000 = 44,500 ns | 13,500 ns | 17,400 ns |
| `ordinary` | 3,000 ns | 3 | 5 × 7,700 + 2 × 3,000 = 44,500 ns | 22,200 ns | 26,100 ns |

The wait is the time from the end of a measurement to the end of its decoding. It does not depend on `n`. The peak is
5 qubits: four data qubits and one ancilla.

The names of the parameters test the compiler: in the first two listings the parameter has the name of a loop variable,
and the compiler renames the variable.

The contracts also state a lower bound of `1700*n` ns, the time of the gates of `n` rounds on the only gate slot. The
schedules above are not optimal: [IdleMaintenance](../IdleMaintenance/README.md) overlaps extraction and decoding and
needs 40,500 ns for the program of `rv_maint_decode`.

## Check this example

From the repository root:

```sh
(cd compiler && dune build @test/runtest-maintenance_scope)
dune runtest --root ftq_vm/ocaml
python3 -m unittest ftq_vm.test_streaming_maintenance
```

The compiler test checks the batches and the limit on the wait for 0 to 23 rounds. The cases in
`ftq_vm/ocaml/test/cases/streaming_maintenance.cases` run the three listings with 0 to 30 and with 6,000 rounds, and
changed copies of `rv_maint_decode`:

| Change | Verdict |
|---|---|
| One qubit, gate slot, decoder or unit of a bandwidth less, or a decoder 1 ns slower | `CAPACITY_NOT_ADMITTED` |
| Another operation 1 ns slower | `QUBIT_BUSY` |
| No releases | `ANCILLA_LEAK` |
| Decoding at the start of each batch | `RECORD_NOT_READY` |
| No decoding, no routes | validated, counted in `syndrome_never_decoded` and `gate_without_route` |

The Python test also checks the waits in the table and shows that the listings in
[MaintenanceScope](../MaintenanceScope/README.md), which decode after the last round, exceed the limit with the same
completion. It simulates a state with an error and finds the same syndromes in both. The limit is a property of the
schedule, not a logical error rate. No Lean module checks the files of this folder.

To write the listings again, use a scratch folder:

```sh
mkdir -p compiler/_scratch/maintenance
(cd compiler && dune exec test/maintenance_scope.exe -- _scratch/maintenance)
```
