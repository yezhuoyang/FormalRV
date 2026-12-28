# Scheduling: loops, calls and resource bounds

[Examples](../README.md) · [Resource VM](../../../ftq_vm/README.md) · [Compiler](../../../compiler/README.md)

Given the instructions and a machine, when can each instruction start? These listings are schedules of the compiler
for small bodies, often one body on two machines. Mark the interval of each operation, count the live qubits, add the
demands that overlap, and then run the resource VM:

```sh
dune build --root ftq_vm/ocaml ./resource_vm.exe
ftq_vm/ocaml/_build/default/resource_vm.exe FormalRV/Examples/SystemScheduling/parallel_gates.sysprog
```

The machine is that of [System programs by hand](../SystemAudit/README.md#the-machine): among others two gate slots, two
decoders and two factories, gates of 100 and 200 ns, measurement 300 ns, preparation and routes 1,000 ns, decoding
2,000 ns. A listing whose name says `capacity` or `bandwidth` has less of one resource.

## 1. Gate slots and bounded loops

[`parallel_gates`](parallel_gates.sysprog) has four data qubits:

```
  @0 ns  H  data[0]
  @0 ns  H  data[1]
  @100 ns  H  data[2]
  @100 ns  H  data[3]
```

Two slots run the gates in pairs: 4 qubits, 200 ns. [`gate_capacity`](gate_capacity.sysprog) has one slot and needs
400 ns. The four gates take 400 ns of slot time, so two slots need at least 400 / 2 = 200 ns: the first schedule is
optimal.

[`nested_calls`](../SystemAudit/nested_calls.sysprog) repeats a call of 100 ns on one qubit:

```
  for 2 <= i < 4 every 200 ns:
    for 5 <= j < 7 every 100 ns:
      @0 ns  call pulse(0)
```

Both loops run twice. The time counts from the first iteration, not from index 0, so the calls start at 0, 100, 200
and 300 ns: 1 qubit, 400 ns. A loop with the bounds 5 and 3 runs no iteration
([`empty_loop`](../SystemAudit/empty_loop.sysprog)).

## 2. Concurrent services and decoder contention

[`parallel_readout`](parallel_readout.sysprog) measures two qubits and decodes both results:

```
  @0 ns  measure  basis=Z  data[0]  -> c[0]
  @0 ns  measure  basis=Z  data[1]  -> c[1]
  @300 ns  c[0] -> decode_syndrome  rounds=1
  @300 ns  c[1] -> decode_syndrome  rounds=1
```

With two decoders both results are ready at 300 + 2,000 = 2,300 ns. With one,
[`decoder_capacity`](decoder_capacity.sysprog) decodes the second result from 2,300 to 4,300 ns. The peak is 2 qubits in
both, since a measurement does not release its qubit.

A measurement sends 1 bit in 300 ns, `ceil(1000 / 300)` = 4 bits/us, both together 8. A decoder call reads 1 bit in
2,000 ns, rounded up to 1 bit/us. If the machine of `parallel_readout` has one decoder or 7 bits/us and the start times
stay, the VM refuses the listing with `CAPACITY_NOT_ADMITTED`.

## 3. Retained calls and private memory

A call stays one unit for the scheduler. It reserves its qubits and the services in its `spec` for its whole span. In
[`disjoint_calls`](disjoint_calls.sysprog) the gadget has a gap:

```
gadget pulse[data: 1, ancilla: 0, c: 0, syndrome: 0](q) spans 1000 ns:
  @0 ns  H  data[q]
  @900 ns  H  data[q]
```

Calls on two qubits run together. Calls on the same qubit run one after the other
([`shared_call_exclusion`](shared_call_exclusion.sysprog)); the gap is not used. In
[`private_calls`](private_calls.sysprog) each call prepares two ancillas for 1,000 ns, applies one `H` and releases
them.

| Listing | Call starts | Peak qubits | Completion |
|---|---|---:|---:|
| `disjoint_calls` | 0, 0 ns | 2 | 1,000 ns |
| `shared_call_exclusion` | 0, 1,000 ns | 1 | 2,000 ns |
| `private_calls` | 0, 0 ns | 4 | 1,100 ns |
| `private_call_capacity`, 2 physical qubits | 0, 1,100 ns | 2 | 2,200 ns |

The resource VM is less strict than the scheduler: it validates a second `pulse` that starts in the gap of the first.
The Python VM refuses it (`CALL_OWNERSHIP`). [CallMemory](../CallMemory/README.md) shows the difference between the
memory that a call reserves and the memory it uses.

## 4. Returned storage and caller cleanup

A gadget can hand an ancilla to its caller. Its `spec` then has `returned_ancilla_qubits: 1 total`, and the caller
releases the qubit. The program of [`returned_preparation`](returned_preparation.sysprog):

```
  @0 ns  call prepareReturn(0)
  @0 ns  call prepareReturn(1)
  @1000 ns  H  ancilla[0]
  @1000 ns  H  ancilla[1]
  @1100 ns  release_ancilla  count=1  ancilla[0]
  @1100 ns  release_ancilla  count=1  ancilla[1]
```

The peak is 2 qubits and the completion 1,100 ns. No schedule is faster, because each `H` waits for its preparation:
1,000 + 100 ns. With one physical qubit ([`returned_capacity`](returned_capacity.sysprog)) the second call waits for the
release at 1,100 ns, not for the end of the first call at 1,000 ns, and the program takes 2,200 ns. A second call at
1,000 ns is refused with `CAPACITY_NOT_ADMITTED`.

## Upper bounds, lower bounds and proof scope

A validated listing shows that this schedule fits its machine and its budget. The `runtime` in a contract is an upper
bound. A lower bound must hold for every schedule of the same instructions, as the two bounds in sections 1 and 4 do; it
does not exclude another algorithm. [`BOUND_SEMANTICS.md`](../SystemAudit/BOUND_SEMANTICS.md) treats this in detail.

The compiler's [scheduler](../../../compiler/lib/legacy_r2/resource_schedule.ml) tries several orders of priority and
keeps the shortest schedule. This need not be the best one. A loop with symbolic bounds stays a loop. The scheduler is
not proved correct; its output is checked. The checks concern resources, not the quantum state, and no Lean module
checks the files of this folder.

## All listings

[`expected.json`](expected.json) has the same numbers.

| Listing | Peak qubits | Completion (ns) | Calculation |
|---|---:|---:|---|
| `parallel_gates` | 4 | 200 | Four gates of 100 ns, two gate slots |
| `gate_capacity` | 4 | 400 | The same gates, one slot |
| `dependency_chain` | 2 | 200 | Two gates on `data[0]`, one after the other, and one on `data[1]` |
| `parallel_preparation` | 4 | 1,100 | Two preparations of two qubits, then `H` gates |
| `preparation_bandwidth` | 4 | 2,100 | 2 prepared qubits/us: one preparation after the other |
| `live_qubit_capacity` | 2 | 2,200 | 2 physical qubits: the second preparation waits for the release |
| `parallel_routing` | 4 | 1,200 | Two routes, then two `CNOT` gates |
| `routing_bandwidth` | 4 | 2,200 | 2 routed qubits/us: one route after the other |
| `parallel_readout` | 2 | 2,300 | Two measurements, then two decodings |
| `decoder_capacity` | 2 | 4,300 | One decoder: one decoding after the other |
| `classical_bandwidth` | 2 | 2,600 | 4 bits/us: one measurement after the other until 600 ns, then two decodings |
| `parallel_magic` | 6 | 6,000 | Two outputs, two factories with two workspace qubits each |
| `factory_capacity` | 4 | 11,000 | One factory; its workspace is released before the next request |
| `disjoint_calls` | 2 | 1,000 | Two calls on different qubits |
| `shared_call_exclusion` | 1 | 2,000 | Two calls on one qubit |
| `private_calls` | 4 | 1,100 | Two calls with two ancillas each |
| `private_call_capacity` | 2 | 2,200 | The same on 2 physical qubits |
| `returned_preparation` | 2 | 1,100 | Two returned ancillas, then `H` gates and the release by the caller |
| `returned_capacity` | 1 | 2,200 | The same on 1 physical qubit |
| `returned_magic` | 6 | 6,100 | Two calls return a magic state each, then `H` gates |
| `recycled_private_parallel` | 2 | 2,000 | Each call uses two ancilla names one after the other, on one qubit |
| `recycled_private_capacity` | 1 | 4,000 | The same on 1 physical qubit |
| `nested_recycled_private` | 2 | 4,000 | Two calls, each with two such calls inside |
| `bounded_loop` | 4 | 200 | A loop of four gates, expanded, two gate slots |
| `compiled_prepare_two` | 2 | 1,100 | Preparation of two qubits in the plus state, compiled from `.qec` |
| `compiled_prepare_five` | 5 | 1,300 | The same for five qubits: the `H` gates in groups of 2, 2 and 1 |

The last two listings have their `.qec` and `.machine` files beside them.

## Check this example

From the repository root:

```sh
(cd compiler && dune build @test/runtest-resource_schedule)
dune runtest --root ftq_vm/ocaml
```

`compiler/test/resource_schedule.ml` schedules the bodies and compares the results with the table.
`ftq_vm/ocaml/test/cases/scheduling_audit.cases` runs all 26 listings and refuses changed copies: each capacity lowered
below its use, a gate before the end of its preparation, a budget 1 ns too small.

To write the listings again, use a scratch folder:

```sh
mkdir -p compiler/_scratch/scheduling
(cd compiler && dune exec test/resource_schedule.exe -- _scratch/scheduling)
```

One listing comes out differently: `bounded_loop` keeps its loop and takes 400 ns.
