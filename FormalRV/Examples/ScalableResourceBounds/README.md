# ScalableResourceBounds: lower bounds beside upper bounds

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

A schedule shows that a program can run in some time: an upper bound. A lower bound must hold for every schedule of the
same instructions, so it can only use the instructions and the machine, never the start times. A program contract can
state both:

```
spec program:
  resource { qubits_min: 9 total, qubits: 20 total, runtime_min: 10550 ns, runtime: 25700 ns }
```

Three arguments give a lower bound on the time:

- **Dependence.** A decoder waits for the measurement that writes its record.
- **Service work.** Demand times duration, added over all instructions, divided by the capacity of the machine.
- **One instruction.** The program takes at least as long as its longest instruction.

The initial data qubits, or the ancillas of one release, bound the qubits from below.

## One surface-code round, two schedules

[`parallel.qec`](parallel.qec) extracts the 8 syndromes of a distance-3 surface code and decodes them.
`causal.sysprog` runs the 8 checks one after the other, `parallel.sysprog` overlaps them. Both contain the same
instructions, with the same order on every qubit and record.

| Listing | Completion | Peak qubits | `runtime_min` | Reason |
|---|---:|---:|---:|---|
| `causal` | 25,700 ns | 10 | 10,550 ns | Measurement 550 ns, then decoding 10,000 ns |
| `parallel` | 16,725 ns | 17 | 10,550 ns | The same |
| `service` | 16,725 ns | 17 | 2,000 ns | 8 routes move 32 qubits for 1,000 ns at 16 qubits/us |

`qubits_min` is 9, the data qubits. `service` is `parallel` with a weaker claim. The numbers of the machine are
examples, not those of a paper.

## Small programs

| Listing | What it contains | Completion | Peak qubits | Lower bounds | Reason for `runtime_min` |
|---|---|---:|---:|---|---|
| `loop_chunks` | Loop of 64 calls with one 137 ns gate | 8,768 ns | 1 | 8,768 ns, 1 | 64 gates, one gate slot |
| `wide_ledger` | 3 gates of 137 ns on 65 qubits | 411 ns | 65 | 411 ns, 65 | 3 gates, one gate slot |
| `primitive_local` | One call that prepares 2 ancillas and applies 3 gates | 1,600 ns | 3 | 1,301 ns, 1 | One preparation |
| `clocked_primitive_local` | The same call at 321 ns | 1,921 ns | 3 | 1,301 ns, 1 | One preparation |
| `looped_private_ports` | 3 iterations, a fresh ancilla name in each | 3,300 ns | 4 | 2,100 ns, 3 | 3 preparations of 700 ns, 2 qubits/us each |
| `permuted_ports` | Data arguments in the order 1, 0 | 2,587 ns | 3 | 1,700 ns, 2 | One decoding |
| `permuted_decoder_band` | Records written in the order 12, 11, read as `11:12` | 2,600 ns | 2 | 2,600 ns, 2 | Measurement 900 ns, then decoding 1,700 ns |
| `repeated_route_history` | 3 calls: route, `CNOT`, measure, decode | 7,800 ns | 2 | 3,300 ns, 2 | 3 decodings of 1,100 ns, one decoder |
| `arithmetic_route_history` | The same with addresses such as `data[0 + 0]` | 7,800 ns | 2 | 3,300 ns, 2 | The same |
| `mixed_call_decoder` | The same with the decoder outside the call | 7,800 ns | 2 | 3,300 ns, 2 | The same |
| `variable_call_decoder` | Calls with 0, 1 and 2 samples | 9,000 ns | 2 | 3,600 ns, 1 | Classical data, see below |

The completion is that of the last call, which may return after its last instruction: in `primitive_local` the work ends
at 1,575 ns and the call returns at 1,600 ns. `loop_chunks`, `wide_ledger` and `permuted_decoder_band` reach their lower
bounds, so no schedule is faster or uses fewer qubits. The others leave a gap.

`variable_call_decoder` measures 3 records in 500 ns each and decodes them in 700 ns each. Both send 1 bit at a rounded
rate of 2 bits/us, the capacity of the machine, so they need at least 3 × 500 + 3 × 700 = 3,600 ns.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
python3 -m ftq_vm.sysprog FormalRV/Examples/ScalableResourceBounds/loop_chunks.sysprog --json
python3 -m unittest ftq_vm.test_scalable_resources
```

The resource VM checks the upper bounds. It reads `qubits_min` and `runtime_min` but does not check them. The Python VM
does: it prints its own lower bounds as `lower_bound_evidence` and refuses a larger claim with
`LOWER_BOUND_UNSUPPORTED`. [The list of rules that only the Python VM
has](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md) includes this one. No Lean module checks the files of
this folder.

The unit test also compiles `parallel.qec` with the `qec_sys` program, which it builds first unless `QEC_SYS` names one.
To do the same by hand:

```sh
mkdir -p compiler/_scratch/bounds
(cd compiler && dune exec bin/qec_sys.exe -- ../FormalRV/Examples/ScalableResourceBounds/parallel.qec --machine ../FormalRV/Examples/ScalableResourceBounds/parallel.machine --system-spec ../FormalRV/Examples/ScalableResourceBounds/parallel.sysspec -o _scratch/bounds/parallel.sysprog)
```

With `service.sysspec` it gives `service.sysprog`.

Changes that the tests make (the cases are in `ftq_vm/ocaml/test/cases`, in a file named after the listing; those of the
first two listings are in `scalable_resources.cases`, those of `primitive_local` in `primitive_local_assembly.cases`):

| Listing | Change | Resource VM | Python VM, if different |
|---|---|---|---|
| `loop_chunks` | Gate of 138 ns | `CALL_SPAN` | |
| `loop_chunks` | Gate of 136 ns, same bound | validated | `LOWER_BOUND_UNSUPPORTED` |
| `loop_chunks` | Gate of 136 ns, calls every 136 ns, bounds 8,704 ns | validated | |
| `wide_ledger` | 64 qubits | `QUBIT_CAPACITY` | |
| `wide_ledger` | 2 gate slots, same bound | validated | `LOWER_BOUND_UNSUPPORTED` |
| `parallel` | A route 50 ns earlier, before the last gate of the old route | validated, `gate_without_route` | `ROUTE_REQUIRED` |
| `looped_private_ports` | One ancilla name for all iterations | `LOOP_PRIVATE_ALIAS` | |
| `variable_call_decoder` | Ancilla names used again by the next call | `SSA_REALLOCATION` | |
| `permuted_decoder_band` | Decoding at 899 ns | `RECORD_NOT_READY` | |
| `permuted_decoder_band` | Decoder reads only record 11 | validated, `syndrome_never_decoded` | `PENDING_SYNDROME` |
| `repeated_route_history` | Calls every 2,599 ns | `CAPACITY_NOT_ADMITTED` | |
| `arithmetic_route_history` | Address with an unknown name | `UNBOUND_PARAMETER` | |

A name such as `gate_without_route` after "validated" is a count in `protocol_findings`, which the resource VM reports
without refusing. The cases also lower the capacities and raise the latencies that each program uses.
