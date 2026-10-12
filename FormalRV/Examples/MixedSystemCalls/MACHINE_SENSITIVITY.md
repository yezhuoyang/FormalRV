# Machine sensitivity of the nested mixed workload

## Positive schedule and active constraints

The actual text has 54 primitive instructions inside mixed nested gadget calls and loops. Its
admitted schedule finishes at 23,800 ns with a peak of 6 physical qubits. Data, caller ancillas,
magic outputs and private factory workspace are accounted for by the same physical ledger.
Workspace and outputs are explicitly released.

The actual flattened service peaks are:

| Machine field | Peak | Unit |
| --- | ---: | --- |
| factories | 1 | total |
| max_parallel_gates | 2 | total |
| decoders | 2 | total |
| classical_data_bandwidth | 21 | bits/us |
| qubit_routing_bandwidth | 4 | qubits/us |
| ancilla_bandwidth | 2 | qubits/us |

These are instantaneous execution peaks. Encapsulated gadget contracts also reserve services
throughout each call interval: the parent calls reserve up to 40 bits/us. The declared machine
supplies 40. A flattened peak of 21 does **not** authorize weakening that opaque call reservation.

## Independent executable audit

Run from the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

The cases of `ftq_vm/ocaml/test/cases/machine_sensitivity.cases` change precisely one machine
field of `mixed_two.sysprog` and retain the identical scheduled body, gadgets, and specifications.
The resource VM refuses each of the 14 (`CAPACITY_NOT_ADMITTED` 7, `QUBIT_BUSY` 5, `CALL_SPAN` 2).
It validates the baseline at 23,800 ns with 6 qubits.
