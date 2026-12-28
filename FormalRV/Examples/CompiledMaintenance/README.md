# CompiledMaintenance: error correction on idle blocks as printed circuits

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

While one block of a program is measured, the others still need error correction. These listings contain that
maintenance as ordinary preparations, routes, gates and measurements, so the VM charges it like any other work.

The code is the `[[4,2,2]]` code with checks `XXXX` and `ZZZZ`. The source of the `rounds_*` listings holds two
blocks and asks for syndrome extraction on block 0:

```
program[LogicData: 2, c: 0, ancilla: rounds*2] (FourTwoTwo[2] LogicData):
  extract LogicData[0][0] rounds=rounds using ancilla[0,rounds*2) -> syndrome[0,rounds*2)
  decode rounds=rounds syndrome[0,rounds*2)
```

The compiler adds the same rounds on block 1. The `family_*` listings prepare a batch of encoded blocks and
maintain each of them once.

| File | Peak qubits | Final time (ns) | Operations |
|---|---:|---:|---:|
| `rounds_0.sysprog` | 8 | 0 | 0 |
| `rounds_1.sysprog` | 9 | 19,400 | 36 |
| `rounds_3.sysprog` | 9 | 50,200 | 104 |
| `rounds_5.sysprog` | 9 | 81,000 | 172 |
| `family_0.sysprog` | 0 | 0 | 0 |
| `family_1.sysprog` | 6 | 10,700 | 20 |
| `family_2.sysprog` | 10 | 20,400 | 38 |

## The numbers by hand

One-qubit gates take 100 ns, two-qubit gates 200 ns, decoding 2,000 ns; preparation, measurement and a route
take 1,000 ns each.

- **One round.** The X check takes 1,000 + 100 + 1,000 + 4 × 200 + 1,000 = 3,900 ns. The Z check needs no `H`
  and takes 3,800 ns. Together 7,700 ns.
- **`rounds_*`.** `r` rounds on each of two blocks and two decodes take `2*r*7700 + 2*2000` ns for `r > 0`.
  Eight data qubits and one check ancilla give 9 qubits. A decode reads `2*r` bits in 2 us, which is `r`
  bits/us. At `r = 0` no decode runs and the eight data qubits remain.
- **`family_*`.** Preparing `4*blocks` ancillas takes 1,000 ns; each block then takes one round and one decode,
  9,700 ns. The two check ancillas overlap, so the peak is `4*blocks + 2`. The machine has 8 qubits/us of
  preparation, just enough for two blocks. All ancillas are released at the end. With no blocks nothing is
  allocated.

## Checks

| File | What it checks |
|---|---|
| [`compiled_maintenance.cases`](../../../ftq_vm/ocaml/test/cases/compiled_maintenance.cases) | The resource VM on the table and on 2, 7 and 16 rounds, and on changed listings |
| [`explicit_maintenance.ml`](../../../compiler/test/explicit_maintenance.ml) | Compiles the `rounds_*` source and builds the `family_*` listings |
| [`test_compiled_maintenance.py`](../../../ftq_vm/test_compiled_maintenance.py) | The same listings in the Python VM |
| [`test_maintenance_quantum.py`](../../../ftq_vm/test_maintenance_quantum.py) | A small state-vector simulation of the printed gates on a logical Bell pair, with each syndrome bit flipped in turn |
| [`Source.lean`](Source.lean) | The typed `.qec` source for each count |

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
python3 -m unittest ftq_vm.test_compiled_maintenance ftq_vm.test_maintenance_quantum
```

The resource VM refuses a machine with less routing, preparation, decoding or qubits than the listing needs
(`CAPACITY_NOT_ADMITTED`), the release of a block before its maintenance (`USE_AFTER_RELEASE`) and a decode of
no rounds (`COUNT`). It validates `rounds_1` without one of its routes and reports `gate_without_route`; the
Python VM refuses that listing (`ROUTE_REQUIRED`), see
[VM_RULES_PYTHON_ONLY_2026-10-11.md](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md).

## Limits

- The listings are stored files. The current compiler prints the `rounds_*` programs in another form with a
  different time, so compare the VM with the stored listings, not with a new export.
- Maintenance is inserted at extractions, preparations and re-encodings. That every block is protected at all
  times is not proved.
- The compiler refuses to maintain, inside a loop, an encoded block that was allocated outside it. A block
  allocated under a guard is not available after the guard.
- The schedules are upper bounds, not optimal ones.
