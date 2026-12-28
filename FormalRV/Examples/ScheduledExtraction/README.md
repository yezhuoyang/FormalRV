# ScheduledExtraction: timing the stabilizer checks of two small codes

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

The example compiles syndrome extraction for the LP2 code `[[6,2,2]]` and the Steane code `[[7,1,3]]`. From
`lp2_one.qec`:

```
program[LogicData: 1, c: 0, ancilla: 4] (LP2[1] LogicData):
  extract LogicData[0][0] rounds=1 using ancilla[0,4) -> syndrome[0,4)
  decode rounds=1 syndrome[0,4)
```

The compiler measures the checks one after the other, each with one ancilla. The first X check of `lp2_one.sysprog`:

```
  @0 ns  request_ancilla  count=1  ancilla[abase]
  @1000 ns  H  ancilla[abase]
  @1100 ns  route  ancilla[abase], data[dbase:dbase + 3]
  @2100 ns  CNOT  ancilla[abase], data[dbase]
  @2300 ns  CNOT  ancilla[abase], data[dbase + 1]
  @2500 ns  CNOT  ancilla[abase], data[dbase + 2]
  @2700 ns  CNOT  ancilla[abase], data[dbase + 3]
  @2900 ns  measure  basis=X  ancilla[abase]  -> syndrome[cbase]
  @3900 ns  release_ancilla  count=1  ancilla[abase]
```

An X check of weight 4 takes 1,000 + 100 + 1,000 + 4 × 200 + 1,000 = 3,900 ns, a Z check, without the `H`, 3,800 ns.
LP2 has two checks of each kind, 15,400 ns a round; the Steane code has three, 23,100 ns. Decoding adds 2,000 ns.

| Listing | Contents | Completion | Peak qubits |
|---|---|---:|---:|
| `lp2_one` | One round | 17,400 ns | 7 |
| `lp2_two` | Two rounds, one decoding of all 8 syndromes | 32,800 ns | 7 |
| `lp2_slow` | One round; preparation 2,000 ns, decoding 4,000 ns | 23,400 ns | 7 |
| `steane_one` | One round | 25,100 ns | 8 |
| `steane_two` | Two rounds, one decoding of all 12 syndromes | 48,200 ns | 8 |
| `steane_slow` | One round; preparation 2,000 ns, decoding 4,000 ns | 33,100 ns | 8 |
| `lp2_parallel` | One round on each of two blocks, two gate slots | 17,400 ns | 14 |
| `lp2_serial` | The same with one gate slot | 32,800 ns | 13 |
| `record_frame` | A gadget writes `c[3]`, the program decodes it at 1,000 ns | 3,000 ns | 1 |

The last three test the scheduler of the compiler. It must use the addresses that a call really has: two calls on
different blocks may overlap, and a decoder waits for the call that writes its record. `lp2_serial` stays serial because
each call reserves one gate slot for its whole span.

Each of the first six listings has the `.qec`, `.machine` and `.spec` it was compiled with beside it. The machine values
are examples, not those of hardware.

## Check this example

From the repository root:

```sh
mkdir -p compiler/_scratch/extraction
(cd compiler && dune exec test/scheduled_extraction.exe -- _scratch/extraction)
dune runtest --root ftq_vm/ocaml
```

The first command compiles the nine listings into a scratch folder and checks their completions and peaks. The VM cases
in `ftq_vm/ocaml/test/cases/scheduled_extraction.cases` run the stored ones and changed copies of them:

| Listing | Change | Verdict |
|---|---|---|
| `lp2_parallel` | One gate slot, one decoder, or one unit of a bandwidth less than used | `CAPACITY_NOT_ADMITTED` |
| `lp2_one` | No decoding | validated, counted in `syndrome_never_decoded` |
| `lp2_one` | Two checks write the same syndrome | validated, counted in `record_overwrite` |
| `late_h` | The first `H` stands before its `CNOT`s in the file but starts after them | validated |

`late_h.sysprog` is a copy of `lp2_one` with a wrong circuit: without the `H` at the start the check does not measure
the X stabilizer. The resource VM takes the order from the start times and does not compare it with the order of the
lines; the Python VM does and refuses the listing with `DEPENDENCY_ORDER`. This is one of the [rules that only the
Python VM has](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md).

No Lean module checks the files of this folder.
