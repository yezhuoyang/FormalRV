# PrepPlusScope: a parameter with the name of a compiler variable

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

The source allocates `n` ancillas, then two more, and prepares only the last two in `|+⟩`. The compiler writes the
preparation as a loop, and its loop variable is normally called `rv_plus`. In `rv_plus.qec` the parameter itself has
that name:

```
alloc ancilla[0,rv_plus)
alloc ancilla[rv_plus,rv_plus + 2)
prepare |+> -> ancilla[rv_plus,rv_plus + 2)
```

The compiler then takes a fresh name, `rv_plus_1`, and the gates address the right qubits (`T` is the start of the
loop):

```
for 0 <= rv_plus_1 < 2 every 125 ns:
  @T ns  H  ancilla[rv_plus + rv_plus_1]
```

With one name for both, the loop would address other qubits, and the resources would be the same.

| Listing | Parameter | Preparation | `H` | Machine, qubits/us | Used, qubits/us | Peak qubits | Completion |
|---|---|---:|---:|---:|---:|---:|---:|
| `rv_plus` | `rv_plus` | 1,000 ns | 125 ns | 8 | 3 | 5 | 2,250 ns |
| `ordinary` | `ordinary` | 1,000 ns | 125 ns | 8 | 3 | 5 | 2,250 ns |
| `rv_plus_1` | `rv_plus_1` | 1,000 ns | 125 ns | 8 | 3 | 5 | 2,250 ns |
| `fast` | `rv_plus` | 500 ns | 70 ns | 6 | 6 | 5 | 1,140 ns |
| `slow` | `rv_plus` | 1,500 ns | 310 ns | 2 | 2 | 5 | 3,620 ns |

All have the witness 3. The two requests, for 3 and 2 qubits, run one after the other, and the machine has one gate
slot, so the completion is `2 * preparation + 2 * H`. The larger request sets the rate, `ceil(3000 / preparation)`. All
ancillas are released at the end.

## Check this example

From the repository root:

```sh
(cd compiler && dune build @test/runtest-prep_plus_scope)
dune runtest --root ftq_vm/ocaml
python3 -m unittest ftq_vm.test_prep_plus_scope
```

`ftq_vm/ocaml/test/cases/prep_plus_scope.cases` validates the listings, also at other witnesses, and refuses too
little bandwidth, no gate slot or 4 qubits (`CAPACITY_NOT_ADMITTED`), a longer gate (`QUBIT_BUSY`) and missing
releases (`LOOP`). The Python test simulates the state with an additional untouched qubit and compares it before the
release: after the release a wrong address would no longer be visible.

To write the files again, give the test program a scratch folder:

```sh
mkdir -p compiler/_scratch/prep-plus
(cd compiler && dune exec test/prep_plus_scope.exe -- _scratch/prep-plus)
```

No Lean module checks the files of this folder.
