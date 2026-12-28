# ScalarScope: every scalar name must be declared

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

A `.qec` program uses scalar names in addresses, ranges, loop bounds and arguments. The compiler checks that each is a
parameter, a formal parameter of the gadget or an enclosing loop variable. It does so on the program as written, before
it simplifies: `missing - missing` folds to 0, and a check of the output would not see the undeclared name.

The example passes the parameter `k` to a gadget. From `scope90.qec`:

```
params  k
witness k=3

gadget touchSized[LogicData: 3, c: 0, ancilla: 0](FiveQubit[n] LogicData, n):
  frame Z[LogicData[n - 1][0]]

program[LogicData: k, c: 0, ancilla: 0] (FiveQubit[k] LogicData):
  touchSized(LogicData, k)
```

`n` is bound to `k`, and the frame update acts on the last of the `k` blocks. The compiled gadget keeps the names:

```
gadget touchSized[data: k*5, ancilla: rv_pabase, c: 0, syndrome: 0](n, rv_pabase) spans 90 ns:
  @0 ns  pauli_frame_update  Z data[(n - 1)*5:(n - 1)*5 + 4]
```

| Listing | Frame update | Physical qubits at `k = 3` | Completion |
|---|---:|---:|---:|
| `scope90.sysprog` | 90 ns | 5 × 3 = 15 | 90 ns |
| `scope170.sysprog` | 170 ns | 5 × 3 = 15 | 170 ns |

Each `.qec` has the `.machine` and `.sysspec` it was compiled with beside it.

## The check

[`qec_scalar_scope.ml`](../../../compiler/lib/qec_admission/qec_scalar_scope.ml) visits every statement and every
gadget, also one that is never called. A loop's bounds are read in the outer scope; its body also sees the loop
variable, which is unknown again after the loop. The name of a code block family is not a scalar.

[`QecScalarScope.lean`](../../Compile/Admission/QecScalarScope.lean) defines the same check on the Lean syntax and
proves:

| Theorem | Statement |
|---|---|
| `check_sound`, `check_complete` | The check accepts a program body exactly when it satisfies the inductive definition `Scoped` |
| `every_declared_body` | In an accepted file the program and every gadget body are `Scoped` |
| `eval_congr`, `statement_eval_congr` | The value of an accepted expression depends only on the declared names |

The check covers names only: not whether a table exists, an index is in range or a record is ready.

## Check this example

From the repository root:

```sh
(cd compiler && dune build @test/runtest-qec_scalar_scope)
dune runtest --root ftq_vm/ocaml
lake build FormalRV.Compile.Admission.QecScalarScope
```

The compiler test refuses 19 statements with an undeclared name, 6 programs that hide one in a call, an empty loop or a
guard or use a loop variable outside its loop, and 5 malformed files. It accepts a program with 100,000 calls.

`ftq_vm/ocaml/test/cases/qec_scalar_scope.cases` runs the listings and changed copies of them:

| Change | Verdict |
|---|---|
| `k = 1`, `2`, `3` | 5, 10, 15 qubits |
| `k = 4` | `QUBIT_CAPACITY`: 20 qubits on a machine with 15 |
| The call passes the undeclared name `missing` | `UNBOUND_PARAMETER` |
| A longer frame update | `CALL_SPAN` |

No Lean module checks the files of this folder. To write them again, use a scratch folder:

```sh
mkdir -p compiler/_scratch/scalar-scope
(cd compiler && dune exec test/qec_scalar_scope.exe -- _scratch/scalar-scope)
```
