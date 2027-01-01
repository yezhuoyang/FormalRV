# LocalGadgetScaling: deep call trees and shared expressions

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

A program with half a million gates can be a listing of a few lines, if the compiler and the VM treat a gadget
once and reuse the result. The two listings are call trees in which `layerK` calls `layerK-1` twice:

```
gadget layer0[data: q + 1, ancilla: 0, c: 0, syndrome: 0](q) spans 100 ns:
  @0 ns  H  data[q]
gadget layer4[data: q + 1, ancilla: 0, c: 0, syndrome: 0](q) spans 1600 ns:
  @0 ns  call layer3(q)
  @800 ns  call layer3(q)
program[data: 2, ancilla: 0, c: 0, syndrome: 0]:
  @0 ns  call layer4(0)
  @0 ns  call layer4(1)
```

| Listing | Gadgets | Gates `H` | Time | Peak qubits |
|---|---:|---:|---:|---:|
| `nested_pair.sysprog` | 5 | 2 · 2⁴ = 32 | 2⁴ · 100 = 1,600 ns | 2 |
| `large_nested_pair.sysprog` | 19 | 2 · 2¹⁸ = 524,288 | 2¹⁸ · 100 = 26,214,400 ns | 2 |

The two trees run at the same time, because they use different data qubits and the machine has two gate slots.
Every gadget reserves one gate slot for its whole span. The resource VM analyzes a gadget once per
value of its arguments, so the 2¹⁸ calls of `layer0` in one tree cost one analysis.

## Lean check of the compiler's outputs

[`IndexCancellation.lean`](IndexCancellation.lean) holds 18 inputs of a function of the compiler with its
outputs, written by `compiler/test/export/index_cancellation.ml`. The rule, proved in Lean for all inputs
([`IndexEquality.lean`](../../QParamSpecSys/Materialize/IndexEquality.lean)), is that equal addends on the two
sides of an address comparison may be dropped. Subtraction and a factor that may be zero do not cancel. The
file proves that the outputs agree with the rule (`outputs_match`); `all_parameters` and `all_differences`
state the consequence for these outputs, not for the function on other inputs.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
(cd compiler && dune build @test/export/runtest)
lake build FormalRV.Examples.LocalGadgetScaling.IndexCancellation
```

The resource VM validates both listings with the numbers of the table.
`ftq_vm/ocaml/test/cases/local_gadget_scaling.cases` checks `nested_pair` and three changes of it: both trees on
one qubit (`QUBIT_BUSY`), one gate slot (`CAPACITY_NOT_ADMITTED`) and a budget of 1,599 ns (`PROGRAM_BUDGET`).
No case reads `large_nested_pair`.

The second command compares `IndexCancellation.lean` with what the compiler does today;
`index_cancellation.exe FILE` writes the file.

Two calls of a gadget with different arguments are analyzed separately.
