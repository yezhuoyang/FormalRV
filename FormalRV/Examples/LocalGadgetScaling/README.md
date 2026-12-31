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

## Lean checks of stored outputs

Three Lean files hold inputs and outputs of small functions on expressions and schedules. Each file proves
that the outputs agree with a rule that is proved in Lean for all inputs. The compiler has the first function
(`compiler/test/export/index_cancellation.ml`); the outputs of the other two are stored data.

| File | Outputs | Rule |
|---|---:|---|
| [`IndexCancellation.lean`](IndexCancellation.lean) | 18 | Equal addends on the two sides of an address comparison may be dropped ([`IndexEquality.lean`](../../QParamSpecSys/Materialize/IndexEquality.lean)). Subtraction and a factor that may be zero do not cancel. |
| [`LastUseOutputs.lean`](LastUseOutputs.lean) | 64 | The backward search finds the last use of an allocation ([`LastUse.lean`](../../QParamSpecSys/Materialize/LastUse.lean)). |
| [`ClockOutputs.lean`](ClockOutputs.lean) | 169, with refusals | A start time splits into a common origin and a rest, `time = origin + rest`, for all parameters ([`ClockResidual.lean`](../../QParamSpecSys/Core/ClockResidual.lean)). |

The theorems `all_parameters`, `all_differences`, `all_uses_before` and `output_exact` state the consequence for
the stored outputs. They are about these outputs, not about the functions on other inputs.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
(cd compiler && dune build @test/export/runtest-index_cancellation)
lake build FormalRV.Examples.LocalGadgetScaling.IndexCancellation FormalRV.Examples.LocalGadgetScaling.LastUseOutputs FormalRV.Examples.LocalGadgetScaling.ClockOutputs
```

The resource VM validates both listings with the numbers of the table.
`ftq_vm/ocaml/test/cases/local_gadget_scaling.cases` checks `nested_pair` and three changes of it: both trees on
one qubit (`QUBIT_BUSY`), one gate slot (`CAPACITY_NOT_ADMITTED`) and a budget of 1,599 ns (`PROGRAM_BUDGET`).
No case reads `large_nested_pair`.

`index_cancellation.exe --export FILE` writes `IndexCancellation.lean`.

Two calls of a gadget with different arguments are analyzed separately.
