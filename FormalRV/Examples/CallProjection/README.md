# CallProjection: from a `.qec` call to the scalar arguments of a `.sysprog` call

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

A `.qec` gadget takes code blocks and numbers; a `.sysprog` gadget takes only numbers. The compiler pairs the
complete signature with the complete argument list first, checks their number and the block names, and then
drops the block positions. It also refuses duplicate formal names. The program of this example reserves one
ancilla and then two:

```
program[LogicData: 1, c: 0, ancilla: 3] (FiveQubit[1] LogicData):
  reserve(LogicData, 1)
  reserve(LogicData, 2)

gadget reserve[LogicData: 0, c: 0, ancilla: n](FiveQubit[1] LogicData, n):
  alloc ancilla[0,n)
```

In the listing the two calls are `reserve(1, 0)` and `reserve(2, 1)`: the block is gone, `n` is 1 and 2, and the
second argument is the first ancilla of each private frame. The pairing is in
[qec_call_arguments.ml](../../../compiler/lib/qec_admission/qec_call_arguments.ml).

## The schedules by hand

Five data qubits stay allocated. Each call prepares its ancillas for 500 ns and releases them at its end. The
contract of `reserve` allows 2 qubits and reserves 4 qubits/us of ancilla bandwidth, which covers `n = 1` and
`n = 2` only. In `nested`, `reserve` is called through a gadget `outer`, which passes on the private frame.

| Output | Machine ancilla bandwidth | Calls start | Finish | Peak qubits |
| --- | --- | --- | --- | --- |
| `parallel.sysprog` | 8 qubits/us | 0, 0 ns | 500 ns | 5 + 1 + 2 = 8 |
| `serial.sysprog` | 4 qubits/us | 0, 500 ns | 1000 ns | 5 + max(1, 2) = 7 |
| `nested.sysprog` | 8 qubits/us | 0, 0 ns | 500 ns | 8 |

The first two compile the same `.qec` program; only the machine differs. The bodies of the parallel calls
prepare 3 qubits in 500 ns, which is 6 qubits/us, but their contracts reserve 4 + 4 = 8. A machine with 7
qubits/us therefore refuses the parallel schedule. These are feasible schedules, not optimal ones. Each `NAME`
has a `NAME.qec`, a `NAME.machine`, a `NAME.sysspec` with the budgets and the compiled `NAME.sysprog`.

## Checks

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
cd compiler
dune exec test/qec_admission/qec_call_projection.exe
```

- [`call_projection.cases`](../../../ftq_vm/ocaml/test/cases/call_projection.cases) validates the three
  listings. It refuses a machine of 7 qubits/us (`CAPACITY_NOT_ADMITTED`), a call with `n = 3`
  (`REGISTER_BOUNDS`), two live calls with one frame (`DOUBLE_ALLOCATION`) and a slower preparation
  (`QUBIT_BUSY`).
- [`qec_call_projection.ml`](../../../compiler/test/qec_admission/qec_call_projection.ml) compiles the first program with
  the block and the number in either order and checks the arguments of the compiled calls. The compiler prints the
  frame of a call as three addresses (ancilla, syndrome, records) where the stored listings have the ancilla address only.
- [QecCallProjection.lean](../../Compile/Admission/QecCallProjection.lean) proves that an accepted projection
  covers every position (`project_sound`), that valid signatures are accepted (`project_complete`), that names
  stay unique, and that substituting the arguments preserves the value of every index expression, tables
  included (`substitution_correct`).

The Lean rule covers the pairing of arguments. It does not prove that frames of different calls are always
disjoint, nor that the OCaml compiler as a whole agrees with the Lean semantics.
