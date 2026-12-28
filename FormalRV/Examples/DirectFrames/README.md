# DirectFrames: the time of a logical Pauli frame update

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

A logical Pauli correction applies no gate. The machine records it in a table, the Pauli frame, and this takes
the time `pauli_frame_update_ns`. Each program here corrects two code blocks at once. The QEC source says
`frame X[LogicData[q][0]]`, and the compiler writes the code's own representative of the logical operator, for
Steane `X[0]X[1]X[2]`:

```
gadget flip[...](q, rv_database, ...) spans 50 ns:
  @0 ns  pauli_frame_update  X data[(rv_database + q)*7:(rv_database + q)*7 + 2]

program[data: 14, ancilla: 0, c: 0, syndrome: 0]:
  @0 ns  call flip(0, 0, 0, 0, 0, 0, 0)
  @0 ns  call flip(1, 0, 0, 0, 0, 0, 0)
```

| Example | Code and operator | Frame update | Peak | Completion |
|---|---|---:|---:|---:|
| `steane_x` | Steane, X | 50 ns | 2 × 7 = 14 qubits | 50 ns |
| `steane_y` | Steane, Y | 125 ns | 2 × 7 = 14 qubits | 125 ns |
| `five_y` | Five-qubit code, Y | 80 ns | 2 × 5 = 10 qubits | 80 ns |
| `negative_x` | Steane with logical X = `-X[0]X[1]X[2]` | 75 ns | 2 × 7 = 14 qubits | 75 ns |

The calls run at the same time because their blocks differ. Frame updates use no gate, decoder, factory or
bandwidth.

## Check

No Lean module checks the files of this folder. From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
cd compiler
mkdir -p _scratch/direct_frames
dune exec tools/direct_frames.exe -- _scratch/direct_frames
```

- [`direct_frames.cases`](../../../ftq_vm/ocaml/test/cases/direct_frames.cases) validates the table. It refuses
  a frame update that is 1 ns longer than the call (`CALL_SPAN`), a machine with 13 qubits (`QUBIT_CAPACITY`)
  and two calls on one block (`QUBIT_BUSY`).
- [`direct_frames.ml`](../../../compiler/tools/direct_frames.ml) compiles the four programs into the scratch
  folder. The listings are equal to the stored ones; the `.qec` files differ in the register size declared by
  `flip`, one block here and two in a fresh export.
