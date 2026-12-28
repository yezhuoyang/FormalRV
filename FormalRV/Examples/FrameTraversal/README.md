# FrameTraversal: moving a whole program to other addresses

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

If every ancilla address of a program grows by 7 and every classical address by 11, the program must do the same
work at the same times. This example moves the three programs of [PublicCalls](../PublicCalls/README.md) in this
way. For `probe`, one of its gadgets:

```
before:  @1700 ns  measure  basis=Z  ancilla[rv_pabase]  -> syndrome[rv_synbase]
after:   @1700 ns  measure  basis=Z  ancilla[7 + rv_pabase]  -> syndrome[11 + rv_synbase]
```

The offset is added once to each address in the gadgets and in the program, and to the declared register sizes:
`program[data: 0, ancilla: 14, c: 22, syndrome: 24]` becomes
`program[data: 0 + 0, ancilla: 7 + 14, c: 11 + 22, syndrome: 11 + 24]`. Arguments of calls stay as they are. The
declared sizes grow, but the number of qubits in use does not:

| Machine | Completion | Peak qubits | Reserved peak |
|---|---|---|---|
| `parallel` | 4000 ns | 4 | 4 |
| `decoder_limited` | 8000 ns | 2 | 2 |
| `slow_decoder` | 5000 ns | 4 | 4 |

These are the figures of the original programs.

## The theorem

[Inputs.lean](Inputs.lean) defines the move and proves `whole_materialization`: expanding the moved program
gives the moved operations of the original, for every program, with any loops and nested calls. If the original
cannot be expanded, neither can the moved one. The proof is by structure, so no loop is unrolled. The general
results are in [SystemTraversal.lean](../../Compile/System/Protocol/SystemTraversal.lean), for any change of
single instructions, and in [FrameTraversal.lean](../../Compile/System/Physical/FrameTraversal.lean), for
offsets. The latter also proves that the moved program has the same effect on the moved memory (`memory`) and
still allocates each address once (`ssa`).

Limits: programs with guards are not expanded, all operands of one register move by the same offset, and the
initial memory must move as well.

## Check

From the repository root:

```sh
lake build FormalRV.Examples.FrameTraversal.Inputs
lake env lean --run scripts/emitters/export_frame_traversal.lean
python3 -m unittest ftq_vm.test_frame_traversal
dune runtest --root ftq_vm/ocaml
```

- The second command writes the three listings of this folder.
- [`test_frame_traversal.py`](../../../ftq_vm/test_frame_traversal.py) compares the 28 operations of each
  program before and after the move: kind, start, duration, operands, reads and writes, and the use of every
  service.
- [`frame_traversal.cases`](../../../ftq_vm/ocaml/test/cases/frame_traversal.cases) validates the originals and
  the moved programs with equal figures. It refuses a moved program with the old register sizes
  (`REGISTER_BOUNDS`).
