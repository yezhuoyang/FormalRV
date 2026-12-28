# DeclarationLoops: register sizes when an index depends on a loop

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

The header of a listing must cover every address that a loop reaches, and the last iteration need not reach the
largest one. Take `i = 0, 1, 2, 3`:

| Index | Addresses | Size from the last iteration | Correct size |
|---|---|---:|---:|
| `10 - i` | 10, 9, 8, 7 | 8 | 11 |
| `i % 3` | 0, 1, 2, 0 | 1 | 3 |

The compiler bounds each index over the whole range of the loop, without running through the iterations
([`totals_env`](../../../compiler/lib/syntax/sys_ast.ml)). It refuses an index that it cannot bound. The bound
can be too large, and a loop that turns out to be empty can still add to it.

## The listings by hand

Each listing applies four `H` gates at the addresses above. The iterations are written out in the stored files:

| Machine | Gate | Gate slots | Size and peak for `10 - i` | Size and peak for `i % 3` | Completion |
|---|---:|---:|---:|---:|---:|
| `*_fast` | 100 ns | 2 | 11 qubits | 3 qubits | 200 ns |
| `*_slow` | 250 ns | 1 | 11 qubits | 3 qubits | 1000 ns |

With two gate slots the four gates run in two layers of 100 ns; with one slot they take 4 × 250 ns. The two
gates on `data[0]` in the remainder example stay in order. All declared data qubits are present from the start,
so the peak equals the declared size even if a qubit is not used.

## Check

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
cd compiler
mkdir -p _scratch/loops
dune exec test/declaration_loops.exe -- --export _scratch/loops ../FormalRV/Examples/PhysicalRanges/fast.sysprog
```

- [`declaration_loops.cases`](../../../ftq_vm/ocaml/test/cases/declaration_loops.cases) validates the table. It
  refuses the too small sizes 8 and 1 (`REGISTER_BOUNDS`), a time budget of 199 ns (`PROGRAM_BUDGET`), a machine
  with too few gate slots (`CAPACITY_NOT_ADMITTED`) and two gates on one qubit at once (`QUBIT_BUSY`).
- [`declaration_loops.ml`](../../../compiler/test/declaration_loops.ml) compares the bounds with 3960 single
  iterations over all four registers, and bounds a loop of 100 million trips. The current scheduler keeps the
  loop, one gate after the other, so the listings it exports differ from the stored ones and exceed the stored
  time budget on the fast machine.
- [DeclarationCeiling.lean](../../Compile/Lowering/Loops/DeclarationCeiling.lean) proves that an accepted bound
  covers every iteration (`sound`, `covers_local`). It is about the rule for one loop, not about the whole OCaml
  function. [`Bounds.lean`](Bounds.lean) holds five loop families and the compiler's bounds as Lean data.
