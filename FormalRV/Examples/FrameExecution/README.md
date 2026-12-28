# FrameExecution: a frame update that depends on measurement results

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

## One frame update

Four programs apply one logical Pauli frame to one block:

| Program | Logical operator | Physical qubits | Time |
|---|---|---:|---:|
| `steane_x` | `X[0]X[1]X[2]` | 7 | 50 ns |
| `steane_y` | `-Y[0]Y[1]Y[2]` | 7 | 125 ns |
| `five_y` | `Y[0]Y[1]Y[2]Y[3]Y[4]` | 5 | 80 ns |
| `negative_x` | `-X[0]X[1]X[2]` | 7 | 75 ns |

A minus sign is a global phase, so the listing needs only the Pauli letters.

## A conditional frame update

Often a correction depends on earlier results. The program measures two qubits, decodes the results and then
applies an X frame if two parities are both odd: that of `c[0:n-1]` and that of `c[1]`. In
`conditional_fast.sysprog`, with `n = 2`:

```
@0 ns  measure  basis=Z  data[0]  -> c[0]
@1000 ns  measure  basis=Z  data[1]  -> c[1]
@2000 ns  c[0:1] -> decode_syndrome  rounds=1
@3500 ns  c[1] -> pauli_frame_update
for 0 <= rv_guard_read_present < 1 - (1 - n) every 0 ns:
  @3500 ns  c[1 - n:n - 1] -> pauli_frame_update
when c[1 - n:n - 1], c[1]:
  @4000 ns  pauli_frame_update  X data[0:2]
```

`c[1]` belongs to both groups, and for `n = 0` the first group is empty. One instruction may not read a bit
twice or read an empty band. The compiler therefore sends each group separately, leaves out an empty one, and
keeps the condition in the guard `when`. If the groups do not overlap and are not empty, it writes a single
frame instruction.

| Machine | Frame update | Classical bandwidth | No frame | Frame applied | Peak |
|---|---:|---:|---:|---:|---:|
| `conditional_slow` | 2000 ns | 2 bits/us | 5500 ns | 7500 ns | 7 qubits |
| `conditional_fast` | 500 ns | 6 bits/us | 4000 ns | 4500 ns | 7 qubits |

- **Time.** Two measurements and one decode take 2 × 1000 + 1500 = 3500 ns. The transfer takes one frame update
  and the correction another one.
- **Bandwidth.** The two transfers overlap and carry 1 and 2 bits. In 500 ns this is 2 + 4 = 6 bits/us; in 2000
  ns, rounded up, 1 + 1 = 2.

The measurements and the decode are written by hand in the test program; the compiler produces the conditional
part. The files ending in `_taken` and `_skipped` hold the two paths without the guard.

## Check

No Lean module checks the files of this folder. From the repository root:

```sh
python3 -m unittest ftq_vm.test_frame_execution
dune runtest --root ftq_vm/ocaml
cd compiler
mkdir -p _scratch/frame_execution
dune exec test/frame_execution.exe -- _scratch/frame_execution
```

- [`test_frame_execution.py`](../../../ftq_vm/test_frame_execution.py) runs both paths of the guard for `n` = 0,
  1 and 2. It simulates all four measurement results and compares them with the original condition, and it
  simulates the four single frames on every basis state. With an eighth qubit entangled with the block, the peak
  is eight, and a machine of seven qubits is refused.
- [`frame_execution.cases`](../../../ftq_vm/ocaml/test/cases/frame_execution.cases) validates the first table.
  The resource VM validates the conditional programs for `n` = 0 and 1. For `n = 2`, as stored, it refuses them:
  the guard itself reads `c[1]` in both groups (`DUPLICATE_OPERAND`). The `_taken` and `_skipped` files pass at
  the times of the second table.
- [`frame_execution.ml`](../../../compiler/test/frame_execution.ml) writes all programs into the scratch folder,
  equal to the stored ones.
