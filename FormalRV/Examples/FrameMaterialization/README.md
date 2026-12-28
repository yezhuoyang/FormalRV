# FrameMaterialization: arguments of nested calls

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

The caller loops over `k` and passes `k + 1` to a gadget that has a parameter `k` of its own:

```
gadget pulse[LogicData: 3, c: 0, ancilla: 0](p, k, Surface[3] LogicData):
  for 0 <= j < k:
    frame X[LogicData[p][0]]

program[LogicData: 3, c: 0, ancilla: 0] (Surface[3] LogicData):
  for 0 <= k < n:
    pulse(k, k + 1, LogicData)
```

The argument must be evaluated with the `k` of the caller, before the gadget gets its own. The three calls for
`n = 3` are then `pulse(0, 1)`, `pulse(1, 2)` and `pulse(2, 3)`: six frame updates, on the data addresses
`[0,1,1,2,2,2]`. The code has one physical qubit per block, so the program holds three qubits.

| Listing | Frame update | Calls start | Peak | Completion |
|---|---:|---|---:|---:|
| `slow.sysprog` | 700 ns | every 2,100 ns | 3 qubits | 6,300 ns |
| `fast.sysprog` | 250 ns | every 750 ns | 3 qubits | 2,250 ns |
| `slow_parallel.sysprog` | 700 ns | all at 0 ns | 3 qubits | 2,100 ns |
| `fast_parallel.sysprog` | 250 ns | all at 0 ns | 3 qubits | 750 ns |

The compiler writes `slow` and `fast`. It gives every step of the loop the time of the longest call, `n` frame
updates, so the program takes `n × n` of them: 9 × 700 = 6,300 ns. In the `parallel` files the period of the
loop is set to 0 by hand. The calls work on different qubits and may overlap, and the longest one, with three
updates, gives the time. The compiler does not find this schedule.

The contract of `pulse` allows three frame updates. That is enough for `n <= 3`; it is not a formula for every
`n`.

## Check

No Lean module checks the files of this folder. From the repository root:

```sh
python3 -m unittest ftq_vm.test_frame_materialization
dune runtest --root ftq_vm/ocaml
cd compiler
mkdir -p _scratch/frame_materialization
dune exec test/frame_materialization.exe -- _scratch/frame_materialization
```

- [`test_frame_materialization.py`](../../../ftq_vm/test_frame_materialization.py) checks `n` = 0, 1, 2 and 3,
  and simulates the frame updates in time order on every basis state and on a superposition.
- [`frame_materialization.cases`](../../../ftq_vm/ocaml/test/cases/frame_materialization.cases) validates the
  table. It refuses overlapping calls on one qubit (`QUBIT_BUSY`) and a gadget budget that is 1 ns too short
  (`GADGET_BUDGET`).
- [`frame_materialization.ml`](../../../compiler/test/frame_materialization.ml) writes the six files into the
  scratch folder, equal to the stored ones.
