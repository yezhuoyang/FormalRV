# Changing-width loop frames

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These `.qec` and `.sysprog` files are actual outputs of `compiler/test/loop_frames.ml`.
Each iteration `i` allocates `i+1` physical ancillas and prepares each in `|+>`.
The system compiler inserts their retirement after the final H gate. Both files carry
an explicit machine and program specification; their witness is `n=3`.

No Lean module checks the files of this folder.

For `n=3`, the reserved address width is 9, the six allocated identities are
`0,3,4,6,7,8`, and at most **3 qubits** are live. Each iteration releases its allocation
before the next iteration starts. Static address width, total historical allocation,
and simultaneous physical usage are distinct quantities.

| Machine | Reset latency | H latency | Ancilla capacity | Every admitted schedule takes at least | Concrete emitted finish | Peak |
|---|---:|---:|---:|---:|---:|---:|
| Slow | 1700 ns | 130 ns | 2 qubits/us | 4250 ns | 6270 ns | 3 qubits |
| Fast | 900 ns | 70 ns | 4 qubits/us | 2025 ns | 3330 ns | 3 qubits |

The concrete loop period is `reset + n*gate1q`, while iteration `i` actually performs
only `i+1` H gates and retires at `i*period + reset + (i+1)*gate1q`. Thus execution
contains six H gates, not nine.

The lower bounds use the current model's integral per-service bandwidth
reservation, `ceil(payload*1000/latency)`: slow ancilla work is
`(1+2+2)*1700=8500`, and fast work is `(2+3+4)*900=8100`. Dividing by the respective
capacities gives 4250 ns and 2025 ns. These are lower bounds, not optimal schedules;
the compiler currently retains the symbolic fixed-slot schedule for this example.

The independent VM checks zero through three iterations, exact preparation addresses,
gate multiplicity, release times and both machine profiles. It rejects missing
retirement, recycled SSA names, insufficient qubits/bandwidth, and longer reset or H
latencies. An independent state-vector check confirms six plus-state preparations on
the actual physical addresses.

Ten further VM cases use `n=4,5,8,12,24` on both machine profiles, explicitly increasing
the qubit, bandwidth and program-budget inputs to admit each instance. The expected
peak is `n`, finish is `n*(reset+n*gate1q)`, and ancilla bandwidth is
`ceil(n*1000/reset)` qubits/us. Every case fails if bandwidth is decreased by one.

Validation:

```sh
dune runtest --root ftq_vm/ocaml
```

The OCaml regression additionally checks 18 parameter/profile combinations, `n=0..8`,
for exact lowering addresses and timestamps. Those larger points are lowering checks,
not claims of admission on the three-qubit machines.

Universal QEC-to-SysProg correctness, full compiler
SSA synthesis and globally optimized symbolic scheduling remain open.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
