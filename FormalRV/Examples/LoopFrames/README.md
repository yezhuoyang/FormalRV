# Changing-width loop frames

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These `.qec` and `.sysprog` files are actual outputs of `compiler/test/loop_frames.ml`.
Each iteration `i` allocates `i+1` physical ancillas and prepares each in `|+>`.
The system compiler inserts their retirement after the final H gate. Both files carry
an explicit machine and program specification; their witness is `n=3`.

[SystemLoopFrames.lean](../../Compile/System/Physical/SystemLoopFrames.lean) connects the existing certified symbolic bound walk
to the canonical SSA/cursor framework. A gadget supplies its own local uniqueness and
width contract. The rule derives relocation, width domination, disjoint iteration
frames and the enclosing loop's exported cursor contract. Factory workspaces and
retired identities remain in the history. The generic proof does not unroll the loop
or ask the caller to prove pairwise separation of all its iterations.

The example's local contract is proved for every iteration. `all_sizes` then proves
SSA for every loop size and caller cursor. `actual_history` connects the compiled
`n=3` trace to that model's complete identity history; it does not claim equality of
their timestamp expressions. `compiler_pitches` connects the actual address/time
expressions for every reached iteration. The physical H loop is source-linked for
every `n` and `i`, and the complete concrete physical execution is proved to succeed.

`ParametricSSA.lean` closes the finite-witness boundary for the slow file's historical
SSA: its actual nested program, including allocation/preparation/retirement wrappers,
has unique births for **every n and entry offset**, and every successful runtime
outcome inherits this property. The proof derives the exact iteration history
`ancilla[i*n + j]`, `0 <= j <= i`, from the parsed compiler output. It composes one
local interval contract; it does not unroll each parameter instance in Lean.

The reusable [SystemEventSSA.lean](../../QParamSpecSys/Instrument/SystemEventSSA.lean) works with the existing executor's
events and `WholeTraceSSA` identity projection. Its `uniform_iff` proves equivalence
with the canonical SSA checker for a uniform scope, and `of_cursor` reuses existing
local cursor certificates. Event scope includes each instruction's own environment;
factory workspace and both classical namespaces are retained. The runtime theorem
uses the existing potential-inventory coverage proof for loops, guards and calls.
This is historical uniqueness, not quantum correctness or resource admission for
arbitrary n. The original three-qubit machine still only admits the small instances.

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
contains six H gates, not nine. The full canonical certificates check both upper bounds
against the authored machines and specs.

The lower bounds quantify over independently admitted reorderings and retimings of
the same instructions. They use the current model's integral per-service bandwidth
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
lake build FormalRV.Examples.LoopFrames.Certificate
lake build FormalRV.Examples.LoopFrames.ParametricSSA
python -m unittest ftq_vm.test_loop_frames
```

The OCaml regression additionally checks 18 parameter/profile combinations, `n=0..8`,
for exact lowering addresses and timestamps. Those larger points are lowering checks,
not claims of admission on the three-qubit machines.

Remaining boundary: the generic loop theorem consumes local contracts and an explicit
uniform public-frame transformation. It does not establish that every R2 branch always
constructs those contracts, nor that arbitrary borrowed/public/private compiler origins
can be merged or shifted together. Universal QEC-to-SysProg correctness, full compiler
SSA synthesis and globally optimized symbolic scheduling remain open.

## Check this example

The local [Certificate.lean](Certificate.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.LoopFrames.Certificate
python -m unittest ftq_vm.test_loop_frames
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
