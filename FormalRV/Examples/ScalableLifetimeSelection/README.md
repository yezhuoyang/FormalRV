# Localized lifetime proof controls

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

This directory tests shared SysProg resource infrastructure, independent of a paper, compiler
backend or QEC code. `LifetimeSelection.block` proves execution of the existing `Lifetimes.run`.
It checks a block against its affected leases while preserving every omitted lease, including its
identity and readiness time. The global peak is the maximum of the previous peak and the local peak
plus the number of retained foreign leases. Local blocks cannot erase allocations or share an
identity with their foreign context.

`lifetime_by_selection` builds these proofs automatically. It caches bounds and lengths of shared
identity partitions, checks all local transitions in the kernel, and proves equality with the
original instruction list. Broad allocations/releases are isolated. Whole-allocation releases reuse
`WholeAllocationRelease.step_all` and its ordered-identity uniqueness rule. No candidate calculation,
simulator output or hand-written number is an assumption of a theorem.

## Checked text programs

| Input | Preparation | 1q gate | Ancilla bandwidth | Proved feasible peak/time | Universal lower qubits/time |
| --- | ---: | ---: | ---: | ---: | ---: |
| `partial_fast.sysprog` | 400 ns | 40 ns | 13 qubits/us | 5 / 480 ns | 3 / 400 ns |
| `partial_slow.sysprog` | 1250 ns | 90 ns | 5 qubits/us | 5 / 1430 ns | 3 / 1250 ns |
| `borrowed.sysprog` | 900 ns | 73 ns | 4 qubits/us | 5 / 973 ns | 3 / 900 ns |
| `resident.sysprog` | 400 ns | 40 ns | 250 qubits/us | 101 / 28560 ns | 100 / 400 ns |

Every input declares a complete machine with units and an authored program resource contract.
`Inputs` and `ResidentInput` contain complete existing resource certificates, including service,
protocol, SSA and file admission checks. `Bounds` proves the authored lower bounds for every
independently admitted retiming/reordering of the same instructions. These floors are conservative;
they are not claims that the upper schedules are optimal.

The fast and slow inputs allocate two disjoint blocks concurrently, release only the first block,
use a qubit in the retained block, then release that block. Their preparation rates are respectively
`ceil(3000/400) + ceil(2000/400) = 13` and
`ceil(3000/1250) + ceil(2000/1250) = 5` qubits/us. The borrowed input retains two caller data qubits
and their final readiness times. The resident input holds 100 qubits while 64 separate workspace
intervals execute; each interval takes 440 ns after the initial 400 ns preparation.

The resident selection proof handles 194 instructions in 15 local blocks. Its ordinary local blocks
have peak **1**, while up to **100** omitted live leases remain charged. It proves the exact same
canonical final ledger, with peak **101**, as the separate full resource certificate. The two broad
100-qubit allocation/release blocks are excluded from the diagnostic ordinary-block peak.

`Controls` formally refutes premature preparation reuse, an overlapping alias, an understated peak,
and disappearance of borrowed data. It also checks assembler refusal for invalid inputs.
`Selections` exercises block sizes 1, 2 and 32. `Factory` also reuses the existing
`MachineParameters/factory_slots.sysprog` control: two factory jobs hold six output/workspace qubits
until 6000 ns. It proves their live ownership and explicit final release, and refuses a late factory.
The resource VM validates the four new files and this existing factory input with the peaks and times
above (cases of `ftq_vm/ocaml/test/cases/scalable_lifetime_selection_controls.cases`, as the controls
that follow). On each of `partial_fast`, `partial_slow` and `borrowed` it refuses a preparation or a
one-qubit gate one nanosecond longer (`QUBIT_BUSY`), an ancilla bandwidth one unit lower and a machine
of four qubits (`CAPACITY_NOT_ADMITTED`), and the listing without its three-qubit allocation
(`USE_BEFORE_ALLOCATION`). On the factory input it refuses a single factory slot
(`CAPACITY_NOT_ADMITTED`), a factory latency one nanosecond longer (`QUBIT_BUSY`) and a release of the
two outputs alone, which leaves four workspace qubits live (`ANCILLA_LEAK`).

## Verification

Run the resource VM on one of the listings from the repository root:

```sh
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/ScalableLifetimeSelection/resident.sysprog --json --validate-resources
```

These checks do not certify a large GE2021 trace or any complete paper.

## Reuse and limits

Use `LifetimeSelection.Derivation timing env ops before after` for a bounded primitive gadget body.
`exists_run` supplies actual canonical execution, exact peak and clock, and the full final leases
up to list order. For a closed allocation, `closed_run` supplies the exact canonical run equation;
`PrimitiveCallMemory.certificate` then reuses that equation. An open gadget output must stay live
and be returned through the existing ownership interface. At the caller, existing opaque call
contracts continue to reserve borrowed identities exclusively for the entire call interval.

This is lifetime proof assembly, not a new scheduler, SSA checker, protocol checker or machine-cost
model. It does not replace those obligations or validate quantum semantics. Current limitations are
the final whole-list equality check and native candidate evaluation of an unchunked list leaf.
Transient proof-builder caches are cleared between blocks. This is a leaf proof tool: preserve
loops and named calls, and reuse their parameterized contracts through the existing induction and
composition theorems. Do not expand a caller into primitive instructions to use this assembler.
Retain independent source binding at each boundary. The stopped full-run attempts on the
166868-instruction GE2021 reference trace produced no certificate; resuming that replay is not
the scalability plan for the paper proofs.

## Check this example

The local [Bounds.lean](Bounds.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.ScalableLifetimeSelection.Bounds
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
