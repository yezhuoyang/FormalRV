# Nested frame calls: source, scheduling and resource certificates

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Nested calls evaluate actual arguments in the caller before binding the callee. At `n=3`, this example produces six frames on data addresses `[0,1,1,2,2,2]`. The current certificate and scheduling proof connect source calls to emitted frame-only schedules.

## Current evidence boundary

The earlier checkpoint below names proof files that are no longer present: `Chronological.lean`. Those claims do not provide a current certificate.

Current local source: [Certificate.lean](Certificate.lean), [Scheduling.lean](Scheduling.lean). File presence is an inventory check, not a fresh proof build.

## Check this example

The local [Certificate.lean](Certificate.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.FrameMaterialization.Certificate
python -m unittest ftq_vm.test_frame_materialization
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.
Use the current source inventory and checks above for present evidence.

`slow.qec` and `fast.qec` are actual compiler inputs, exported by
`compiler/test/frame_materialization.ml`. They declare a one-qubit Surface code and
three data blocks. The caller loops over `k`; `pulse(p,k,...)` itself loops over `j`.
The argument `k + 1` must be evaluated in the caller before the callee binds its
own `k`. At witness `n=3`, the six frames address data `[0,1,1,2,2,2]`.

Every SysProg file includes its machine, gadget and program specification, with
explicit units. The two profiles use frame durations 700 ns and 250 ns. Other
machine fields are explicit but unused by this frame-only workload; its gadget
service reservations are all zero. These examples do not test decoder or routing
demand. Those parameters require the separate extraction and protocol examples.

| Listing | Origin | Maximum live qubits | Certified elapsed time |
|---|---|---:|---:|
| `slow.sysprog` | Actual compiler output | 3 | 6,300 ns |
| `fast.sysprog` | Actual compiler output | 3 | 2,250 ns |
| `slow_parallel.sysprog` | Manually rescheduled candidate | 3 | 2,100 ns |
| `fast_parallel.sysprog` | Manually rescheduled candidate | 3 | 750 ns |

The candidates set the outer loop period to zero and tighten the program budget.
Each call retains exclusive ownership of its one borrowed data wire throughout its
call window. The three calls can overlap because their borrowed wires differ.
The compiler still retains a conservative symbolic period; it does not yet infer
these parallel candidates. Gadget budget `3 * frame_duration` is a constant envelope
for the tested `k <= 3`, not a universally sized symbolic resource contract.

`Certificate.lean` checks the parsed source structure and code declaration, actual
native expansion, argument scope, successful execution and quantum result on every
input matrix and record state. Native coordinates include the ancilla namespace
offset, and an out-of-range data wire remains rejected even if ambient space is larger.

`Scheduling.lean` proves the candidates' admitted upper bounds, equality of their
source-order quantum executions, and a lower bound for every legal retiming of the
original immutable instruction occurrences. The three mandatory frames on data 2
cost at least `3 * frame_duration`. This bound does not use the emitted outer-loop
period. The candidates attain it for witness `n=3` in this fixed instruction model.
This is not a lower bound over alternative algorithms or gate cancellations.

`Chronological.lean` closes the separate execution-order obligation: the exact
chronological lists used by all four resource certificates implement the same
quantum action, X on data 0 and 2. The parallel order is `[0,1,2,1,2,2]`, which differs
from source expansion order. The general `SystemFrameWordCertificate` checks a
strict native frame-word signature without constructing matrices. Its successful
read premise prevents two rejected inputs from certifying equivalence. Global phase
may be ignored for this density-matrix action; conditional reads and other opcodes
are refused by this specialized certificate.

Independent audit: `ftq_vm/test_frame_materialization.py` checks both profiles at
`n=0,1,2,3`, actual chronological execution on every basis state and a coherent input,
and rejection of overlapping calls sharing a borrowed wire or an undersized gadget
time contract. Run `python -m unittest ftq_vm.test_frame_materialization` from the
repository root. The Lean target is
`lake build FormalRV.Examples.FrameMaterialization.Chronological`.

Checked local-to-native frame chart transport is now available in `SystemFrameChart`
and exercised by `Examples/FrameNativeChart`. Remaining scope: general mixed physical/frame
reordering, automatic compiler inference of the parallel schedule, and universal
source-linked correctness and SSA preservation across all lowering branches. Local
word certificates support gadget-sized checks; flattening an entire paper into one
global dense-width word is not the intended scalable proof strategy.

</details>
