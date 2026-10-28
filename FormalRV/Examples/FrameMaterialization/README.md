# Nested frame calls: source, scheduling and resource certificates

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Nested calls evaluate actual arguments in the caller before binding the callee. At `n=3`, this example produces six frames on data addresses `[0,1,1,2,2,2]`.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
python3 -m unittest ftq_vm.test_frame_materialization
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

Independent audit: `ftq_vm/test_frame_materialization.py` checks both profiles at
`n=0,1,2,3`, actual chronological execution on every basis state and a coherent input,
and rejection of overlapping calls sharing a borrowed wire or an undersized gadget
time contract. Run `python3 -m unittest ftq_vm.test_frame_materialization` from the
repository root.

Remaining scope: general mixed physical/frame
reordering, automatic compiler inference of the parallel schedule, and universal
source-linked correctness and SSA preservation across all lowering branches. Local
word certificates support gadget-sized checks; flattening an entire paper into one
global dense-width word is not the intended scalable proof strategy.

</details>
