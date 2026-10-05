# CainXu2026: system resources

[Resource index](../README.md) · [Program files](../..)

## The stages

`CainXu2026.prog → CainXu2026.qppm → CainXu2026.qec → CainXu2026.sysprog`, all in the paper folder, all the whole
Shor program: two coset preparations, the Hadamards, `cxModExp`, `cxIQFT`, `cxExpMeasure` and the readout.
Nothing is pruned or reduced. How each stage was produced, with its exact commands, is in
[Full/README.md](Full/README.md).

| Stage | Size | md5 of the joined stage |
|---|---:|---|
| `CainXu2026.qec` | 12.3 MB | `cd44247853e4b7307b8ddd1d872d1615` |
| `CainXu2026.sysprog` | 362.7 MB | `939f3f31d6de7d8fc09334d940f6acf4` |

The `.sysprog` was compiled on 2026-10-04 in 12,522 s by the canonical staged compiler (working tree at
`03d76a3f`), and every checker of the chain accepted it. Report: `Full/final_compile_run3.report.txt`.

## Runtime at the RSA-2048 paper point

`Full/runtime_at_paper_point.txt` and `Full/runtime_breakdown_at_paper_point.txt`: the listing's declared spans
evaluated at `Full/CainXu2026.paper_point.inputs` (the Lean-proved point) with
`FormalRV/Audit/GidneyEkera2021/Resource/Tools/sysprog_span.py` and `../Tools/gap_audit_2026_10_02/span_tree.py`.
These are the spans the compiler declares and the C6 span check proves the schedule stays within. They are
not VM-measured, and the machine they assume has unlimited capacities (`Full/CainXu2026.machine`).

## History

Until 2026-10-04 this folder described `CainXu2026Kernel.{qppm,qec,sysprog}`: one lookup-addition (`cxLaAt`)
cut out of the `.qppm` by a script, compiled with a scratch compiler fork, and multiplied by the call count.
Those stages were not the program and were deleted on the owner's instruction. Their 186.9 s per
lookup-addition is not comparable with the full program's figures above: the kernel's `.qppm` had also been
rewritten by scratch `.qppm → .qppm` passes (M1–M4) that the canonical compiler does not have.
