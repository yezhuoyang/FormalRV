# CainXu2026: system resources

[Resource findings](../README.md) · [Paper guide](../../README.md) · [Inputs and reproduction](Full/README.md)

## The stages

`CainXu2026.prog → CainXu2026.qppm → CainXu2026.qec`, all in the paper folder, all the whole Shor program:
two coset preparations, the Hadamards, `cxModExp`, `cxIQFT`, `cxExpMeasure` and the readout. Nothing is pruned
or reduced.

Since 2026-10-11 the program's lookup is the decoded lookup (`decodedQROMSegCoh` with `decQROMCopies`,
`decQROMCopiesInv`, `decQROMLevel`, `decQROMUnlevel`, `decQROMWrite`), by the owner's decision that there is one
Cain–Xu program and it is this one. The lower stages were regenerated from the source by the OCaml pipeline
(commands in [Full/README.md](Full/README.md)):

| Stage | Gadgets | md5 of the joined stage |
|---|---|---|
| `CainXu2026.prog` | 63 | `c1d7de7a61a6fac44a0f423924de93ba` |
| `CainXu2026.qppm` | 63 | `c87591edd3f874ab7c4ee21da82370f7` |
| `CainXu2026.qec` | 73 | `e0363e2d24492dbb8153ef5f94d96141` (17.8 MB) |

**`CainXu2026.sysprog` is not installed in the paper folder.** The installed stages compile to a timed
listing (below); it is a scratch file until the VM has judged it and the owner has agreed to install a
706 MB stage (the stage that stood here until 2026-10-11 was stored through Git LFS; it was the listing of the
earlier unary-lookup program and was removed with it, with the records of milestones M1–M8).

## The compile of the installed stages

2026-10-12, the staged compiler of the shared head (`0255ed21`) with the heap budget that landed the same night
as `ef07b7df`, the Cain–Xu command of `scripts/regenerate_paper_listings.py` (its options, its inputs in `Full/`),
run from the repository root with `FORMALRV_HEAP_BUDGET_MB=8500` on the shared 32 GB development machine. The run
recorded what it read:

| Input | md5 |
|---|---|
| `CainXu2026.qec`, the installed stage, joined | `e0363e2d24492dbb8153ef5f94d96141` |
| `Full/CainXu2026.machine` | `486a36fb68b275f59da283dbbfc23a94` |
| `Full/CainXu2026.sysspec` | `11481faa43663ee09b8469eb56d5fd2a` |
| `Full/CainXu2026.paper_point.inputs` | `c796337347460e046836e3468dd25c16` |

The listing: 706,115,555 bytes, 7,453,581 lines, md5 `0d49e288a71c4f7ba6664048fd418930`; a second compile of the
same inputs, with the compiler of `b05edd66`, gave the same bytes. Exit 0 in 779 s, peak working set 10.0 GB.

| Compiler stage | Time | Result |
|---|---|---|
| Admission | 1.2 s | passed |
| Expansion | 15.9 s | 73 gadgets |
| Template check | 103.7 s | 7,644 helper checks and 305 merges match LP24; 59 family instances; 14,800 representative alternatives |
| System calls and their check | 15.6 s | 89 units satisfy the route, request and release judgement |
| Address allocation, its keep and its check | 20.8 s | 12,643 separations proved, 32 not proved |
| Scheduler | 229.1 s | 89 units (the program, its gadgets and the helper units the compiler introduces), each kept operation for operation; 12,277 segments within every machine service and the live-ancilla budget |
| Listing checks | 274.5 s | see below |
| Rendering | 85.6 s | 706 MB |

Why it needs the heap budget. Without it the compile was stopped twice by the memory guard, at 11 GB while the fan
ladders were scheduled and at 12 GB in the listing checks. The data were never that large (at most 8 GB right
after a collection); the rest was garbage the collector had not reached. The budget makes a collection whenever
the heap may have passed 8,500 MB (21 of them in this compile, 79 s). The value suits this machine, with about
16 GB free; it is a choice of the run, not part of the recorded command
(`docs/design/QEC_TO_SYS_PASSES.md`, "A heap budget").

What the compiler's own checks leave open, as its report states them. These are things the compiler does not
prove about its listing; the VM judges the listing independently of them.

| Report line | Count | Where |
|---|---|---|
| Loops whose trips may overlap and are not verified (`C6 trips … unverified`) | 1,218, and 34 loops not compared; 1,094,743 conflicting trip pairs proved in order, 0 not proved | `decQROMCopies` 164, `decQROMCopiesInv` 328, `decQROMWrite` 363, `decodedQROMSegCoh` 363 |
| Allocation separations not proved (`C5`) | 32 of 12,675 | `cxIQFTRead` |
| Census entries where the listing does more than the `.qec` demands (`L2`) | 44 of 368 | decoded-syndrome entries of the rotation-synthesis and carry-lookahead gadgets |
| Ends proved within their unit's declared span (`C6 spans`) | 7,433,194, 0 not proved, 2 scopes not compared | |
| The program's end at the paper point | not evaluated | its span reads a table the point does not give |

GidneyEkera2021's title compile reports lines of the same three kinds (2,224 loops unverified, 20 separations
not proved, 37 census entries above the demand). They say what the compiler does not prove; that paper's listing
is validated by the VM.

Two facts that bound what a VM verdict on this listing will mean. The machine file allows 10^12 qubits: it states
latencies and permissive capacities and is not a proved paper machine, so a validation says the listing's
accounting is consistent on that machine, not that the program fits a machine of the paper's size. And the
runtime is the VM's to give: the compiler does not evaluate the program's end at the paper point.

## The VM on this listing

Base VM of the shared head, `--validate-resources`, the committed paper-point inputs,
`FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000` (GidneyEkera2021's documented settings; no
abstract table arguments).

| Run | Result |
|---|---|
| 2026-10-12, CPU limit 1,800 s | no refusal; stopped by the limit inside the frame check after 30 million nodes (851 partitions, 128 walks, 427 reuses); memory flat at 5.3 GB |
| 2026-10-12, no CPU limit | running when this was written |

**So there is a listing and no verdict: no runtime and no peak-qubit count for the current program yet.**

## History

Until 2026-10-04 this folder described `CainXu2026Kernel.{qppm,qec,sysprog}`: one lookup-addition (`cxLaAt`)
cut out of the `.qppm` by a script, compiled with a scratch compiler fork, and multiplied by the call count.
Those stages were not the program and were deleted on the owner's instruction. Their 186.9 s per
lookup-addition is not comparable with the full program's figures above: the kernel's `.qppm` had also been
rewritten by scratch `.qppm → .qppm` passes (M1–M4) that the canonical compiler does not have.
