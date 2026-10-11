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

**There is no `CainXu2026.sysprog`.** The timed listing that stood in the paper folder until 2026-10-11
(milestone M6, 491 MB) and the records of milestones M1–M8 in this folder were compiles of the earlier
unary-lookup program. They were removed with that program: their runtime (5.72e5 days at M6) and their check
counts say nothing about the current one.

## The first compile of the current program

2026-10-11, staged compiler at `2a10f18c`, the Cain–Xu command of `scripts/regenerate_paper_listings.py` with the
inputs in `Full/`, run under a memory guard on the shared 32 GB development machine. The input was the `.qec`
lowered that morning (`caa5385e…`); the installed stage differs from it in one line, a record offset in
`decodedQROMSegCoh`.

| Compiler stage | Time | Result |
|---|---|---|
| Admission | 1.2 s | passed |
| Expansion | 56.5 s | 73 gadgets |
| Template check | 119.0 s | 7,644 helper checks, 305 merges, 59 family instances, 0 unverified |
| System calls and their check | 15.9 s | passed |
| Address allocation, its keep and its check | 22.4 s | passed |
| Scheduler | stopped | 24 units placed; the heap grew from 4.6 GB to 10.1 GB on the fan ladders and logical frames |

The guard stopped the compile after 319 s, at a working set of 9.8 GB with 2.1 GB of memory left free. **No
listing was written, so there is no runtime, no peak-qubit count and no VM verdict for the current program.** The
scheduler's memory on large units is the open item; the same compiler finishes GidneyEkera2021 and Gidney2025.

## History

Until 2026-10-04 this folder described `CainXu2026Kernel.{qppm,qec,sysprog}`: one lookup-addition (`cxLaAt`)
cut out of the `.qppm` by a script, compiled with a scratch compiler fork, and multiplied by the call count.
Those stages were not the program and were deleted on the owner's instruction. Their 186.9 s per
lookup-addition is not comparable with the full program's figures above: the kernel's `.qppm` had also been
rewritten by scratch `.qppm → .qppm` passes (M1–M4) that the canonical compiler does not have.
