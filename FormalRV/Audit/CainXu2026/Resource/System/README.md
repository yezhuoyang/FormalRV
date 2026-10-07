# CainXu2026: system resources

[Resource findings](../README.md) · [Paper guide](../../README.md) · [Inputs and reproduction](Full/README.md)

## The stages

`CainXu2026.prog → CainXu2026.qppm → CainXu2026.qec → CainXu2026.sysprog`, all in the paper folder, all the whole
Shor program: two coset preparations, the Hadamards, `cxModExp`, `cxIQFT`, `cxExpMeasure` and the readout.
Nothing is pruned or reduced. The distinction between current generation and recorded stage provenance is in
[Full/README.md](Full/README.md).

| Stage | md5 of the joined stage |
|---|---|
| `CainXu2026.qec` | `e26221a8a7c3f0417d9ad5a16f4e0988` |
| `CainXu2026.sysprog` | `588bc66b09360f11254b4f6d14009578` (491 MB) |

The `.sysprog` is milestone M6 (2026-10-07), compiled in 3,722 s by the canonical staged compiler at
`b7453179`, and it passed the compiler's mandatory checks (C2 incl. 59 family instances, 44 with
members sharing a block; C4; K4-K6; C6 capacity, trips (26 loops not compared, 0 not proved, 0 overlapping loops unverified) and spans
(0 not proved); L1; L2; L3 (0 open)). C5 is report-only: 43 separations not proved. Its inputs:

- `.prog` with S2 (one parity grid per unlookup), Lean re-proof installed (6e7c9741);
- `.qppm` with S-CCX (formalrv-53, Lean-pinned, f6a1f1a9);
- `.qec` by R1 with the installed list plus `fuse-fanout`, carrying the per-block `over` and
  `mask=input` clauses (command in `Milestones/M5_s2_sccx_all/r1_command.txt`);
- staged options GE2021's set + `adaptive-pitch, independent-trips, fan-ladders, presence-split,
  dyadic-clocks, min-arms, reserve-maintenance`, background maintenance, `--point`.

Command, logs and the runtime files: `Milestones/M6_s2_sccx_all/`. Earlier milestones (M1-M5) and their
refusals are kept beside it.

## Runtime at the RSA-2048 paper point

`Milestones/M6_s2_sccx_all/runtime_at_paper_point.txt` and `runtime_breakdown_at_paper_point.txt`: the
listing's declared spans at `Full/CainXu2026.paper_point.inputs` (the Lean-proved point): 5.72e5 days.
These are compiler-declared spans that the C6 span check proves the schedule stays within: compiler-checked,
NOT yet VM-validated. The machine for this figure is the saved `Milestones/M6_s2_sccx_all/CainXu2026.machine` (qubits, gates and decoders at 1e12; classical,
ancilla and routing bandwidths 1e6 per us).

The saved compiler report could not itself evaluate the final numeric span at the point; the linked standalone span calculation supplies that value. Family-mask sampling and representative checks also have the scope printed in that report. Passing them is not an end-to-end physical proof.

The current `Full/` machine and factory contracts changed after M6. Recompilation from those inputs is a new experiment; do not attach its assumptions to M6's number.

## History

Until 2026-10-04 this folder described `CainXu2026Kernel.{qppm,qec,sysprog}`: one lookup-addition (`cxLaAt`)
cut out of the `.qppm` by a script, compiled with a scratch compiler fork, and multiplied by the call count.
Those stages were not the program and were deleted on the owner's instruction. Their 186.9 s per
lookup-addition is not comparable with the full program's figures above: the kernel's `.qppm` had also been
rewritten by scratch `.qppm → .qppm` passes (M1–M4) that the canonical compiler does not have.
