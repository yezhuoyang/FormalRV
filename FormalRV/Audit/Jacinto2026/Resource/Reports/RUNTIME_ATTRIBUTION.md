# Jacinto2026 runtime attribution at the monolithic point

[Resource findings](../README.md) · [Validation receipts](Validation.md) · [Layer runtimes](../Runtime/README.md) · [Guide](../../README.md)

**Scope.** This report is of the listing on the machine before the seven-audit standard (`fc1ed3ef`,
37.2 days on `monolithic.machine`). The listing of record is now on the standard machine (`85fca1a4`,
45.1 days, [Inputs/Standard](../Inputs/Standard/README.md)) and is not attributed per gadget here.

This report asks where the distance lies between that listing (37.2 days, admitted by the
resource VM) and the paper's monolithic column (20 d 9 h), and how much of it is ours (compiler,
machine model, VM accounting) and how much the paper's (timings it assumes but does not schedule).
Last updated 2026-10-21; the history is in git. The layer-by-layer longest paths, from the author
model down to the listing, are in [Runtime](../Runtime/README.md).

**Every Toffoli takes one regular `|CCZ>` (2026-10-21).** The paper injects regular CCZ states and
no Auto-CCZ (`appendix_magic_state_v2.tex:38-39`). The `.qppm` now does so for the three Toffolis
whose closing quarter a CX on the target cancels too (S-CCX-OPEN), which were seven-T bodies; the
lowering had already fused them into `|CCZ>` requests, so the recompiled listing has the same
deadline, peak and location counts as before.

The point is the [monolithic inputs](../Inputs/README.md): `n = 2048`, `c_pad = 28` (`jL = 2076`),
`w_e = w_m = 5`, 605 full and one partial exponent windows, 415 full and one partial multiplicand
windows per product-addition, two CCZ factories of 109.3 µs, a 1,000 ns syndrome round, a 10 µs
reaction time.

## Result

| | Paper (author model) | Listing of record |
|---|---|---|
| Whole program | 20.37 d (`jacinto_model.ml` at `c_pad = 28`; the paper prints 20 d 9 h) | **37.21 d** (`RESOURCE_VALIDATED`) |
| Lookup–add–unlookup steps | 503,056 (`2 · (n_e/w_e) · (n + c)/w_m`, real-valued) × 3.498 s | 503,040 full steps × 6.368 s = 37.07 d; 1,212 last-window steps × 4.212 s = 0.06 d |
| Coset initialisers | 2 × 84.1 s | 2 × 235.4 s = 0.005 d |
| Semiclassical readout (3,029 bits, rotation synthesis) | not charged | 0.07 d |

The step count agrees with the paper's to 0.003%. The gap is the step: **6.368 s against 3.498 s,
a factor of 1.82**.

| Per full step | Paper | Listing | Listing − paper |
|---|---:|---:|---:|
| Lookup (`jcLookup`, 1,022 Toffolis) | 843 ms | 1,914 ms | +1,071 ms (37%) |
| Adder (`jcAdder`, 2,075 Toffolis) | 2,583 ms | 3,216 ms | +633 ms (22%) |
| Unlookup (`jcUnlookup`, 61 Toffolis) | 71 ms | 1,237 ms | +1,166 ms (41%) |
| Step | 3,498 ms | 6,368 ms | +2,870 ms |

The paper's times are its App. I–K cost algebra at `d = 35` (`compiler/analysis/system_sensitivity/jacinto_model.ml`):
a CNOT is 4d = 140 µs, an AND and its measured uncompute 545 µs, a MAJ cell 745 µs (2 CNOT +
the CCZ interaction 7d + the fix-up of 10 µs and 1.5 CNOT), a UMA cell 500 µs, and the factory runs
in parallel with the interaction. The listing's times are the compiler's contracts, which the VM
admitted; the per-cell figures below are read off the listing's spans.

**One logical CNOT costs the same in both.** A lattice-surgery CNOT in the listing (an ancilla patch
over d rounds, then two merges of cat preparation and d rounds) takes about 134 µs; the paper charges
140 µs. The difference is in how many operations are charged and whether they overlap.

## The adder: 3,216 ms against 2,583 ms

Per bit the listing spends 960.5 µs in the forward cell, 550.1 µs in the reverse cell and 36.3 µs in
the CX cascade, 1,546.9 µs in all; the paper's MAJ and UMA are 1,245 µs.

The forward cell (`gidneyInterior`, 960.5 µs; the paper's MAJ, 745 µs), from the listing:

| Phase | Listing | Paper |
|---|---:|---:|
| Wait for the `|CCZ>` state | 109.3 µs | 0 (overlapped) |
| The three CCZ merges, run together (cat preparation, 35 rounds) | 62.7 µs | 245 µs (7d) |
| Decode of the CCZ measurements | 10 µs | 10 µs |
| The classically controlled corrections and the cell's three CX, as scheduled | 778.5 µs | 490 µs (1.5 CNOT of fix-up in expectation, 2 CNOT) |

Of the last row, three CZ corrections run one after another from 182 to 691 µs (169.8 µs each,
because each shares a data patch with the next); more controlled blocks and the CX merges follow.
The VM charges every `when` body as present, an upper bound; the paper charges the expectation,
1.5 corrections of the 3. The measured Gidney adder's forward cell has three CX after its AND, the
paper's MAJ two.

The same members compiled as stand-alone gadgets with affine wires (`gidneyForward`,
`gidneyMeasReverse`, `finalCxCascade`, unreached in this listing) pipeline their cells: pitches
850,955 ns, 366,385 ns and 99 ns per bit, 1,217.4 µs in all, below the paper's 1,245 µs. Inside
`jcAdder`, where the members' wires are the non-affine map `jcTri` (`Map_inline`), the loops'
pitches are the full cell spans (960,505, 550,140 and 36,258 ns), so consecutive cells do not
overlap: +329.5 µs per bit, **+674 ms per step**. The cause in the scheduler is not established here.

## The lookup: 1,914 ms against 843 ms

`jcLookup` is two depth-9 unary iterations: 1,022 internal nodes at 1,406 µs each (1,437 ms) and
1,024 leaves at 466 µs each (477 ms). The paper charges a node 685 µs (an AND with its uncompute,
545 µs, and a CNOT) and a leaf one CNOT, 140 µs.

- A node waits 109.3 µs for its `|CCZ>` state, and its three CCZ merges run one after another
  (62 µs each, starting at 109.5, 172 and 234 µs), where `gidneyInterior`'s run together. The node's
  control is the non-affine address expression of `jcQROM`; why the merges are not overlapped is not
  established here. The rest of the node (corrections charged as present, the CNOTs, the measured
  uncompute) is not decomposed further.
- A leaf writes a 2,048-bit table entry through one multi-target CX: a cat state over 2,049 patches
  grown in 12 layers, then a merge of d rounds.

## The unlookup: 1,237 ms against 71 ms

| Part | Listing | Paper |
|---|---:|---:|
| X readout of the 2,048 target wires (`jcMeasureX`) | 814 ms (397.3 µs per wire, one after another) | 20.5 ms (n measurements of 10 µs) |
| Unary register over the multiplicand window | 194 ms | 25.6 ms (`unary(32)`) |
| Phase leaves (1,024 classically controlled CZs) | 174 ms | 25.0 ms (`lookup(5)`) |
| Unary initialisation and release | 48 ms | (in `unary(32)`) |
| Other | 7.5 ms | |

The readout is finding J9: on the certified stage R1's `reset-read` no longer fuses `jcMeasureX`'s
Hadamard with its measurement, so each wire is read through a lattice-surgery Hadamard. The listing
compiled from the `.qppm` before the certified stage fused all 2,048 into X reads with reset, 81 µs
in all (32.67 days, also admitted by the VM, [Validation](Validation.md#system-listing-and-vm-verdict)).

## The coset initialisers: 235 s against 84 s each

28 rounds of the controlled constant addition (4.78 s each against the paper's 2.29 s) and 28 of the
comparison (3.62 s; the paper charges 14 of 1.42 s, half the rounds in expectation, since the
comparison runs only when its measurement gives 1; the VM charges every round). Both initialisers
together are 0.015% of the runtime.

## Counterfactual compiles

Each is the recipe of [Validation](Validation.md#system-listing-and-vm-verdict) on the stored
`.qec`, with one input changed.

| Configuration | Runtime | Step | Whose effect |
|---|---:|---:|---|
| Listing of record | 37.21 d (VM) | 6.368 s | |
| `reset-read` fusion of the readout (the listing before the certified stage) | 32.67 d (VM) | 5.591 s | ours: R1 on the certified stage (J9) |
| `|CCZ>` and `|T>` states ready within a round: factory and request latency 1 µs ([Inputs/Counterfactual_ready_magic](../Inputs/Counterfactual_ready_magic/README.md)) | 33.76 d (VM) | 5.783 s | the paper's assumption that states are produced ahead |

With states ready, the adder falls by 230 ms per step (112 µs per bit, the factory wait), the lookup
by 111 ms and the unlookup by 244 ms (`jcMeasureX`'s per-wire `|Y+>` wait). The two factories'
throughput (one state per 55 µs) is not a limit: a step consumes one state per 1.5 ms of adder.

## How the factor of 1.82 divides

| Factor | Size (per step) | Whose |
|---|---:|---|
| X readout by surgery Hadamards instead of fused X reads (J9) | +793 ms | ours: the R1 pass on the certified stage |
| Adder cells not overlapped under the `jcTri` placement | +674 ms | ours: the scheduler (cause not established) |
| Waiting for factory states before each Toffoli | +585 ms with states ready (−9.2%) | the paper's assumption that states are ready; our machine requests them on demand |
| Corrections and comparisons charged as present, not in expectation | part of the forward cell's +288.5 µs after the decode; half the comparisons | ours: the VM's sound accounting of `when`; the paper charges expectations |
| Lookup nodes' serial CCZ merges, leaves' 12-layer cat states | part of the lookup's +1,071 ms | ours: the scheduler and the fan-out implementation |

These overlap (for example, the factory wait is inside the adder's cell spans) and do not add to the
total exactly. With the readout fused and states ready, an uncompiled estimate is about 30 days
(5.23 s per step: the fused listing's 5.591 s less the ready-state saving outside `jcMeasureX`,
0.363 s); that combination has not been compiled, because the `.qec` before the certified stage is
not stored.

## Not attributed

- The 13,077,534 `|CCZ>` requests the VM counts beyond the source's 1,591,270,802 Toffolis
  ([Logical/ToffoliCount](../Logical/ToffoliCount.lean)).
- The lookup node's 1,406 µs beyond the CCZ wait and its three merges.
- Why the scheduler does not overlap `jcAdder`'s cells or `jcQROM`'s merges.
