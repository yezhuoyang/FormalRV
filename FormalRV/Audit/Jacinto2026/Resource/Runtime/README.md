# Jacinto2026: layer runtimes as longest paths

Each stage has two written files:

- `<stage>.services`: the layer's assumptions, a tick and the exact duration of every primitive in ns, each with the paper line it comes from (`OURS` when the paper states none). No caps, factories or batches: those are System assumptions.
- `<stage>.runtime`: the stage, its input file, the written bound in ns, and how the stage is planned: its paper, its source program (for the Toffoli census), the timed macros run as one unit (at the prog layer, with the service their Toffolis take). How to set these up for a paper: [docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md).

The bound means: the longest path of the stage's dependency graph at the input, every primitive priced by the services, is at most the bound (`FormalRV.Resource.Runtime.longestPath`; [Resource/Runtime](../../../../Resource/Runtime/)). At each layer the primitives are assumptions, priced by that layer's services; the layer below implements them, and its row replaces those prices with its own longest path. `HierarchicalRuntime.lean` reads the files and pins the assumptions, the bounds and the table's exact gaps. Whether the complete stage meets its bound is checked by `compiler/analysis/system_sensitivity/hierarchical_runtime` on a certificate of the exact stage; that program coverage is checked by OCaml, not by the Lean kernel. Reports: [`../Reports/HierarchicalRuntime/`](../Reports/HierarchicalRuntime/).

Reproduce from the repository root (OCaml 5.3 on PATH):

```text
dune build --root compiler analysis/system_sensitivity/export_hierarchy.exe
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs both <this folder>/<stage>.runtime . FormalRV/Audit/Jacinto2026/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs pin <this folder>/<stage>.runtime . FormalRV/Audit/Jacinto2026/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --expected-attempts . <out.json> FormalRV/Audit/Jacinto2026/Resource/Runtime/Jacinto2026
```

`both` plans the stage once, generates the earliest-start certificate, then checks the stored certificate over the same plan with a fresh checker, and writes one report. `pin` writes the checked runtime as the stage's bound and settles the report. The program row's report was regenerated on 3 December 2026 with `--hrs both` and `--hrs pin` after the planner fix of 17 November 2026 ([docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md), "Known limits": a cut of the stage into units could drop a dependency), by `export_hierarchy` built from a clean archive of 66e31ef6f with `source_events.ml` of 41e82881b (5,035 CPU-s); it is unchanged. The QEC row's report was regenerated on 4 December 2026 the same way, checked beside its generation (`FORMALRV_HRS_CHECK_BESIDE=1`, `FORMALRV_HRS_PLAN_CACHE=0`, `OCAMLRUNPARAM=o=40`), by `export_hierarchy` built from 844c751e9 (57,931 CPU-s). The PPM row's report was regenerated on 5 December 2026 the same way, with `walk one-record jcMultiplication` (below), by `export_hierarchy` built from 950278d6b (740 CPU-s). Each report records its binary's MD5 and the revision as its run started. The System row is the listing's written deadline `D_sys`, admitted by the VM in `--require-specs` mode ([`Jacinto2026.system.json`](../Reports/HierarchicalRuntime/Jacinto2026.system.json)).

The stages are the installed ones at the monolithic point ([`../Inputs/monolithic.inputs`](../Inputs/monolithic.inputs)). Every Toffoli takes one regular `|CCZ>` state, as the paper injects it (`appendix_magic_state_v2.tex:38-39`); none is a seven-T body.

| Stage | Bound (ns) | Days | Gap | Report |
|---|---:|---:|---:|---|
| Paper (author algebra at `c_pad = 28`; tab:resource prints 20 d 9 h) | 1,759,680,597,366,400 | 20.367 | | `jacinto_model.ml` |
| `.prog` | 1,745,982,675,800,000 | 20.208 | ×0.992 | `Jacinto2026.prog.json` (1,591,270,856 Toffolis) |
| `.qppm` | 149,859,779,258,926,000 | 1,734.488 | ×85.83 | `Jacinto2026.qppm.json` (`walk marks`, `walk one-record jcMultiplication`; 161 unit certificates), checked after the planner fix of 17 November 2026 (149,849,264,450,541,000 before it, with `walk marks` alone) |
| `.qec` | 590,480,586,293,200 | 6.834 | ×0.003940 | `Jacinto2026.qec.json` (`walk loop-runs`; 113 unit certificates), checked after the planner fix of 17 November 2026 (590,480,569,252,400 before it) |
| System `D_sys` | 3,895,886,506,273,748 | 45.091 | ×6.598 | `Jacinto2026.system.json` (VM, `--require-specs`; the machine of the seven-audit standard) |

Each gap is the ratio to the preceding row. Against the program row, the QEC row is ×0.338 and the System row ×2.231.

**The planner of 17 November 2026.** The program row was computed again after the fix and is unchanged. The PPM row was computed again after the fix with `walk one-record jcMultiplication` (below): 2.92 hours longer (149,859,779,258,926,000 ns against 149,849,264,450,541,000), 1,734.49 days against 1,734.37. The QEC row was computed again after the fix: 17.04 ms longer (590,480,586,293,200 ns against 590,480,569,252,400), 6.834 days either way.

## Why each row is what it is

- **Paper, 20.367 days.** The author algebra (`jacinto_model.ml`, the authors' cost model replayed) is serial: 503,056.32 lookup–add–unlookup steps of 3.497645 s and two coset initialisers of 84.0875 s, each step's Toffolis priced as their injection (7d + t_r + 1.5 CNOT), CNOTs, fix-ups and measurements. Its 20 d 9 h is the paper's tab:resource figure.
- **Program, 20.208 days, ×0.992.** The services price each kind of Toffoli as the algebra does, with its CNOTs and fix-ups; everything else is free. At these prices the algebra's steps are 20.246 days; the unlookup's 2,048 readouts of the target register at t_r (20.5 ms a step, 0.119 days in all), which the algebra charges, are free at this layer. The program has 503,040 full steps and 1,212 smaller last-window steps, 0.037 days more than the algebra's real-valued count, and its dependencies let consecutive steps overlap by 0.074 days: the serial sum of its Toffoli prices is 20.282 days, its longest path 20.208. The path is nearly serial: the 1,591,270,856 Toffolis keep 1.004 in flight on average (`--hrs busy`: 60.84 days of busy time over the wires, three per Toffoli).
- **PPM, 1,734.49 days, ×85.8.** Table-controlled writes, free in the program, become joint measurements. Every 1 bit of a lookup's table entry is a controlled X through a `|Y+>` state (`jcQROM`'s leaf): a Z⊗X measurement on the leaf control of the unary-iteration tree, `q[cBase]`, and the target bit, then a Z measurement on the control, each a 70 µs layer of `2d` rounds. One wire, that control, is busy 98.7% of the path (`--hrs busy`): 293 s per lookup–add–unlookup step, one measurement after another, against the program row's 3.46 s a step. The 8,280 wires keep 2.0 measurements in flight on average. Zhou2025's PPM row (×1,234) and GE2021's are the same mechanism.
- **QEC, 6.834 days, ×0.0039 (×0.338 the program row).** The lowering fuses each table entry's writes into two 35-round merges, Z⊗Z on the leaf control and an ancilla, then one multi-target X merge over the entry's 1 bits (the per-bit work is frame updates), so the control's chain of joint measurements disappears. Each Toffoli is priced by its operations rather than by the paper's serial algebra: its `|CCZ>` takes 109.3 µs to produce but is produced beside the data's merges (factories are unlimited at this layer), and its couplings are 35-round merges with a 10 µs decode. A lookup–add–unlookup step takes 1.17 s against the program row's 3.46 s and the algebra's 3.50 s. The 8,280 blocks are busy 64.8 at a time on average (`--hrs busy`: 442.7 days of block time), and the busiest only 0.90 of the 6.83 days, so most of the path runs through work on no data block: magic-state production, the states' own blocks, merges' ancilla rounds and decodes.
- **System, 45.091 days, ×6.60.** The listing of record on the machine of the seven-audit standard. On the machine before the standard, with unbounded services and a 475 ns readout, the listing took 37.205 days; here a step takes 7,718 ms against 6,368 ms: 1,075 ms more waiting for decoder input (each decoder takes the board's 1,224 bits/µs, so a 35-round decode waits 35 µs for its input before its latency starts; the compiler's streamed decode is off in this recipe), 241 ms more from the 1,075 ns check round against the paper's 1 µs cycle (the 475 ns readout before hid it), and 0.1 points from the readout and decoder latency. That listing is attributed per gadget in [RUNTIME_ATTRIBUTION](../Reports/RUNTIME_ATTRIBUTION.md): a step took 6.368 s against the QEC row's 1.17 s and the algebra's 3.498 s. A logical CNOT costs about the same in both (134 µs against 140 µs); the difference is in what is charged and what overlaps: the unlookup's readout, one surgery Hadamard per wire (+1,166 ms a step), the lookup's nodes (+1,071 ms), and the adder's cells, which wait 109.3 µs for each `|CCZ>`, run every conditional correction as present and do not pipeline inside the non-affine `jcTri` placement (+633 ms).

The tool's source census counts 1,591,270,856 Toffolis, 54 more than the Lean count of the parsed source ([ToffoliCount](../Logical/ToffoliCount.lean), 1,591,270,802: 27 more per coset initialiser); the difference is not resolved here.

## The PPM walk

With every source cell its own record the corrected planner keys each lookup–add–unlookup step's
cells through the placed formals of its calls: 3.83·10⁶ distinct shared calls, and a walk whose
rate projected about nine days within 12 GB. The stage is walked with `walk marks` and
`walk one-record jcMultiplication`: every source cell named under one of the 606 multiplications
(13 gadgets) is one record. Before planning, the tool runs the program at the inputs and refuses
unless no such cell is named anywhere else; it compares the 3,024,798 cell indices named outside
(the exponent bits and the coset initialisation) with the spans of the 606 calls. Every access to a
merged cell then uses the one record, which only adds dependencies, and the certificate is checked
over the stage's dependencies with the added ones. A guard on the record over a unit that writes it
is refused, as in every walk ([HIERARCHICAL_RUNTIME](../../../../../docs/design/HIERARCHICAL_RUNTIME.md),
"Everything cut out from under a guard"). The stage plans to 10,783 unit instances; the walk applies
465,944 units (1,082,877 memo hits, 161 certificates), and generation and check take 740 CPU-s in
a 3.9 GB working set. The row is a checked upper bound of the stage's longest path. With the merge
the planner also cuts the stage otherwise, and on three cuts of the stage the merged row is between
0.032% below and 0.007% above the exact walk (the table in HIERARCHICAL_RUNTIME, "Known limits").

## The QEC row

The QEC stage is walked with `walk loop-runs`: a loop whose body makes no call joins its run of
statements as one unit, so a lookup leaf's frame updates over the 2,048-bit target are one unit, not
one per bit (at the one-window point the longest path is the same, with 420 times fewer units). With the
corrected planner it plans in 2,199 cpu seconds (40 forms, 103,998 instances; 7 relocated loops) to
2,573,630,165 unit applications. Its loops do not recur, so the walk applies every one of them,
nearly all from the memo (113 certificates), and it was checked beside its generation
(`FORMALRV_HRS_CHECK_BESIDE=1`): 57,931 CPU-s, a heap of about 9 GB. Two gaps in the QEC planner had to be fixed for it to plan at all: a `ppmrot` alone
in a run (the readout's rotations) left its block base unbound, and a unit gadget's body may name a
program parameter (`jcUnlookup` reads `bits`), which the extractor did not bind.

## Success probability, row by row

The shot count is proved at the `.qppm` layer ([StochasticSuccess](../../Semantic/Compilation/StochasticSuccess.lean)):
`E[N] <= 1/(exp(-Λ)·b)`, `Λ` summed over the `.qppm`'s fault locations at the paper's published
rates (Eq. (1): `2.1·10⁻¹⁷` per block-round at `d = 35`, a logical measurement `d` rounds of it;
factory 4's `2.1·10⁻¹³` per CCZ or T state). The layers below are assumed to realise these rates;
they supply only the time of an attempt, which fixes the idle locations: every logical block, one
location per 1 µs code cycle. Each row changes one assumption of the row above, so each gap names
its cause; a gap is to the row above it that is established. The table is `export_hierarchy.exe
--expected-attempts`; the authors' own model is [`Jacinto2026.success`](Jacinto2026.success).

| Row | Λ | Success | Expected attempts | Gap | Expected time |
|---|---:|---:|---:|---:|---:|
| Paper's estimate | 0 | 0.983 | 1.02 |  | 20.7 d |
| Paper's formula, recomputed from its inputs | 0 | 0.983 | 1.02 | ×1 | 20.7 d |
| Paper's inputs as a stochastic-fault bound | 0.01526 | 0.983 | 1.02 | ×1 | 20.7 d |
| + proved source success | 0.01526 | 0.8568 | 1.17 | ×1.15 | 23.8 d |
| + synthesis (approximation) error | 0.01526 | 0.8567 | 1.17 | ×1 | 23.8 d |
| + the `.qppm`'s logical measurements and states | 0.007439 | 0.8635 | 1.16 | ×0.992 | 23.6 d |
| + idle over the full program's longest path | 0.311 | 0.6374 | 1.57 | ×1.35 | 31.7 d |
| + idle over the PPM program's longest path | 77.7 | 1.64·10^-34 | 6.11·10^33 | ×10^34 | 2.90·10^34 yr |
| + idle over the QEC program's longest path | 0.1101 | 0.7792 | 1.28 | ×10^-34 | 8.8 d |
| + idle over the System deadline (VM) | 0.6848 | 0.4386 | 2.28 | ×1.78 | 102.8 d |

- **The authors' result, reproduced exactly.** The paper prints no success probability; it divides
  the summed operation time by it (`Resource_estimation.tex:13`). The authors' code (replayed in
  `jacinto_model.ml`) gives p_fail = 0.016972, success 0.983. Its terms, as `Jacinto2026.success`
  states them in the code's product form: one CCZ state per Toffoli at factory 4's 2.1·10⁻¹³; the
  injection's interaction, the routing patch beside 4,141.5 logical rows for 3d rounds, 9.39·10⁻¹²
  per Toffoli; the coset deviation, 2^−28 per step; and the idle term of Eq. (1) as the code
  evaluates it, 0, because 1 − x rounds to 1 in binary64 (finding J1). Their product is 0.98301,
  0.983 to three decimals; the rest of the code's p_fail is its binary64 evaluation of the
  interaction term, 0.1% lower.
- **Proved source success, ×1.15.** The proved source row, `1 − ehTail − 2^−ehB ≥ 0.87`, holds
  only for `ehB ≤ 3` at `c_pad = 28` (the runway guard `4^(ehB+1)·2·numMults·(numWinMul + 2) ≤
  2^cm`), so its deviation term 2^−3 replaces the authors' 503,056 × 2^−28 = 0.0019: the proved bound
  on the coset representation's deviation is much weaker than the authors' estimate. **Synthesis
  error, ×1.00:** `E ≤ 10⁻⁴`.
- **The `.qppm`'s locations, ×0.99.** The `.qppm`'s 9.66·10¹² logical measurements and `|Y+>`
  preparations at 35 rounds of 2.1·10⁻¹⁷ (Λ 0.0071) and its 1.59·10⁹ CCZ states (0.0003) replace
  the authors' locations. The success rises: the authors' interaction term (0.0149) is not a
  location of the `.qppm`, which charges a joint measurement as one patch for d rounds, while the
  paper charges the routing patch beside every logical row. This row exposes a gap of the method,
  not of the paper: the `.qppm` count does not see the routing area of a long-range merge.
- **Idle, layer by layer.** Every row charges the program's 8,280 blocks for that row's runtime,
  one location per 1 µs cycle at 2.1·10⁻¹⁷. Over the program's 20.21 days that adds 0.304, the term
  the authors' code evaluates as 0 (J1): success 0.637, ×1.35. The PPM program's 1,734 days give
  77.7: the program's blocks over that time 26.1, and the fresh PPM qubits' lifetimes 51.6 (2.46·10²¹
  qubit-ns, the `|Y+>` ancillas of the table writes waiting on the control's serial chain): 6.1·10³³
  attempts. The QEC lowering fuses those writes into merges; the QEC program's 6.83 days add 0.103:
  success 0.779, 1.28 attempts, 8.8 days. The System deadline, 45.1
  days, adds 0.677: success 0.439, 2.28 attempts, 102.8 days. The Lean bound for the listing of
  record, `StochasticSuccess.success_at_point` (≥ 0.4625), uses the VM's own location counts.
