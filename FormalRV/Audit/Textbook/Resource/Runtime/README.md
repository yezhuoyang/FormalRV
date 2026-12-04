# Textbook: layer runtimes as longest paths

The textbook Shor program ([`Textbook.prog`](../../Textbook.prog): the distance-27 surface code and
a `use` of `Examples/Shor/Shor.prog`) through GE2021's code, compilation recipe and machine rule.
Every service file is GE2021's (the PPM and QEC files are GE2021's with their label changed, and
`HierarchicalRuntime.lean` proves them equal to GE2021's), so each gap to GE2021's rows is the
algorithm's: controlled modular multiplications by ripple-carry additions, one per exponent qubit,
and a coherent inverse Fourier transform over the 4,096-qubit exponent register, where GE2021 uses
windowed arithmetic on carry runways.

Each stage has two written files:

- `<stage>.services`: the layer's assumptions, a tick and the exact duration of every primitive in
  ns, each with the line of GE2021's paper it comes from (`OURS` when the paper states none). No caps,
  factories or batches: those are System assumptions.
- `<stage>.runtime`: the stage, its input file, the written bound in ns, and how the stage is
  planned ([docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md)).

The bound means: the longest path of the stage's dependency graph at the input, every primitive
priced by the services, is at most the bound (`FormalRV.Resource.Runtime.longestPath`;
[Resource/Runtime](../../../../Resource/Runtime/)). `HierarchicalRuntime.lean` reads the files and
pins the assumptions, the bounds and the table's exact ratios. Whether the complete stage meets its
bound is checked by `compiler/analysis/system_sensitivity/hierarchical_runtime` on a certificate of
the exact stage; that program coverage is checked by OCaml, not by the Lean kernel. Reports:
[`../Reports/HierarchicalRuntime/`](../Reports/HierarchicalRuntime/).

## How the stages are planned

- **The source is read as compiled.** `Shor.prog` wraps each multiplication in `ctrl j:`; the
  planner reads the source through control elimination (`Progc.elaborate`, proved sound for this
  source in `Semantic/Compilation/ControlElimination`), so the timed macros are the compiled
  `!ctl!` gadgets: `!ctl!cAddModN` (a controlled modular addition), `!ctl!swapAccMult` and
  `!ctl!encodeAdapter` (controlled register swaps). At the prog layer every Toffoli in them takes
  GE2021's 10-µs reaction (`reaction_limited_toffoli`); every other operation takes zero time.
- **The inverse transform.** It has m(m-1)/2 = 8,386,560 controlled rotations at m = 4,096.
  `decompose qftInv` and `split qftInv 1` (prog) or `split qftInv 2` (PPM) cut it from the start;
  at the PPM and QEC layers a rotation pair is extracted once per distance and moved to its qubits
  or blocks.
- **The additions at the PPM and QEC layers** are walked through (`decompose !ctl!cAddModN`,
  `!ctl!condAdd`, `!ctl!ctrlCompare`): the adders do not depend on the multiplier bit that controls
  the addition, so one unit serves all 2,049 bits.
- The stages are exactly the installed ones: `Textbook.qppm` is the compiler's output (regenerated on
  2026-10-23 with the noise block's `faults`, `success` and `shots` lines; its gadget and program
  bodies are unchanged, and `prepare_qec` gives the same `Textbook.qec`).

Reproduce from the repository root (OCaml 5.3 on PATH), one stage at a time on a quiet machine:

```text
dune build --root compiler analysis/system_sensitivity/export_hierarchy.exe
FORMALRV_HRS_PLAN_CACHE=0 OCAMLRUNPARAM=o=40 compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs both <this folder>/Textbook.<stage>.runtime . FormalRV/Audit/Textbook/Resource/Reports/HierarchicalRuntime/Textbook.<stage>.json <certificate>
```

| Stage | Bound (ns) | Days | Against GE2021 | Report |
|---|---:|---:|---:|---|
| `.prog` | 15,822,177,361,920,000 | 183.13 | ×882 | `Textbook.prog.json` |
| `.qppm` | 639,149,412,380,453,000 | 7,397.56 | ×11.1 | `Textbook.qppm.json` |
| `.qec` | 271,180,352,386,650,000 | 3,138.66 | ×2,879 | `Textbook.qec.json` |
| System `D_sys` | 337,028,142,051,340,311 | 3,900.79 | ×275 | `Textbook.system.json` (VM, `--require-specs`) |

**The planner of 17 November 2026.** The three reports were regenerated on 3 December 2026 with
`--hrs both` and `--hrs pin` after the planner fix of 17 November 2026
([docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md), "Known
limits": a cut of the stage into units could drop a dependency), by `export_hierarchy` built from a
clean archive of 66e31ef6f: the program row as archived (318 CPU-s), the PPM row with
`source_events.ml` of 42b7740e8, which keeps a unit's cell needs in a hash set and builds its
refusal text lazily (1,248 CPU-s), and the QEC row with that file and `layer_runtime.ml` of
fa051afe1, which keeps one memo entry, not two, for a rotation run that moves (12,606 CPU-s, a 15 GB
footprint); certificates byte-identical across these builds. All three rows are unchanged. Each
report records the binary's MD5 and the revision it was run at. Every run is `--hrs both` with
`FORMALRV_HRS_PLAN_CACHE=0` and `OCAMLRUNPARAM=o=40`.

## Why each row is what it is

- **Program, 183.13 days, ×882 GE2021's.** The textbook program performs 1.58·10¹² Toffolis, 583
  times GE2021's 2.71·10⁹, and nearly all of them lie on one path: each controlled addition is a
  ripple-carry chain through the accumulator, and the 2·4,096·2,049 additions act on that one
  accumulator in turn. GE2021's windowed lookups cut the additions by its window sizes and its carry
  runways shorten each addition's chain, so its program row is 4.98 hours.
- **PPM, 7,397.56 days, ×40.4 the program row (GE2021: ×3,211).** The `.qppm` keeps each Toffoli's
  seven-T Cuccaro body: its T gates are teleported from 135-µs states through 27-µs joint
  measurements and 10-µs reactions. Averaged over the 1.58·10¹² Toffolis the PPM path is 404 µs per
  Toffoli, where the program path is 10.0 µs, its one 10-µs reaction each. GE2021's PPM row is
  serialised by its lookups instead (the table-controlled writes measured one by one on the lookup's
  control), so here the textbook program is only ×11.1 GE2021's.
- **QEC, 3,138.66 days, ×0.424 the PPM row (GE2021: ×0.0016).** The lowering takes one AutoCCZ state
  per Toffoli, and a state is asked for when the blocks of its Toffoli are free, never ahead: each
  Toffoli on the accumulator's chain waits for its state's 135-µs production and its surgery,
  171 µs a Toffoli on average. GE2021's QEC row overlaps its work (its blocks are busy 312 at a time
  on average; 26.16 h for 2.71·10⁹ Toffolis); here the additions are one chain.
- **System, 3,900.79 days, ×275 GE2021's.** The VM-validated listing on `register_tiles.machine`
  (30,064,832 qubits, 10 factories, 18,535 decoders; `Resource/README.md`): ×1.243 the QEC row, 213 µs a
  Toffoli, where the QEC row assumes every state ready 135 µs after its request and no limit on
  factories, decoders or routing.

## Success probability, row by row

The shot count is proved at the `.qppm` layer: `E[N] <= 1/(exp(-Λ)·b)`, `Λ` summed over the
`.qppm`'s fault locations at GE2021's published rates, with `b` the textbook program's proved
success 4/(300π²) > 1.3509·10⁻³ less the rotations' approximation error 2.44·10⁻⁴
(`Resource/Logical/ErrorBudget/Shots.lean`). The layers below are assumed to realise the rates;
they supply only the time of an attempt, which fixes the idle locations. The table is
`export_hierarchy.exe --expected-attempts` (ResourceVC `figures/expected_attempts.json`).

| Row | Λ | Success | Expected attempts | Gap | Expected time |
|---|---:|---:|---:|---:|---:|
| Proved source success | 0 | 1.351·10⁻³ | 740 |  |  |
| + synthesis (approximation) error | 0 | 1.107·10⁻³ | 903 | ×1.22 |  |
| + the `.qppm`'s logical measurements and states | 604.9 | 2.2·10⁻²⁶⁶ | 4.5·10²⁶⁵ | ×10²⁶³ |  |
| + idle over the full program's longest path | 864.2 |  | 1.9·10³⁷⁸ | ×10¹¹³ | 10³⁷⁸ yr |
| + idle over the PPM program's longest path | 369,210 |  | 10¹⁶⁰ ³⁴⁹ | ×10¹⁵⁹ ⁹⁷¹ | 10¹⁶⁰ ³⁵⁰ yr |
| + idle over the QEC program's longest path | 5,049.8 |  | 1.1·10²¹⁹⁶ | ×10⁻¹⁵⁸ ¹⁵³ | 10²¹⁹⁷ yr |
| + idle over the System deadline (VM) | 6,129.1 |  | 6.2·10²⁶⁶⁴ | ×10⁴⁶⁹ | 10²⁶⁶⁶ yr |

Every row charges the program's 16,391 surface blocks for that row's runtime at 10⁻¹⁵ per block-round
(one round per µs), and the PPM row also each fresh PPM qubit for its lifetime in the certificate.

- **Source success.** Without any logical error a run recovers the order with probability above
  1.3509·10⁻³, so 740 runs are expected; with the transform's approximation error, 903.
- **The `.qppm`'s states.** The `.qppm` keeps each Toffoli's seven-T Cuccaro body (its QEC stage then
  takes one AutoCCZ state per Toffoli; GE2021's `.qppm` was recompiled with one CCZ-type state per
  Toffoli, its stage `S-ACCX-OPEN`). The shot count is the `.qppm`'s, so 1.108·10¹³ `|T>` states at
  5.44·10⁻¹¹ give Λ = 602.5 on every row.
- **Idle.** Every row charges the program's blocks for that row's runtime at 10⁻¹⁵ per block-round:
  Λ 259 over the program row, 5,524 over the System deadline. At d = 27 the textbook program cannot
  finish: its expected attempts are astronomically many at every row, where GE2021's are 1.8·10⁵ at
  the System row.
