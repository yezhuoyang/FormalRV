# GidneyEkera2021Fixed: layer runtimes as longest paths

[Resource findings](../README.md) · [GE2021's layer runtimes](../../../GidneyEkera2021/Resource/Runtime/README.md)

The same files as GE2021's: `<stage>.services` (the layer's primitive durations, each with its
source) and `<stage>.runtime` (the stage, its inputs, the written bound, the timed macros). The
services are GE2021's re-priced at `d = 31`: a double-access lookup Toffoli in `d/2 = 15.5 µs`, a
joint measurement in `d = 31` cycles, a factory cycle of `5d = 155 µs`, and the reaction scaled from
GE2021's 10 µs at `d = 27` with the syndrome volume of a `d`-round window, `10 µs·(31/27)³ = 15.136 µs`
(the machine's decoder latency, [Inputs](../Inputs/README.md)); the 1 µs cycle is unchanged. The
services are written in 1-ns ticks. The stages read the point of record's inputs
(`../Inputs/GE2021Fixed.inputs`). `DistanceLaw.lean` proves that these services charge the machine's
decode and factory times, and that every machine of the study prices them by the distance law from
GE2021's title machine at `d = 27` ([Inputs](../Inputs/README.md)).

| Stage | Bound (ns) | Hours | Report | GE2021 |
|---|---:|---:|---|---:|
| `.prog` | 14,531,601,027,040 | 4.037 | [`GE2021Fixed.prog.json`](../Reports/HierarchicalRuntime/GE2021Fixed.prog.json) | 4.982 h |
| `.qppm` | 11,504,525,410,698,712 | 3,195.702 | [`GE2021Fixed.qppm.json`](../Reports/HierarchicalRuntime/GE2021Fixed.qppm.json) | 16,000.3 h |
| `.qec` | 21,174,789,606,920 | 5.882 | [`GE2021Fixed.qec.json`](../Reports/HierarchicalRuntime/GE2021Fixed.qec.json) | 26.161 h |
| System `D_sys` | 421,284,068,022,944 | 117.023 | [`GE2021Fixed.system.json`](../Reports/HierarchicalRuntime/GE2021Fixed.system.json) (VM, `--require-specs`) | 341.635 h |

**The planner of 17 November 2026.** The three layer rows were regenerated on 3 December 2026 with `--hrs both` and `--hrs pin` by `export_hierarchy` (program row: built from 66e31ef6f, a clean archive; PPM and QEC rows: the same archive with `source_events.ml` of 41e82881b and of 42b7740e8, which keep a unit's cell needs in a hash set and build its refusal text lazily, certificates byte-identical) after the planner fix of 17 November 2026 ([docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md), "Known limits": a cut of the stage into units could drop a dependency). All three are unchanged, and so is `GE2021Fixed.expected_attempts.json` (regenerated for the reports' new digests). The GE2021 column is GE2021's rows after the same rerun (its PPM row rose by 0.064%).

**Program, 4.04 h** (2.80 h at GE2021's 10 µs reaction): every carry Toffoli is one reaction. In
GE2021's own reaction-limited model the GidneyEkera2021Fixed point is still faster than GE2021's 4.98 h:
eight runway pieces of 300 bits make an addition 599 reaction times instead of 2,123, and a 64-entry
lookup 63 lookup Toffolis instead of 1,023, over 1,414,000 lookup-additions instead of 506,616. The
estimator's choice of 5/5 windows and 1,024-bit runways minimises a skewed space-time volume,
`megaqubits^1.2 × hours / (1 − error)` (`rank_estimate`), not the time.

**PPM, 3,195.70 h, ×792.** As in GE2021 (×3,211), the PPM program writes every table bit with its
own joint measurement on the lookup's control, and every table bit is reserved as taken. The row is
about 4,100 joint measurements per table entry in both programs: 9.05·10⁷ entries (1,414,000 lookups
of 64) at 31 µs here, 5.19·10⁸ (506,616 of 1,024) at 27 µs in GE2021, a factor 4.99 where the rows
differ by 5.00. The reaction barely moves this row (32 ms): its path is the table writes. The walk
took 1,108 cpu-s at a peak footprint of 11.5 GB.

**QEC, 5.88 h, against GE2021's 26.16 h.** The same lowering at `d = 31` over the smaller lookups and
the eight runway pieces; the lowering fuses the table fanouts. Recomputed after the QEC planner fix
of 2026-10-23 (main `b74939be5`: the data base `rv_database` is keyed by its value, not bound to the
relocation base). With the 15.136 µs reaction it is 21,174,789,606,920 ns, 31 ms more than at 10 µs:
few decodes lie on the longest path. Planning and checking this stage took 1,225 cpu-s at a peak
footprint of 18.1 GB. **System, ×19.9.** The finite machine: maintenance, decoders, classical bandwidth and 36
factories (`Resource/README.md`); the VM's verdict does not use the planner.

## Success probability, row by row

`export_hierarchy --expected-attempts` (the tool behind ResourceVC's `expected_attempts.json`),
[`GE2021Fixed.expected_attempts.json`](../Reports/HierarchicalRuntime/GE2021Fixed.expected_attempts.json): the
shot count of the `.qppm` (`E[N] ≤ 1/(exp(−Λ)·b)`) at the rates of `Shot_count.GidneyEkera2021Fixed` (GE2021's laws
at `d = 31`), `b = 0.9916` (`StochasticSuccess.noiseless_at_point`), the idle locations of every
logical qubit for each row's runtime in 1 µs rounds.

| Row | Runtime | Λ | Success | Expected runs | Expected time |
|---|---:|---:|---:|---:|---:|
| Program (longest path) | 4.037 h | 0.0092 | 0.9826 | 1.0178 | 4.11 h |
| PPM (longest path) | 3,195.70 h | 69.94 | 4.17·10⁻³¹ | 2.40·10³⁰ | 7.66·10³³ h |
| QEC (longest path) | 5.882 h | 0.0098 | 0.9819 | 1.0185 | 5.99 h |
| **System (VM)** | **117.02 h = 4.876 d** | **0.0510** | **0.9423** | **1.0612** | **124.19 h = 5.175 d** |

The PPM row's idle locations over its 3,196 h path dominate its `Λ`; a row's expected time is that
row's own runtime and exposure, and the verdict of record is the System row.

Reproduce from the repository root, as for GE2021:

```text
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs both FormalRV/Audit/GidneyEkera2021Fixed/Resource/Runtime/<stage>.runtime . FormalRV/Audit/GidneyEkera2021Fixed/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs pin FormalRV/Audit/GidneyEkera2021Fixed/Resource/Runtime/<stage>.runtime . FormalRV/Audit/GidneyEkera2021Fixed/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
```
