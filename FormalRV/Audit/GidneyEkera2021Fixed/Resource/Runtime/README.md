# GidneyEkera2021Fixed: layer runtimes as longest paths

[Resource findings](../README.md) · [GE2021's layer runtimes](../../../GidneyEkera2021/Resource/Runtime/README.md)

The same files as GE2021's: `<stage>.services` (the layer's primitive durations, each with its
source) and `<stage>.runtime` (the stage, its inputs, the written bound, the timed macros). The
services are GE2021's re-priced at `d = 31`: a double-access lookup Toffoli in `d/2 = 15.5 µs`, a
joint measurement in `d = 31` cycles, a factory cycle of `5d = 155 µs`; the reaction (10 µs) and the
1 µs cycle are unchanged. The stages read the point of record's inputs
(`../Inputs/GE2021Fixed.inputs`).

| Stage | Bound (ns) | Hours | Report | GE2021 |
|---|---:|---:|---|---:|
| `.prog` | 10,069,152,040,000 | 2.797 | [`GE2021Fixed.prog.json`](../Reports/HierarchicalRuntime/GE2021Fixed.prog.json) | 4.982 h |
| `.qppm` | 11,504,525,379,025,000 | 3,195.701 | [`GE2021Fixed.qppm.json`](../Reports/HierarchicalRuntime/GE2021Fixed.qppm.json) | 15,990.1 h |
| `.qec` | 21,174,758,303,000 | 5.882 | [`GE2021Fixed.qec.json`](../Reports/HierarchicalRuntime/GE2021Fixed.qec.json) | 26.161 h |
| System `D_sys` | 411,062,122,561,245 | 114.184 | [`GE2021Fixed.system.json`](../Reports/HierarchicalRuntime/GE2021Fixed.system.json) (VM, `--require-specs`) | 341.635 h |

**Program, 2.80 h.** In GE2021's own reaction-limited model the GidneyEkera2021Fixed point is faster than GE2021's:
eight runway pieces of 300 bits make an addition 599 reaction times instead of 2,123, and a 64-entry
lookup 63 lookup Toffolis instead of 1,023, over 1,414,000 lookup-additions instead of 506,616. The
estimator's choice of 5/5 windows and 1,024-bit runways minimises a skewed space-time volume,
`megaqubits^1.2 × hours / (1 − error)` (`rank_estimate`), not the time.

**PPM, 3,195.70 h, ×1,143.** As in GE2021 (×3,209), the PPM program writes every table bit with its
own joint measurement on the lookup's control, and every table bit is reserved as taken. The row is
about 4,100 joint measurements per table entry in both programs: 9.05·10⁷ entries (1,414,000 lookups
of 64) at 31 µs here, 5.19·10⁸ (506,616 of 1,024) at 27 µs in GE2021, a factor 4.99 where the rows
differ by 5.00. The walk took 1,642 cpu-s at a peak footprint of 11.1 GB.

**QEC, 5.88 h, against GE2021's 26.16 h.** The same lowering at `d = 31` over the smaller lookups and
the eight runway pieces; the lowering fuses the table fanouts. Recomputed after the QEC planner fix
of 2026-10-23 (main `b74939be5`: the data base `rv_database` is keyed by its value, not bound to the
relocation base) by a binary built at `068e0e081`: the same 21,174,758,303,000 ns, with a
byte-identical certificate. Planning this stage takes 14.9 GB of memory at its peak (375 cpu-s); the
check then reuses the saved plan. **System, ×19.4.** The finite machine: maintenance, decoders, classical bandwidth and 36
factories (`Resource/README.md`); the VM's verdict does not use the planner.

## Success probability, row by row

`export_hierarchy --expected-attempts` (the tool behind ResourceVC's `expected_attempts.json`),
[`GE2021Fixed.expected_attempts.json`](../Reports/HierarchicalRuntime/GE2021Fixed.expected_attempts.json): the
shot count of the `.qppm` (`E[N] ≤ 1/(exp(−Λ)·b)`) at the rates of `Shot_count.GidneyEkera2021Fixed` (GE2021's laws
at `d = 31`), `b = 0.9916` (`StochasticSuccess.noiseless_at_point`), the idle locations of every
logical qubit for each row's runtime in 1 µs rounds.

| Row | Runtime | Λ | Success | Expected runs | Expected time |
|---|---:|---:|---:|---:|---:|
| Program (longest path) | 2.797 h | 0.0087 | 0.9830 | 1.0173 | 2.85 h |
| PPM (longest path) | 3,195.70 h | 69.94 | 4.17·10⁻³¹ | 2.40·10³⁰ | 7.66·10³³ h |
| QEC (longest path) | 5.882 h | 0.0098 | 0.9819 | 1.0185 | 5.99 h |
| **System (VM)** | **114.18 h = 4.758 d** | **0.0499** | **0.9433** | **1.0601** | **121.05 h = 5.044 d** |

The PPM row's idle locations over its 3,196 h path dominate its `Λ`; a row's expected time is that
row's own runtime and exposure, and the verdict of record is the System row.

Reproduce from the repository root, as for GE2021:

```text
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs both FormalRV/Audit/GidneyEkera2021Fixed/Resource/Runtime/<stage>.runtime . FormalRV/Audit/GidneyEkera2021Fixed/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs pin FormalRV/Audit/GidneyEkera2021Fixed/Resource/Runtime/<stage>.runtime . FormalRV/Audit/GidneyEkera2021Fixed/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
```
