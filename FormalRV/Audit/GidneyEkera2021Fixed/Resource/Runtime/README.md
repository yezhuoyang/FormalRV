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
| `.qppm` | not run | | | 15,990.1 h |
| `.qec` | 21,174,758,303,000 | 5.882 | [`GE2021Fixed.qec.json`](../Reports/HierarchicalRuntime/GE2021Fixed.qec.json) | 26.161 h |
| System `D_sys` | 411,062,122,561,245 | 114.184 | [`GE2021Fixed.system.json`](../Reports/HierarchicalRuntime/GE2021Fixed.system.json) (VM, `--require-specs`) | 341.635 h |

**Program, 2.80 h.** In GE2021's own reaction-limited model the GidneyEkera2021Fixed point is faster than GE2021's:
eight runway pieces of 300 bits make an addition 599 reaction times instead of 2,123, and a 64-entry
lookup 63 lookup Toffolis instead of 1,023, over 1,414,000 lookup-additions instead of 506,616. The
estimator's choice of 5/5 windows and 1,024-bit runways minimises a skewed space-time volume,
`megaqubits^1.2 × hours / (1 − error)` (`rank_estimate`), not the time.

**QEC, 5.88 h, against GE2021's 26.16 h.** The same lowering at `d = 31` over the smaller lookups and
the eight runway pieces. **System, ×19.4.** The finite machine: maintenance, decoders, classical
bandwidth and 36 factories (`Resource/README.md`). The PPM row is not run: GE2021's PPM program
writes every table bit with its own joint measurement on the lookup's control, which no lowering
keeps, and it takes the longest walk.

## Success probability, row by row

`export_hierarchy --expected-attempts` (the tool behind ResourceVC's `expected_attempts.json`),
[`GE2021Fixed.expected_attempts.json`](../Reports/HierarchicalRuntime/GE2021Fixed.expected_attempts.json): the
shot count of the `.qppm` (`E[N] ≤ 1/(exp(−Λ)·b)`) at the rates of `Shot_count.GidneyEkera2021Fixed` (GE2021's laws
at `d = 31`), `b = 0.9916` (`StochasticSuccess.noiseless_at_point`), the idle locations of every
logical qubit for each row's runtime in 1 µs rounds.

| Row | Runtime | Λ | Success | Expected runs | Expected time |
|---|---:|---:|---:|---:|---:|
| Program (longest path) | 2.797 h | 0.0087 | 0.9830 | 1.0173 | 2.85 h |
| QEC (longest path) | 5.882 h | 0.0098 | 0.9819 | 1.0185 | 5.99 h |
| **System (VM)** | **114.18 h = 4.758 d** | **0.0499** | **0.9433** | **1.0601** | **121.05 h = 5.044 d** |

Reproduce from the repository root, as for GE2021:

```text
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs both FormalRV/Audit/GidneyEkera2021Fixed/Resource/Runtime/<stage>.runtime . FormalRV/Audit/GidneyEkera2021Fixed/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs pin FormalRV/Audit/GidneyEkera2021Fixed/Resource/Runtime/<stage>.runtime . FormalRV/Audit/GidneyEkera2021Fixed/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
```
