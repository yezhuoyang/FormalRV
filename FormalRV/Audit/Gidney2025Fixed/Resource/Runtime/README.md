# Gidney2025Fixed: layer runtimes as longest paths

[Resource findings](../README.md) · [Gidney2025's layer runtimes](../../../Gidney2025/Resource/Runtime/README.md)

The same files as Gidney2025's: `<stage>.services` (the layer's primitive durations, each with its
source; the program and PPM layers) and `<stage>.runtime` (the stage, its inputs, the written bound, the timed macros). The
services are Gidney2025's re-priced at `d = 27`: a Toffoli or a joint measurement in `d = 27 µs`, a
rotation's T step in `27 + 1 + 10 = 38 µs`; the reaction (10 µs), the 1 µs cycle and the factories'
150 µs (contracts that do not depend on the data distance) are unchanged. The QEC stage reads
Gidney2025's own QEC services file, which prices rounds, not distances. The stages read the point
of record's inputs (`../Inputs/Gidney2025Fixed.inputs`, Ekerå–Håstad `s = 1`, 50,064 primes) and its
specialization (`../Inputs/spec.args`). `HierarchicalRuntime.lean` pins the services, the bounds and
the ratios between rows.

| Stage | Bound (ns) | Hours | Report | Gidney2025 |
|---|---:|---:|---|---:|
| `.prog` | 60,519,016,971,000 | 16.81 | [`Gidney2025Fixed.prog.json`](../Reports/HierarchicalRuntime/Gidney2025Fixed.prog.json) | 3.74 h |
| `.qppm` | 639,156,551,882,000 | 177.54 | [`Gidney2025Fixed.qppm.json`](../Reports/HierarchicalRuntime/Gidney2025Fixed.qppm.json) | 41.05 h |
| `.qec` | 701,164,313,189,000 | 194.77 | [`Gidney2025Fixed.qec.json`](../Reports/HierarchicalRuntime/Gidney2025Fixed.qec.json) | 45.85 h |
| System `D_sys` | 2,763,825,129,468,018 | 767.73 | [`Gidney2025Fixed.system.json`](../Reports/HierarchicalRuntime/Gidney2025Fixed.system.json) (VM, `--require-specs`) | 168.40 h |

**Program, 16.81 h, ×4.49 Gidney2025's.** The same program at `s = 1`: 506 windows of the exponent
instead of 214 and 50,064 primes instead of 21,696, each Toffoli 27 µs instead of 25. **PPM, ×10.56**
over the program (Gidney2025: ×10.97): the PPM program's lookups, fanouts and measurement-based
uncomputation in joint measurements. **QEC, ×1.10** (Gidney2025: ×1.12): the lowering fuses the
fanouts into merges. **System, ×3.94** (Gidney2025: ×3.67): the finite machine, its 12 factories,
decoders and classical bandwidth ([Resource findings](../README.md)). The three walks took 1, 88 and
25 cpu-s, at most 2.6 GB.

## Success probability, row by row

`export_hierarchy --expected-attempts` (the tool behind ResourceVC's `expected_attempts.json`),
[`Gidney2025Fixed.expected_attempts.json`](../Reports/HierarchicalRuntime/Gidney2025Fixed.expected_attempts.json):
the shot count of the `.qppm` (`E[N] ≤ 1/(exp(−Λ)·b)`) at the rates of `Shot_count.gidney2025fixed`
(Gidney2025's at `d = 27` and inner `d = 13`, `Semantic/Compilation/StochasticSuccess.lean`),
`b = 0.887 − 2·10⁻⁹·32` (`Semantic/Validation/PointSuccess.rec_margin_point`), the idle locations of the
program's 424 hot and 16 cold blocks for each row's runtime in 1 µs rounds.

| Row | Runtime | Λ | Success | Expected runs | Expected time |
|---|---:|---:|---:|---:|---:|
| Program (longest path) | 16.81 h | 0.0083 | 0.8797 | 1.1368 | 19.11 h |
| PPM (longest path) | 177.54 h | 0.4521 | 0.5644 | 1.7718 | 314.57 h |
| QEC (longest path) | 194.77 h | 0.0362 | 0.8554 | 1.1690 | 227.68 h |
| **System (VM)** | **767.73 h = 31.99 d** | **0.1263** | **0.7818** | **1.2791** | **982.01 h = 40.92 d** |

The PPM row also charges its fresh PPM qubits for their lifetimes. The System row is the Lean
theorem's (`Semantic/Compilation/StochasticSuccess.success_at_point`: `Λ ≤ 0.1263`, success
`≥ 0.7817`), and the verdict of record.

Reproduce from the repository root:

```text
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs both FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/<stage>.runtime . FormalRV/Audit/Gidney2025Fixed/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs pin FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/<stage>.runtime . FormalRV/Audit/Gidney2025Fixed/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --expected-attempts . FormalRV/Audit/Gidney2025Fixed/Resource/Reports/HierarchicalRuntime/Gidney2025Fixed.expected_attempts.json FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/Gidney2025Fixed
```
