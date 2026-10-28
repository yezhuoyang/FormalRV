# Gidney2025Fixed: layer runtimes as longest paths

[Resource findings](../README.md) · [Gidney2025's layer runtimes](../../../Gidney2025/Resource/Runtime/README.md)

The same files as Gidney2025's: `<stage>.services` (the layer's primitive durations, each with its
source; the program and PPM layers) and `<stage>.runtime` (the stage, its inputs, the written bound, the timed macros). The
services are Gidney2025's re-priced at `d = 27`: a Toffoli or a joint measurement in `d = 27 µs`; a
CCZ-type state in `6d = 162 µs`, the paper's 150 rounds at `d = 25` being six lattice-surgery periods
of `d` rounds; and the reaction scaled from the paper's 10 µs at `d = 25` with the syndrome volume of
a `d`-round window, `10 µs·(27/25)³ = 12.598 µs` (the machine's decode, [Inputs](../Inputs/README.md)),
so a rotation's T step is `27 + 1 + 12.598 = 40.598 µs`. The 1 µs cycle is unchanged. The PPM and
QEC services are written in 1-ns ticks; the QEC stage has its own file, `Gidney2025Fixed.qec.services`. The stages read the point
of record's inputs (`../Inputs/Gidney2025Fixed.inputs`, Ekerå–Håstad `s = 1`, 50,064 primes) and its
specialization (`../Inputs/spec.args`). `HierarchicalRuntime.lean` pins the services, the bounds and
the ratios between rows. `DistanceLaw.lean` proves that these services charge the machine's decode
and factory times, and that every machine of the study prices them by the distance law from
Gidney2025's machine at `d = 25` ([Inputs](../Inputs/README.md#the-machine)).

| Stage | Bound (ns) | Hours | Report | Gidney2025 |
|---|---:|---:|---|---:|
| `.prog` | 60,519,016,971,000 | 16.81 | [`Gidney2025Fixed.prog.json`](../Reports/HierarchicalRuntime/Gidney2025Fixed.prog.json) | 3.74 h |
| `.qppm` | 646,727,248,271,642 | 179.65 | [`Gidney2025Fixed.qppm.json`](../Reports/HierarchicalRuntime/Gidney2025Fixed.qppm.json) | 41.05 h |
| `.qec` | 737,579,721,344,906 | 204.88 | [`Gidney2025Fixed.qec.json`](../Reports/HierarchicalRuntime/Gidney2025Fixed.qec.json) | 45.85 h |
| System `D_sys` | 2,826,285,906,761,919 | 785.08 | [`Gidney2025Fixed.system.json`](../Reports/HierarchicalRuntime/Gidney2025Fixed.system.json) (VM, `--require-specs`) | 168.40 h |

**Program, 16.81 h, ×4.49 Gidney2025's.** The same program at `s = 1`: 506 windows of the exponent
instead of 214 and 50,064 primes instead of 21,696, each Toffoli 27 µs instead of 25. **PPM, ×10.69**
over the program (Gidney2025: ×10.97): the PPM program's lookups, fanouts and measurement-based
uncomputation in joint measurements. **QEC, ×1.14** (Gidney2025: ×1.12): the lowering fuses the
fanouts into merges. **System, ×3.83** (Gidney2025: ×3.67): the finite machine, its 12 factories,
decoders and classical bandwidth ([Resource findings](../README.md)). The three walks took 1, 79 and
18 cpu-s, at most 2.6 GB. Against the 10 µs reaction and 150 µs factories, the scaled times add
1.2% to the PPM row, 5.2% to the QEC row and 2.3% to the System row; the program row prices a
Toffoli as one lattice-surgery period, which the reaction fits in.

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
| PPM (longest path) | 179.65 h | 0.4551 | 0.5627 | 1.7772 | 319.27 h |
| QEC (longest path) | 204.88 h | 0.0378 | 0.8541 | 1.1709 | 239.89 h |
| **System (VM)** | **785.08 h = 32.71 d** | **0.1290** | **0.7797** | **1.2826** | **1,006.94 h = 41.96 d** |

The PPM row also charges its fresh PPM qubits for their lifetimes. The System row is the Lean
theorem's (`Semantic/Compilation/StochasticSuccess.success_at_point`: `Λ ≤ 0.129`, success
`≥ 0.7796`), and the verdict of record.

Reproduce from the repository root:

```text
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs both FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/<stage>.runtime . FormalRV/Audit/Gidney2025Fixed/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs pin FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/<stage>.runtime . FormalRV/Audit/Gidney2025Fixed/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --expected-attempts . FormalRV/Audit/Gidney2025Fixed/Resource/Reports/HierarchicalRuntime/Gidney2025Fixed.expected_attempts.json FormalRV/Audit/Gidney2025Fixed/Resource/Runtime/Gidney2025Fixed
```
