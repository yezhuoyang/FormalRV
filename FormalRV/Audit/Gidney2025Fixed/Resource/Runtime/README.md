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
| `.prog` | 63,952,387,947,000 | 17.76 | [`Gidney2025Fixed.prog.json`](../Reports/HierarchicalRuntime/Gidney2025Fixed.prog.json) | 3.99 h |
| `.qppm` | 656,370,563,526,246 | 182.33 | [`Gidney2025Fixed.qppm.json`](../Reports/HierarchicalRuntime/Gidney2025Fixed.qppm.json) | 40.72 h |
| `.qec` | 761,003,615,162,258 | 211.39 | [`Gidney2025Fixed.qec.json`](../Reports/HierarchicalRuntime/Gidney2025Fixed.qec.json) | 46.84 h |
| System `D_sys` | 2,826,285,906,761,919 | 785.08 | [`Gidney2025Fixed.system.json`](../Reports/HierarchicalRuntime/Gidney2025Fixed.system.json) (VM, `--require-specs`) | 162.84 h |

**Program, 17.76 h, ×4.45 Gidney2025's.** The same program at `s = 1`: 506 windows of the exponent
instead of 214 and 50,064 primes instead of 20,980, each Toffoli 27 µs instead of 25. **PPM, ×10.26**
over the program (Gidney2025: ×10.21): the PPM program's lookups, fanouts and measurement-based
uncomputation in joint measurements. **QEC, ×1.16** (Gidney2025: ×1.15): the lowering fuses the
fanouts into merges. **System, ×3.71** (Gidney2025: ×3.46): the finite machine, its 12 factories,
decoders and classical bandwidth ([Resource findings](../README.md)). The three walks took 10, 271 and
81 cpu-s, at most 3 GB, with the planner of 17 November 2026 (regenerated on 2 December 2026 by
`export_hierarchy` of 66e31ef6f; before the planner fix the rows were 16.81 h, 179.65 h and 204.88 h, so
the fix added 5.67%, 1.49% and 3.18%; the System row is a VM verdict and does not use the planner).
Against the 10 µs reaction and 150 µs factories, the scaled times added (with the planner before the
fix) 1.2% to the PPM row, 5.2% to the QEC row and 2.3% to the System row; the program row prices a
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
| Program (longest path) | 17.76 h | 0.0084 | 0.8796 | 1.1369 | 20.20 h |
| PPM (longest path) | 182.33 h | 0.4281 | 0.5781 | 1.7297 | 315.37 h |
| QEC (longest path) | 211.39 h | 0.0388 | 0.8532 | 1.1721 | 247.76 h |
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
