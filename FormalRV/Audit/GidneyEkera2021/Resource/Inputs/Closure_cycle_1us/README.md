# Machine with a 1-µs syndrome round (F16)

[Inputs](../RuntimeGap/execution.inputs) · [Feature closure](../../../../../../docs/maintenance/FEATURE_CLOSURE_2026-11-01.md)

The [stored machine](../../../GE2021.sysprog/GE2021.machine) with two changes. **Both are assumptions**: the paper states the 1-µs cycle, not the gate times that reach it.

| Field | Stored | Here | Why |
|---|---|---|---|
| `measure_ns` | 550 | 475 | the round goes from 1,075 ns to 1,000 ns |
| `classical_data_bandwidth` | 17,873,856 | 26,810,784 | ×1.5: the compiler rates 728 outcomes per measurement at 3 × 728 bits/µs for 475 ns, 2 × 728 for 550 ns, so the same schedule needs this much more |

The bandwidth rise comes from how a rate rounds, not from anything the paper states. A merge round without its 100-ns route is the existing option `local-rounds`.

Check on `cuccaroUMA` alone under a one-call program: 437,180 ns on the stored machine, 426,530 ns here, both `RESOURCE_VALIDATED`. No whole-program result.
