# Machine with the 8-ms storage cadence (F30)

[Inputs](../README.md) · [Feature closure](../../../../../../docs/maintenance/FEATURE_CLOSURE_2026-11-01.md) · [The VM's idle cadence](../../../../../../docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md)

The [paper machine](../paper.machine) with one block added, `spec inputs.maintenance: resource { idle_period: 8000000 ns }`. It is the paper's own value: "we therefore assume a 10s coherence time and a QEC round for storage qubits every 8 ms" (`Library/2505.15907/src/main.tex:690`). No stored row reads this file.

With it the staged compiler prints `idle_period` on `spec maintenance`, and the resource VM counts each maintained block's storage rounds across its idle stretches at the program frame, beside its active rounds. Runtime and services do not change. The paper states no storage error, so the success model charges an idle round at its own premise `ε_idle ≥ 1.73·10⁻¹⁴` (`Semantic/Compilation/IdleCadence.lean`): at that premise the cadence cannot raise the success bound.

Check, on the program's own `gLaRunwayAt` at the small point (bits = 8, d = 27, `SYSC_C4=report`, the closure recipe), `RESOURCE_VALIDATED` with `--require-specs`:

| Recipe | Runtime | Active rounds | Storage rounds | At the active cadence |
|---|---:|---:|---:|---:|
| as stored | 7,373.4 ms | 97,174 | 106,370 | 944,854 |
| `root-inline` (the program's phases at its frame) | 7,013.3 ms | 96,031 | 100,888 | 899,967 |

80 of the point's blocks are never used. At the paper's point the program frame is one loop over the exponent windows, which is one window per block, so only a block's first and last use bound its idle time there.
