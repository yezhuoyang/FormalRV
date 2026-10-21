# Counterfactual machine: magic states ready within a round

[Runtime attribution](../../Reports/RUNTIME_ATTRIBUTION.md) · [Inputs](../README.md)

The [paper machine](../paper.machine) with one change: `magic_state_latency_ns` and the three factory
contracts' `latency` are 1,000 ns instead of 34 ms (`|CCZ>`, `|AutoCCZ>`) and 7 ms (`|T>`), so a request is served
well within one syndrome round (1,003,000 ns). It measures how much of the listing waits for factory
states, which the paper assumes are produced in advance by up to 192 factories.

| Item | Value |
|---|---|
| Recipe | the stored [Zhou2025.qec](../../../Zhou2025.qec/sources) (md5 `8ab177b8b0545e45c797ad6b4179650a`, each Toffoli through one `|AutoCCZ>`), `qec_sys_staged` with the options of [Validation](../../Reports/Validation.md#system-listing-and-vm-verdict), `--machine paper.machine --point ../paper.inputs`; 209 s, 3.3 GB (2026-10-21) |
| Listing | 6,475,390 bytes, md5 `43a3d9b0ea598dcfb7aebd260cfa1be0` (not stored; the recipe regenerates it) |
| Program contract | 19,959,960 qubits, 289,921,072,191,227,400 ns = **3,355.6 d** (the listing of record: 4,376.5 d) |
| Lookup-addition (`gLaRwAtLoaded`) | 261,111,344,776 ns (340,087,652,776) |
| VM verdict | not run |

[compile.report.json](compile.report.json) is the compiler's report.
