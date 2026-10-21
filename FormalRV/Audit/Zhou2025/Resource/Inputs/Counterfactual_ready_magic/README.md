# Counterfactual machine: magic states ready within a round

[Runtime attribution](../../Reports/RUNTIME_ATTRIBUTION.md) · [Inputs](../README.md)

The [paper machine](../paper.machine) with one change: `magic_state_latency_ns` and both factory
contracts' `latency` are 1,000 ns instead of 34 ms (`|CCZ>`) and 7 ms (`|T>`), so a request is served
well within one syndrome round (1,003,000 ns). It measures how much of the listing waits for factory
states, which the paper assumes are produced in advance by up to 192 factories.

| Item | Value |
|---|---|
| Recipe | the stored [Zhou2025.qec](../../../Zhou2025.qec/sources) (md5 `cd87e5abe1a7a0fcc1298f35599c8662`), `qec_sys_staged` with the options of [Validation](../../Reports/Validation.md#system-listing-and-vm-verdict), `--machine paper.machine --point ../paper.inputs`; 191 s, 3.5 GB (2026-10-20) |
| Listing | 7,281,028 bytes, md5 `ecb7cf972844f7a4aca934ada7bdd557` (not stored; the recipe regenerates it) |
| Program contract | 18,214,128 qubits, 237,508,751,446,250,120 ns = **2,748.9 d** (the listing of record: 3,769.9 d) |
| Lookup-addition (`gLaRwAtLoaded`) | 215,026,228,520 ns (294,002,397,520) |
| VM verdict | not run |

[compile.report.json](compile.report.json) is the compiler's report.
