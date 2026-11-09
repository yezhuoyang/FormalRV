# Factory rate (F26)

[Feature closure](../../../../../../docs/maintenance/FEATURE_CLOSURE_2026-11-01.md) · evaluator: `service_check` (`compiler/bin/service_check.ml`)

`Gidney2025.service` checks the paper's rate against the [strict machine](../Strict_q1054k_shares/local_q1054k.machine): six factories at 150 µs give one state per 25 µs. `ADMITTED`: 960 states in 25 ms, 996 attempts. **Cultivation's retries are inside the contract's latency, an assumption**; the factories are not compiled. The hold of a request is the existing option `factory-holds`.
