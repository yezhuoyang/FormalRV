# Machine with a checked AutoCCZ supply (F27)

[Instance](../Instance/rsa2048.inputs) · [Feature closure](../../../../../../docs/maintenance/FEATURE_CLOSURE_2026-11-01.md) · [Factory supply rule](../../../../../../docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md)

This is the strict point's machine ([`../Strict_q1054k_shares/local_q1054k.machine`](../Strict_q1054k_shares/README.md)) read under the factory supply rule (`qec_sys_staged --opt factory-supply`). Every per-tile service is raised to carry the always-on factories, the same construction as GidneyEkera2021's `Closure_supply` (owner decision, 2 November 2026).

**The supply.** The AutoCCZ contract gains `output_period: 150000 ns`, the factory's own latency (P = L), and `delivery: 100 ns`, one route at the machine's `route_latency_ns` (ours).
- Its 6 factories are the paper's six magic state factories (main.tex l.1171), at the CCZ factory's latency: the paper's 114.7 rounds a CCZ state, rounded up to 150 rounds of 1 µs (l.1185–1189).
- Every Toffoli of the program is an `|AutoCCZ>` request (owner decision 2026-10-09, S-ACCX). The stored listing requests `|AutoCCZ>` at 4 sites, `|Y+>` at 41 and `|T>` at 1. No request goes to `factory_ccz`.
- So `factory_ccz` and `spec factory` (T and `|Y+>`, ours) keep the stored hold model.
- Under the rule every factory of a supply contract is charged for the whole run, with one latency of warm-up. The VM refuses a listing whose requests need more than 6 states in any 150 µs.

**The raised services (ours).** On the strict point's machine, the 6 always-on factories and the maintenance of the data blocks do not fit:
- With supply on both CCZ contracts, the first reservation is maintenance 365,806 + supply 112,320 = 478,126 parallel gates, against 461,136.
- With supply on `factory_autoccz` alone, the compile's second reservation is 92,400 qubits/µs of routing + 33,750, against 121,680. It is refused with `one operation demands 625 of qubit_routing_bandwidth, above the machine's 0` (issue #33).

That machine's services are our derivations, not values the paper states. Each is raised by exactly the 6 factories' whole-run load:

| Service | Strict point's machine | Here | Added: 6 × the AutoCCZ contract |
|---|---:|---:|---|
| `max_parallel_gates` | 461,136 | 528,528 | 6 × 11,232 gates |
| `decoders` | 1,550 | 1,658 | 6 × 18 |
| `classical_data_bandwidth` | 922,272 bits/µs | 1,057,056 bits/µs | 6 × 22,464 |
| `qubit_routing_bandwidth` | 121,680 qubits/µs | 155,430 qubits/µs | 6 × 5,625 |
| `ancilla_bandwidth` | 1,844,544 qubits/µs | 1,845,258 qubits/µs | 6 × ⌈1000 · 17,793 / 150,000⌉ = 6 × 119 (the factory's held qubits per latency) |

The qubit count stays 1,054,000, the strict point's, factories included; nothing else changes. A figure on this machine is the supply figure on our raised services, not the paper's machine.

| File | What it is | md5 (LF) |
|---|---|---|
| `supply_q1054k.machine` | the machine above | `774b4d3e343dc5261606566d45f96014` |

**Result (2 November 2026).** Compiler at `closure/verify-mac` a4a827721 with lane mac's round-7 patch. The input is the strict point's cold `.qec` (md5 `c14e4090`, the same file as [`../Strict_q1054k_shares/Gidney2025.qec`](../Strict_q1054k_shares/README.md)) with the strict point's System recipe plus `factory-supply`.
- The compile passes in 620 s at 5.0 GB, with a contract of 602,928,552,547,014 ns (6.978 d). The strict point without supply is 586,232,220,930,274 ns.
- The VM (`4323ff7e`, `--require-specs`, 1,885 CPU-s, 5.9 GB) refuses the listing: `ERROR CAPACITY_NOT_ADMITTED`, a peak qubit reservation of 1,153,445 against the machine's 1,054,000.
- Under the supply rule the 6 always-on AutoCCZ factories hold their workspace and finished state for the whole run (6 × 17,793 = 106,758 qubits). The strict point's 1,054,000 qubits were sized to the peak under the hold model.
- So F27 has no VM figure at the paper point on this machine. A machine with more qubits would be one more assumption, which is the owner's decision.
