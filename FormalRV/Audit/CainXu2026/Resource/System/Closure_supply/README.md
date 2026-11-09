# Cain–Xu machine with a CCZ factory supply (feature closure, CX26 F20)

[Cain–Xu resource folder](../../README.md)

`CainXu2026.machine` is the committed machine `../Full/CainXu2026.machine` with one change: the `factory_ccz` contract also declares `output_period: 240000000 ns` and `delivery: 1000 ns`, which the resource VM reads as a factory supply (`docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md`). No stored row reads this file. Compile with `qec_sys_staged --opt factory-supply`.

| Value | Source | Status |
|---|---|---|
| 1,160 slots (`factories: 1160`) | the paper's batch, P = 1,160 (time-efficient point) | as the committed machine |
| `output_period` = `latency` = 240 ms | the paper's 240-cycle batch at a 1 ms cycle | the paper's figure; the rule needs P ≥ L |
| `delivery` 1,000 ns | the committed machine's `magic_state_latency_ns` | ours; the paper states no delivery time |
| 15,834 output and 46 workspace qubits per state | the committed `factory_ccz` contract | ours, not the paper's; the supply carries 1,160 × 15,880 qubits for the whole run |

## What the supply rule does not price

The paper's factory starts a new batch only once the previous one is fully consumed ("As soon as the produced CCZ states are fully consumed, another batch is produced", Appendix F.1). The VM's supply rule is a free-running slot per state, which is at least as capable as the paper's factory, so a figure under this machine can be lower than the paper's own factory allows. The difference is at most one batch latency per batch after the first: the faithful runtime is at most the reported runtime plus ⌊(R − 1) / 1,160⌋ × 240 ms, where R is the listing's CCZ request count (`magic |CCZ>` in the VM's opcode counts). The bound is proved in `FormalRV/Resource/Runtime/FactorySupply.lean` (`consumed_batch_ready`, `pause_active`) and computed by `compiler/_build/default/bin/service_check.exe batch --machine CainXu2026.machine MODEL`, with `runtime_ns` and `requests` from the verdict. Quote figures with that bound added; it is not the VM's verdict.
