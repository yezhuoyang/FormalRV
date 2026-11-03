# Machine with a checked magic engine (F25)

[Assumed point](../README.md) · [Feature closure](../../../../../../../docs/maintenance/FEATURE_CLOSURE_2026-11-01.md) · [Factory supply rule](../../../../../../../docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md)

The [assumed machine](../assumed_us_e4.machine) with the magic engine read under the factory supply rule (`qec_sys_staged --opt factory-supply`):

- `output_period: 18000 ns`: the engine makes one state per 18-µs cycle, its own latency (P = L), as the paper states.
- `delivery: 1000 ns`: one route to the consumer at the machine's `route_latency_ns`. **Ours**; the paper states none.
- `decoders: 170` instead of 166. Under the rule the engine runs for the whole run, so its 4 decoders are charged throughout, beside the 158 of the blocks' maintenance and the computation's. **Ours**: the paper counts no decoders (F31), and the 166 were ours too.

The board stays the paper's footprint equation at this tuple (86,031 qubits, engine included).

**Rejections.** The paper's engine rejects 2% of its attempts, and a rejection idles the unit one cycle. The VM's rule never rejects. `service_check factory` with `requests=N` (`Factory_yield.reserve`) carries a run the VM checked under the rule through the rejections: each slot keeps up to k finished states, starts k + 1 cycles before the run, and serves every take whenever at most k of its attempts are rejected; k is the smallest whose failure, an exact binomial tail, stays within the stall target. The price is k cycles of run time and k more held states.

On `jonesFourT` (2 November 2026): 22.478 ms on the stored machine, 21.901 ms on 85,973 qubits with the engine under the supply rule (`RESOURCE_VALIDATED`). Its 36 requests (4 |T⟩, 32 of our |Y+⟩) need k = 9 at a stall bound of 10⁻⁶ (1.3·10⁻⁷): +162 µs and +2,286 qubits, which the paper's 86,031-qubit footprint does not hold. At 10⁻³, k = 5 (+90 µs, +1,270 qubits); at 0.1, k = 2. With no reserve the schedule stalls with probability up to 0.53. So the footprint leaves no room for its own engine's rejections: the paper prices them at the mean (×1.02), which a sound schedule cannot.
