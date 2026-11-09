# Machine with a checked T supply (F21, F22)

[Assumed point](../README.md) · [Feature closure](../../../../../../../docs/maintenance/FEATURE_CLOSURE_2026-11-01.md) · [Factory supply rule](../../../../../../../docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md)

The [assumed machine](../assumed_ns_e4.machine) with two fields added to its T factory contract, so the VM reads it under the factory supply rule (`qec_sys_staged --opt factory-supply`):

- `output_period: 72800 ns`, the factory's own latency: each of the 18 factories makes one state per latency, the most the rule allows (P = L).
- `delivery: 400 ns`, one route from the factory to the consumer's patch at the machine's `route_latency_ns`.

Nothing else changes: 18 factories, 5,760 workspace qubits and 72.8 µs each, as the paper states (F22). Under the rule a request holds its output for the delivery and takes one factory slot for 72.8 µs; the 18 factories' qubits and services are charged for the whole run, with one latency of warm-up. The VM refuses a listing whose requests need more than 18 states in any 72.8 µs. So the paper's premise that the T supply never stalls (F21) is checked against the compiled demand, not assumed.

**What stays the paper's:** the factory's 5,760 qubits, its 72.8 µs and its output error are the paper's figures for two rounds of 15-to-1; the factory itself is not compiled (F22). The 400 ns delivery is ours.
