# Machine with the paper's premises declared (F18, F19)

[Assumed point](../README.md) · [Feature closure](../../../../../../../docs/maintenance/FEATURE_CLOSURE_2026-11-01.md) · [Premise layer](../../../../../../../docs/design/PREMISE_LAYER.md)

The [assumed machine](../assumed_us_e4.machine) with two premises declared (`spec premise.NAME`). A figure compiled with `qec_sys_staged --opt premise=NAME` is conditional on that premise; the audited figure is the one without, on this machine or the assumed one (they give the same listing).

| Premise | Paper's claim | Declared | Source of each value |
|---|---|---|---|
| `bridged_measure` | Bridged gadgets measure any Pauli product across unit, engine and port in one logical cycle (feature guide P26 F19); the paper demonstrates single-block surgery only | latency 18,000 ns | 18 code cycles of 1 µs per logical cycle at p = 10⁻⁴, the paper's Table I ([Published.json](../../Hardware/Published.json): `logical_cycle_code_cycles` 18, `code_cycle_ns_at_microsecond_point` 1000) |
| `in_block_measure` | Four seed gadgets per block, cyclically shifted, let one extraction measure any logical Pauli of the block in a cycle (P26 F18) | latency 18,000 ns | the same logical cycle |

Both declare no workspace and no services (`workspace_qubits`, `gates`, `decoders`, the three bandwidths all 0): **ours**, since the paper prices neither construction's physical gates or decoding separately; a premise with a service declared would only contend more. Neither holds more than the blocks it measures. The `source` lines cite the paper by its arXiv version and the feature guide's entries; the section numbers were not checked against the paper's text, which is not in `Library/`.

On `jonesFourT` (2 November 2026, `RESOURCE_VALIDATED --require-specs`): 22.596 ms audited; 19.952 ms with `bridged_measure` (35 executions); 4.568 ms with `in_block_measure` (37); 1.923 ms with both.
