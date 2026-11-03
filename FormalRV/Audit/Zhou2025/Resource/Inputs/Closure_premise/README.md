# Machine with the one-round preparation declared as the paper's premise (F18)

[Inputs](../README.md) · [Feature closure](../../../../../../docs/maintenance/FEATURE_CLOSURE_2026-11-01.md) · [Premise layer](../../../../../../docs/design/PREMISE_LAYER.md)

The [paper machine](../paper.machine) with one premise declared, `spec premise.one_round_prep`. A figure compiled with `qec_sys_staged --opt premise=one_round_prep` is conditional on it; the audited figure is the one without.

- **The claim** (arXiv:2505.15907, `main.tex`:507–509): the |0⟩/|+⟩ input states "are prepared by initializing all constituent physical qubits in |0⟩/|+⟩ and performing a single SE round", which "was shown to be sufficient … when correlated decoding is applied". Correlated decoding at this scale is assumed, not demonstrated (F28).
- **`latency: 1004000 ns`**: the machine's `reset_ns` (1,000 ns) and one SE round of the stored machine (1,003,000 ns, the VM's `round_ns` of the listing). The round count, one, is the paper's; the round's time is **ours**, the stored machine's.
- **Workspace and services 0**: **ours**; the preparation holds the block it prepares.

The lowering replaces a fresh block's |0⟩ or |+⟩ preparation, and the re-preparation of an existing block, by the premise; ours re-encodes over d rounds. On `gLaRunwayAt` at bits = 8, d = 27 (2 November 2026, `RESOURCE_VALIDATED --require-specs`): 22,112.8 ms audited; 20,978.9 ms with the premise (4 sites, 42 executions); 386,869 qubits both.
