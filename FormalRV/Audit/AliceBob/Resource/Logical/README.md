# Alice & Bob: logical resource proofs

[Back to resource findings](../README.md)

| Module | Statement |
|---|---|
| [PaperModel.lean](PaperModel.lean) | The paper's closed forms over `ℕ`, evaluated at its RSA-2048 point: 1,433 logical qubits (`logical_qubits`); 756,299,054 Toffoli gates and 2,165,507,424 `\|i⟩` states per shot (`toffoli_per_shot`, `i_states_per_shot`); 49,649 physical qubits and 24,926,790,112 cycles per shot on the repetition-cat chip at distance 15 (`rep_physical_qubits`, `rep_cycles_per_shot`); 22,593 physical qubits and 28,227,082,456 cycles per shot on the LDPC-cat chip at distances (13, 16) (`ldpc_physical_qubits`, `ldpc_cycles_per_shot`). In rational arithmetic: that shot lasts between 7.84 and 7.85 hours, the expected runtime at the paper's failure per shot is between 3.13 and 3.14 days, and the LDPC layer's expected number of logical errors per shot under the paper's fit is between 0.0098 and 0.0099 (`ldpc_hours_per_shot`, `ldpc_expected_days`, `ldpc_layer_expected_errors`). |

These theorems are arithmetic on values the paper states: calls times durations, and zones of a
layout. They are not a count of the gates of a parsed program, of the magic states a compiled
schedule consumes, or a physical estimate. The Toffoli count of the authored source will be stated
here once the source is installed.
