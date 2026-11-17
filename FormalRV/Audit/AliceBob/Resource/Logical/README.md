# Alice & Bob: logical resource proofs

[Back to resource findings](../README.md)

| Module | Statement |
|---|---|
| [PaperModel.lean](PaperModel.lean) | The paper's closed forms over `ℕ`, evaluated at its RSA-2048 point: 1,433 logical qubits (`logical_qubits`); 756,299,054 Toffoli gates and 2,165,507,424 `\|i⟩` states per shot (`toffoli_per_shot`, `i_states_per_shot`); 820,036,008 Toffoli gates when every phase correction is applied, 36,191 a prime where the expectation has 33,378 (`toffoli_every_correction`); 49,649 physical qubits and 24,926,790,112 cycles per shot on the repetition-cat chip at distance 15 (`rep_physical_qubits`, `rep_cycles_per_shot`); 22,593 physical qubits and 28,227,082,456 cycles per shot on the LDPC-cat chip at distances (13, 16) (`ldpc_physical_qubits`, `ldpc_cycles_per_shot`). In rational arithmetic: that shot lasts between 7.84 and 7.85 hours, the expected runtime at the paper's failure per shot is between 3.13 and 3.14 days, and the LDPC layer's expected number of logical errors per shot under the paper's fit is between 0.0098 and 0.0099 (`ldpc_hours_per_shot`, `ldpc_expected_days`, `ldpc_layer_expected_errors`). |
| [ToffoliCount.lean](ToffoliCount.lean) | The parsed program `abProgC` elaborates in the program's gadget table and prices to `abTopCost` at every parameter point (`alicebob_elab_cost`), as do the parsed calls of its five gadgets `abReduce`, `abUnreduce`, `abOnePrime`, `abPrimes` and `abApproxModexp` (`…_elab_cost`), using Gidney2025's pricing lemmas for the imported gadgets. The Toffoli fields are the rows' `define`s: `abToffReduce(D, cl) = (D − cl)(2cl − 1)`, `abToffOnePrime()`, `P·abToffOnePrime()`, `abToffApprox(P)` and, for the program, `abToffApprox(P) + toffQft(mx, gradBits) + toffQft(my, gradBits)` (`abTopCost_toff`), with `t = 7·toffoli + [3 ≤ gradBits]` and `rot = gradBits − 3` (`abTopCost_t`, `abTopCost_rot`). At the paper's point the program has 824,213,094 Toffoli gates (`alicebob_toffoli_at_point`, `alicebob_toffoli_at_paper_point`), 824,182,422 of them the oracle's (`oracle_toffoli_at_point`): the paper's rows with every correction, 820,036,008, and 183 a prime (`oracle_against_paper`). |
| [ResourceRows.lean](ResourceRows.lean) | The `resource` clauses of the six rows, read off `AliceBob.prog` and evaluated in the program's `define` table, are the fields of those ledgers (`…_R_count_parsed`), so each row's resource column holds of the elaborated call or program (`…_R_count_parsed_holds`; `toffoli`, `t`, `rot`, and for the two reductions `meas` and `clifford`), and the program's holds at the paper's point (`alicebob_row_at_paper_point`). |

`PaperModel`'s theorems are arithmetic on values the paper states: calls times durations, and
zones of a layout. They are not a count of the gates of a parsed program, of the magic states a
compiled schedule consumes, or a physical estimate.

`ToffoliCount` and `ResourceRows` count gate applications of the logical source as written, with
every phase correction taken. They are not a count of magic states consumed by a compiled
schedule, of the paper's circuit, or a physical estimate. The resource VM counts the same number
of `|CCZ⟩` requests on the listing ([Inputs/Standard](../Inputs/Standard/README.md)).
