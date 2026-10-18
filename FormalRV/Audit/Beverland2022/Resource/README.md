# Resource audit

The existing OCaml compiler compiles the complete authored Beverland program
through logical QPPM and ordinary distance-13 surface-code QEC. This direct route
uses no paper-specific transformation. Fresh canonical QEC is byte-identical to
the installed root stage. Direct `qec_sys_staged` compilation of the fresh
entry-contract QEC stops at machine preflight, before scheduling or point
admission: the published machine declaration lacks the reaction-time input
`react`. The coupled QPPM-to-System frontend reaches the same refusal.
[DirectCompiler.log](Reports/DirectCompiler.log) records the commands and results.

The recorded direct-pipeline checkpoint emitted 167,627 bytes of QPPM and
1,610,481 bytes of canonical QEC. Its `--entry-contract` variant was 1,621,638
bytes, retaining the 42 original source gadgets and carrying 33 readable
top-level clauses through one added entry wrapper (43 gadgets total), with 114
open layout obligations. Current PSSPC generation is reported separately below.

[Inputs](Inputs/README.md) retains the selected Appendix F point and exact primary-source
aggregate counts. [Reports/Validation.md](Reports/Validation.md) separates this direct
compilation result, paper-architecture fidelity, semantic evidence and outstanding inputs.

The selected paper model uses distance-13 surface-code patches and 18 two-level
space-efficient 15-to-1 factories. Its PSSPC construction needs global Clifford-frame
elimination and packing of the resulting general Pauli measurements into its fast data
block. The current ordinary compiler output is not that construction. Consequently its
layout, operation count, or duration must not be compared as if it reproduced the paper's
8.72-million-qubit, 17-hour-43-minute point.

Missing algorithm instance parameters and machine services remain explicit. The paper's
cost equations can be replayed separately as an aggregate model, but that would not bind
the equations to this executable source or provide a VM certificate. No such equivalence
is claimed here.

## Language and full-stack execution

The direct pipeline establishes that the complete source can reach ordinary
QEC. System execution and reproduction of the paper's architecture have separate
requirements.

| Boundary exercised by the actual source | Finding |
|---|---|
| Direct ordinary compiler | Complete source passes `progc` and `prepare_qec`; canonical QEC regenerates exactly. The entry variant adds only the contract wrapper and redirected entry call |
| Recycled exponent wires, conditional feedback and scoped helper ancillas | Compiled using the existing source and logical syntax |
| External CCZ synthesis | All four static seven-T cores use the shared four-T Jones construction on private ancillas; the three data-coupling measurements are explicit. No new factory service or syntax is introduced |
| PSSPC frame elimination | Known CCZ calls now transport signed commuting Pauli axes while retaining four-T synthesis. The complete source and QEC generation pass; residual data-quarter sites fall from the previous 90 to 84 in 13 bodies, and call boundaries fall from eight to two in recursive unary QROM. Unresolved separation and region-exit frames remain. Strict mode still refuses incomplete PSSPC elimination; this is a paper-fidelity optimization gap, not an ordinary compiler failure |
| Private-ancilla rotation synthesis | The scoped path executes the existing certified word policy on a live private ancilla and reaches QEC; literal disjoint-write analysis fixes the loop-entry blocker, with formal certification of the refinement still open |
| QEC contract transport | An opt-in ordinary entry gadget carries 33 readable program clauses using existing syntax; seven rich source predicates remain outside the projection. Both allocation paths pass exact expanded-IR comparisons |
| Published inputs and machine services | Six public or derived inputs, including the exact RSA modulus and generator inverse, give 61 holds, zero failures and 256 undecidable conditions on the current QEC. The previous checkpoint's wrong-RSA-size control failed two clauses. System lowering refuses the missing reaction-time input |
| Paper resource result | No admitted full System listing or resource-VM verdict |

These direct runs establish source-to-QEC compilation without new language syntax.
The separate transformation checks identify remaining architecture and contract work. The missing original trace, algorithm parameters
and machine services remain evidence gaps. See [validation](Reports/Validation.md)
for reproducible checks and the distinction between executable tests and proofs.
