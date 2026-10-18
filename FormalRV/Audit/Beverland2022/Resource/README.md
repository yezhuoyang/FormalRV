# Resource audit

[Inputs](Inputs/README.md) retains the selected Appendix F point and exact primary-source
aggregate counts. [Reports/Validation.md](Reports/Validation.md) distinguishes compiler
generation, semantic checks, the observed system-lowering refusal, and outstanding work.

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

The executable audit currently distinguishes these boundaries. Successful
logical expression alone does not establish full-stack support.

| Boundary exercised by the actual source | Finding |
|---|---|
| Recycled exponent wires, conditional feedback and scoped helper ancillas | Expressed in the existing source and logical syntax |
| PSSPC frame elimination | Shared Clifford reduction and scoped separation facts reduce the remainder from 90 to 84 static data-quarter sites in 13 bodies; strict compilation still refuses incomplete elimination |
| Private-ancilla rotation synthesis | The scoped path executes the existing certified word policy on a live private ancilla and reaches QEC; literal disjoint-write analysis fixes the loop-entry blocker, with formal certification of the refinement still open |
| QEC contract transport | An opt-in ordinary entry gadget carries 33 readable program clauses using existing syntax; seven rich source predicates remain outside the projection. Both allocation paths pass exact expanded-IR comparisons |
| Published inputs and machine services | The four disclosed scalar inputs give 55 holds, zero failures and 262 undecidable conditions. A wrong RSA size is rejected. System lowering refuses the missing reaction-time input |
| Paper resource result | No admitted full System listing or resource-VM verdict |

These tests identify compiler and contract-interface work without establishing
a need for new language syntax. The missing original trace, algorithm parameters
and machine services remain evidence gaps. See [validation](Reports/Validation.md)
for reproducible checks and the distinction between executable tests and proofs.
