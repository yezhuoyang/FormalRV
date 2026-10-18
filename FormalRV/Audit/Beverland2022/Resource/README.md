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
| External CCZ synthesis | All four static seven-T cores use the shared four-T Jones construction on private ancillas; the three data-coupling measurements are explicit. No new factory service or syntax is introduced |
| PSSPC frame elimination | The installed CCZ path leaves 90 static data-quarter sites in 13 bodies. The default path retains 84; the additional opaque CCZ call boundaries explain the increase. Strict compilation still refuses incomplete elimination |
| Private-ancilla rotation synthesis | The scoped path executes the existing certified word policy on a live private ancilla and reaches QEC; literal disjoint-write analysis fixes the loop-entry blocker, with formal certification of the refinement still open |
| QEC contract transport | An opt-in ordinary entry gadget carries 33 readable program clauses using existing syntax; seven rich source predicates remain outside the projection. Both allocation paths pass exact expanded-IR comparisons |
| Published inputs and machine services | Six public or derived inputs, including the exact RSA modulus and generator inverse, give 61 holds, zero failures and 256 undecidable conditions. A wrong RSA size fails two clauses. System lowering refuses the missing reaction-time input |
| Paper resource result | No admitted full System listing or resource-VM verdict |

These tests identify compiler and contract-interface work without establishing
a need for new language syntax. The missing original trace, algorithm parameters
and machine services remain evidence gaps. See [validation](Reports/Validation.md)
for reproducible checks and the distinction between executable tests and proofs.
