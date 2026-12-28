# Resource audit

[Paper guide](../README.md) · [Validation](Reports/Validation.md) · [Runtime](Runtime/README.md)

The audit compiles the complete authored program for Appendix F's gate-based RSA-2048 point through every stage. The
resource VM validates the System listing at an assumed point, because the paper does not publish all inputs:
403.5 days per shot on 3,124,970 qubits, against the paper's 17 h 43 min on 8.72 million.

| Page | Content |
|---|---|
| [Inputs](Inputs/README.md) | The paper's point, the public inputs, our assumed point and the machine |
| [PSSPC](Inputs/PSSPC/README.md) | The transformation that produces the logical stage, and its limits |
| [Runtime](Runtime/README.md) | The runtime of each stage as a longest path, and the success probability row by row |
| [Reports](Reports/README.md) | Milestones, runtime reports and identities of the installed stages |

## Each stage of the program

| Stage | Finding |
|---|---|
| Source | The whole program, with recycled exponent wires, conditional feedback and scoped helper qubits, is written in the existing languages |
| Logical | Every Toffoli uses the four-T construction on private qubits. 73 Clifford quarter-rotation sites remain; the paper removes all of them |
| QEC | Distance-13 surface code, one tile per wire. Each lookup table entry is one fan-out merge |
| System | The listing at the assumed point is `RESOURCE_VALIDATED` in strict mode on the machine of the seven-audit standard. The compiler wrote it in report-only mode, so its own listing checks did not admit it |

The paper's model has 18 two-level 15-to-1 factories and packs two logical qubits into each fast-block patch after
eliminating every Clifford operation. Our program does neither packing nor full elimination, so its layout, operation
counts and duration are ours and not a reproduction of the paper's point.
