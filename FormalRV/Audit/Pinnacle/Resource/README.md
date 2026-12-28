# Resource audit

[Paper guide](../README.md) · [Validation](Reports/Validation.md) · [Runtime](Runtime/README.md)

The audit compiles the complete authored serial program through every stage. The resource VM validates the System
listing at an assumed point, because the paper gives search ranges and rounded budgets but no optimizing tuple:
3.69 years per useful sample on 83,596 qubits.

| Page | Content |
|---|---|
| [Inputs](Inputs/README.md) | The code catalog, our assumed point and machine, the assignment of wires to code families |
| [Hardware](Inputs/Hardware/README.md) | What the paper states about its hardware, and what it leaves open |
| [QEC](QEC/README.md) | The sparse measurement gadgets and their checks |
| [System](System/README.md) | The System listing, and the parts of the architecture it does not model |
| [Runtime](Runtime/README.md) | The runtime of each stage as a longest path, and the success probability row by row |
| [Author model](Reports/AuthorModel.md) | The paper's equations evaluated separately, with their discrepancies |
| [Validation](Reports/Validation.md) | Milestones, results at the assumed point and open work |

## Each stage of the program

| Stage | Finding |
|---|---|
| Source | Serial arithmetic, compact measured lookup and phase corrections are written in the existing languages |
| Logical | Every Toffoli is the four-T Jones helper with its own ancilla and records, as the paper counts it |
| QEC | GB254 blocks in separate memory, processing and ancilla families. Measurements of one logical qubit use the paper's sparse gadgets; joint measurements are serial merges |
| System | The listing at the assumed point is `RESOURCE_VALIDATED` in strict mode on the machine of the seven-audit standard. The compiler's own listing checks were not run on it, so the compiler has not admitted it |

The paper's equations are a separate matter: at a 1 µs code cycle their replay finds a serial point of 93,600 qubits and
28.71 days for physical error 10⁻³, and one of 52,659 qubits and 15.29 days for 10⁻⁴. These agree with the paper's
rounded one-month entries of 94,000 and 53,000 qubits. They are results of the equations, not schedules.
