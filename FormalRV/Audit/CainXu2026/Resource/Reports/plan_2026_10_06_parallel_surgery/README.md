# High-rate surgery: design study

[Cain–Xu resource findings](../../README.md) · [Design, revision 4](DESIGN_parallel_surgery.md)

This folder records the proposed explicit representation of **parallel measurements on logical qubits sharing a code block**. It is design and prototype evidence, not an admitted full-paper implementation.

## The issue in one example

Two logical operators can commute while their physical supports overlap. A schedule cannot assume that two ordinary single-operator measurement circuits may run simultaneously. A joint construction must specify the merged checks, bridge ancillas, preparation, measurement records and split/cleanup behavior.

Revision 4 scopes fault tolerance out of this experiment: it studies a one-layer construction and its resource cost without claiming a protected distance. That scope does not discharge the paper's fault-tolerant performance premise.

## Read the evidence

| Material | Role |
|---|---|
| [Design](DESIGN_parallel_surgery.md) | Current design within this study, interfaces, assumptions and decision log |
| [Revision-4 gate](phase0/GATE_rev4.md) | Criteria and obligations under the reduced scope |
| [Original phase-0 gate](phase0/GATE.md) | Historical findings before the scope changed |
| [Text-size study](phase0/X7_text_size.md) | Representation size and proposed orbit-based construction |
| [Orbit basis and whole-orbit windows](phase0/Y5_orbit_basis.md) | The covariant LP24 basis, built and verified; whole-orbit windows generated as shift families and certified |
| [Adopting the orbit basis (O6): design for approval](ADOPTION_O6.md) | Steps, lanes, gates and the decisions A1-A5 |
| [Placement chosen by the compiler (O6 step 4, revised)](PLACEMENT_O6.md) | A `placement` declaration instead of a .prog relayout; decisions P1-P3 (approved) |
| [Surgery windows, variant A](WINDOWS_A.md) | Whole-orbit windows on the dense Logical Qubit Assignment: the census and the first form of the pass |
| [Variant A with CCZ ports](WINDOWS_A_PORTS.md) | Two-body windows (star systems), the certificate at LP24 scale, R1 frame tails, window copies at the point, the CainXu M9 `.qec` (33 windows), and variant B measured |
| [Paper claims](notes/R1_paper_claims.md) | What the paper actually assumes |
| [Cited constructions](notes/R2_cited_constructions.md) | Which existing constructions meet which hypotheses |
| [LP24/compiler study](notes/R3_lp24_and_compiler.md) | Logical supports and lowering constraints |
| [Program demand model](notes/R4_program_demand.md) | Hypothetical windows and costs, not calibrated full-program runtime |

The `phase0/` scripts and saved outputs make the small experiments inspectable. Their numbers are models or prototype measurements, not VM-admitted paper results. Earlier revision-2/3 notes remain provenance; revision 4 governs the study's stated scope.

Open connections include finite-machine feasibility, the actual program's windows and frames, physical VM handling of a surgery window, and a complete semantic/resource link. Follow the paper's resource guide for installed compiler progress rather than interpreting this design folder as a completion certificate.
