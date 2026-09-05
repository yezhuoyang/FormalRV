# FormalRV design review — 2026-09-04

Status: architectural review completed; the subsequent Hoare-interface refactor and authorized
source corrections are recorded in [Implementation.md](Implementation.md). Review measurements
describe the working tree at review time, including its existing uncommitted changes.

HEAD at completion: `ab44c79e8a649221f8a6125a87601cd715ece68e`; this hash does **not** identify
the extensively modified working tree. Validation completed on 2026-09-04, America/Los_Angeles.

The question is whether a human can identify and trust the intended claim, and whether an agent can
extend the system without redefining its meaning or reproving the same facts.

## Review files

- [Architecture.md](Architecture.md): start here; overall critique, prioritized findings, target design and migration sequence.
- [Compiler.md](Compiler.md): OCaml frontend, transformations, emitters, and correspondence with Lean.
- [ProofArchitecture.md](ProofArchitecture.md): semantic and specification interfaces, composition, and reuse.
- [ExamplesAndClaims.md](ExamplesAndClaims.md): worked examples and the path to end-to-end Shor/resource claims.
- [Inventory.json](Inventory.json): reproducible source/import/build-entry measurements.
- [Validation.md](Validation.md): checks actually performed and their limits.
- [Implementation.md](Implementation.md): initial changes, source corrections, proved chains, and open endpoints.
- [HoareExpansion.md](HoareExpansion.md): ten additional gadget contracts, legacy removals, and proof-scope review.
- [HoareExpansionValidation.json](HoareExpansionValidation.json): follow-up build, checks, and selected input hashes.
- [TableContracts.md](TableContracts.md): lookup-table stride correction and missing arithmetic/phase contracts.
- [ArtifactPropagation.md](ArtifactPropagation.md): checked PPM propagation and downstream reader failures.
- [GidneyHoareImplementation.md](GidneyHoareImplementation.md): exact loop invariant and legacy endpoint reuse.
- [HoareIndependentReview.md](HoareIndependentReview.md): review of the new interfaces, fixes, and remaining limits.
- [HoareValidation.json](HoareValidation.json): successful fresh build, check counts, and selected input hashes.

Findings distinguish confirmed behavior from architectural risk, known limitations, and migration
residue. A source reference is evidence about the current implementation; an old audit comment is
not, by itself, evidence that a defect remains. Counts and reachability do not establish proof
soundness or semantic relevance. A successful axiom check does not establish satisfiable hypotheses
or correspondence with a source file on disk.
