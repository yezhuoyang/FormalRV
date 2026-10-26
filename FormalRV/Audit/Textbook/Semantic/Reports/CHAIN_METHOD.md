# Existing Hoare composition examples

The user removed mandatory caller use of callee assertions on 2026-09-19.
This document no longer prescribes a unique proof derivation. A completed source
specification may use a sound existing proof from the actual lowered body or
compose established assertions using the existing Hoare logic. Do not duplicate
or rewrite a valid proof merely to change its intermediate citations.

The existing `ChainAdder`, `ChainCondAdd`, `ChainModMulConst`, `ChainModMulInPlace`,
`ChainModMulMCP`, `ChainShor` and `ChainOutcomes` modules remain useful worked proofs.
Their mathematics is retained. The former citation-checking modules and script
are deleted; `#verify_clean` continues to reject unproved axioms.

For a composition proof, establish each applied precondition, use the appropriate
sequence or loop rule, and prove any required state handoff. Alternatively, reuse
the actual command's established semantic action and derive the parsed assertion.
Both paths must cover the source's complete input scope and logical outcomes.
A conditional theorem remains intermediate until its additional correctness
assumptions are supplied. An assumed final outcome is not a proved outcome.

Source assertions, definitions and command lowering must correspond to the same
current parsed source. Source-aware builds remain necessary after `.prog` edits.
See [the shared proof interface](../../../../QParamSpec/Hoare/README.md) for existing rules
and proof owners. No second Hoare calculus or replacement interpreter is introduced.
