# Canonical and draft GE source bindings

The equality between the actual draft and canonical program, and between their complete
top specification blocks, previously lived in `ZeroTableRegression.lean`. A successful
program proof would have had to import the rejected-input execution regression to reuse
those source facts. The actual draft program declaration also lived in `HoareProgram`,
which contains measurement/readout proofs rather than just source bindings.

`HoareBindings.lean` now owns the existing parsed declarations
`HoareProgram.draftProgram` and `HoareGeometry.draftTop`, preserving both public names.
It also owns `HoareProgram.draft_program_is_canonical` and
`HoareGeometry.draft_spec_is_canonical`. The old regression theorem names remain thin
aliases. No new source parse, replacement circuit, or specification is introduced.
The existing gadget-environment and definition-environment equality pins remain in the
same owner. Together these pins allow the same semantic result to expose either actual
requested source artifact without importing the zero-table execution proof.

The source import graph is acyclic after extraction (496 reachable FormalRV modules
checked). The root-owned source refresh subsequently passed, and the successful
3,949-job ordinary `HoareSourceSemantic` build uses these maintained binding pins.
Both new owner theorems retain the original reflexivity proofs and have `#verify_clean`
gates. No separate build was started by the extraction agent.
