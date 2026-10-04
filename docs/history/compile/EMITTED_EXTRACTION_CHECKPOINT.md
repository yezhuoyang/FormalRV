# Final addressed extraction checkpoint — 2026-09-17

The native compiler counts scoped parents while planning a measurement and later relocates
the emitted operands through loops. A scoped count alone does not prove the extraction
workspace is correct after relocation: distinct scope tags could hide equal final addresses.

`EmittedExtraction` now checks the final target syntax directly. For every extraction in the
program and every gadget body, the checker requires explicit parent operands and workspace,
the selected code's round count, the operand count, ordered bands, and the exact equation

```
syndrome record width = physical check-ancilla width
                     = distinct addressed parent blocks × code.d × code.stabs.length
```

`parent_count`, `width_sound`, `site_exact`, `file_extract`, and `file_site` prove these
claims for every parameter environment. Loops and gadget calls remain structured. Different
logical operands on one physical parent are counted once. Distinct LogicalAncilla origins
must have provably different final addresses. Common native relocation prefixes are cancelled
before index normalization, using the existing proved cancellation and residual operations.
Without that ordering, the conservative checker incorrectly rejected the valid nested example.
This was a checker limitation, not an OCaml allocation counterexample.

The exporter requires `emitted_extraction_checked`, combines it with source parsing, exact
selected-code identity, target rendering, and existing finite-plan checks in
`NativePlanArtifact.ExtractionCertificate`, and binds the result to the current source and
QEC files in `extraction_files_checked`. `ExtractionCertificate.extraction_code` connects
each checked site to the exact source-selected signed stabilizer code. The previous
certificate types and theorem interfaces remain available to existing clients.

## Validation

The saved `Examples/EmittedExtraction/Nested` artifact is exported from the actual
`compiler/test/fixtures/translation/NestedPortBounds.qppm` T/Y+/CCZ source. Its parent-count
theorem gives three distinct parents for arbitrary `i,j`; Steane extraction therefore requires
54 syndrome bits and 54 physical check ancillas. `Audit.lean` also rejects eight deliberate
mutations: missing parents, missing workspace, short workspace, reversed workspace, short
records, wrong rounds, wrong operand count, and colliding scope addresses. These mutations
are tests, not historical compiler outputs.

The review script regenerates and compares the saved proof/QEC pair and directly rechecks
external-file freshness. This work also fixed a reproducible script bug: a command passed
multiple `.lean` files to Lean, which rejects them with “Expected exactly one file name”.
Each proof now gets its own invocation. No remaining multiple-file proof invocation was
found in that script, and its PowerShell syntax is checked.

Native scoped-parent regressions pass, including 2,340 relocation cases. The lowering-plan
suite passes its ten fixture families and recursive/guarded-state controls. Eighteen fresh
native artifacts pass all 486 clean checks in `compiler/_scratch/extraction/All.lean`; the log is
`compiler/_scratch/emitted-extraction-all.log`. The saved example and mutation proofs are
checked in `compiler/_scratch/emitted-extraction-audit.log`. The final targeted build, including
the generic explicit-site theorem, passes in `compiler/_scratch/emitted-extraction-final-build.log`.

## Boundary and next work

This closes the final extraction parent-count/width equation at the accepted artifact
boundary. It does not prove whole-execution peak allocation, simultaneous interval disjointness,
or call/recursive summary composition. It also does not certify a separately generated system
file's extraction circuit merely from these widths; the existing circuit/protocol proofs and
remaining source-linked implementation/profile obligations must still be composed.

The remaining queue is unchanged in scope: general resource composition, remaining
implementation/profile links, and the complete release matrix. Algorithm semantics at QPPM,
noisy fault tolerance, and geometry remain outside the agreed resource-verification task.
