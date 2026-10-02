# D2: local QEC protocols and resources

**Closed 2026-09-19.** All five protocol families and the listed rejection categories pass.

The public `CheckQecPlan.ps1` workflow now derives `local_contracts_checked` from its
`data_files_checked` artifact. `NativeLocalContracts.ofChecks` joins the existing independent
passes; it accepts no additional exporter-supplied protocol proof. The ordinary, formal-renamed
and loop-renamed artifact types use the same theorem. D3 remains responsible for composing
these local demands through loops, calls and recursion into a family resource bound.

## Fixed inventory and conclusions

| Family | Contract obtained from the accepted artifact |
| --- | --- |
| Measurement merge/split | Every ordinary or guarded measurement reads as the checked eight-instruction `SurgeryEmission` protocol. Its certificate binds the helper allocation and explicit `prepare |+>`, merge declaration, check helpers, extraction, both decoders and split operands. `cursor_bounds` reserves one helper, `2*d` merge-check ancillas/records and the exact parent extraction demand (or its conservative envelope). |
| T, Y+, CCZ | Coverage requires allocation followed by the exact species delivery: one T request, explicit Y+ preparation, or one CCZ request. Reservation and port checks bind the same output band and ordered source ports. `preparation_demand` gives widths 1, 1 and 3 for every environment. Each output occupies a full encoded block; conversion to physical qubits uses the selected code's `n`. |
| Symbolic rotation | Coverage retains the signed angle, exponent and magic count; operand checks retain the axis. The rotation check binds both explicit workspace/record bands and their cursor advances. Allocation checks prove ordered containment; the final file gate requires code-derived rounds. Rotation implementation remains an opaque service contract with those explicit demands. |
| Frames | Ordinary and conditional frame operands and record selectors are checked. The `frame` theorem proves all four local resource cursors unchanged. This is a frame instruction, not an assertion that a downstream implementation has no routing or service cost. |
| Syndrome extraction | Every extraction in the actual emitted file has explicit parents and workspace. `extraction_demand` proves both widths equal `distinct addressed parents * code.d * code.stabs.length`, uniformly in parameter/table environments. The selected code preserves every signed check and support. The surrounding measurement certificate matches decoder rounds, register and band to the produced records. |

`Contract.protocols` binds these conclusions to the same source-selected signed code, native
plan nodes and actual target object. The artifact's renderer/freshness proofs bind that object
to the QEC file. There is no replacement output AST or handwritten child contract input.
Merged types retain the canonical-product specification: distinct parent blocks, one helper,
and the rank-dependent logical dimension; no surface geometry or claimed merged distance is
introduced. Code identity is not a proof of the supplied code's distance or an independent
rank/encoding certificate.

The QEC extraction instruction is an abstract circuit request for the selected signed rows.
Existing `SignedExtraction` proofs and actual-circuit controls check signed/non-CSS primitive
implementations; an arbitrary separately emitted system file needs its own system certificate.
Private factory/decoder workspace, timing, fidelity and fault tolerance are outside this QEC
gate. The existing `Factory_decl.admit_request` and extraction/decoder interfaces remain the
downstream dimension boundary. Their costs must not be inferred from QEC output widths alone.

## Compiler bug found and repaired

A source-declared code named `merged1` produced both the base declaration and
`merged1 = canonical_product base=merged1 factors=1`. This made the merged type ambiguous.
The historical output is retained in
`compiler/test/fixtures/translation/MergedTypeCollisionBefore.qec`.

`Code.merged_type_name` now owns naming for both `Local_plan.measurement_protocol` and
`Rules1`'s declaration generation. It avoids the selected base name, including case variants;
normal outputs retain their existing names. Placement consumes the name from the immutable
protocol. The native regression covers `merged1`, `Merged1` and `merged1_surgery`.

The independent `CodeSelection.mergedCheck` now rejects duplicate type names, a merged name
equal to the base code, a different base, and zero factors. Measurement checking additionally
requires the exact operand arity. `merged_unique` exposes the checked declaration invariant.
The previous selected-code identity test demonstrably accepted the collision.

## Reproducible acceptance checks

- `Examples/LocalProtocols/Collision` and `LP2` are actual compiler exports, registered for
  regeneration and checking in `ReviewQecExamples.ps1`. They exercise all five families and
  all three preparation species. The focused inputs live under `compiler/test/fixtures`,
  preserving the fixed 51-source release manifest.
- `LocalProtocols/Audit` derives the public contract for both outputs and the existing Steane
  nested output. Negative checks cover ambiguous/wrong merged types, signed checks, supports,
  magic species, preparation basis and a coherently shortened CCZ output band.
- Existing `NativePlanMeasurementControls` tests shortened helper/check/outcome/syndrome bands,
  missing or overlapping extraction workspace, undeclared merged types and rotation demand.
  `EmittedExtraction/Audit` tests eight final-site errors, including scope aliasing.
- Existing `SignedExtraction/Controls` checks actual signed/non-CSS circuits, including missing
  preparation, sign, controlled axis, measurement or decoder, and truncated rounds.
- Native `code_selection`, `measurement_manifest`, `lowering_plan` and `surgery_semantics`
  cover the repair and the Surface/Steane/multiple-logical/non-CSS protocol paths.

The targeted Lean audit passed (4,114 build jobs), including all 14 new clean-proof checks.
The final local-contract module also passed with the preparation and extraction demand
theorems. The public command certifies the repaired collision program with an 11-qubit QEC
reservation and the loop-renamed source with `n=3, qecLoop0=7`. Both obtain
`local_contracts_checked` automatically. The public non-CSS `ArtifactGeneralCode` command
also passes. Native `service_ports` passes its shared bit/qubit
width and malformed decoder/allocation controls. Both saved local artifacts regenerate
identically; the manifest remains 51 QEC sources and 27 ordinary system inputs.

Local validation logs: `compiler/_scratch/d2-audit.log`, `d2-local-contracts.log`,
`d2-native-final.log`, `d2-service-ports.log`, `d2-public-collision.log`, and
`d2-public-scoped.log`, and `d2-public-general.log`. The public command's build log contains
the final demand-theorem checks. `d2-code-selection.log` records the case-insensitive naming test.

This is the fixed D2 gate. It does not add a new milestone or certify global composition.
