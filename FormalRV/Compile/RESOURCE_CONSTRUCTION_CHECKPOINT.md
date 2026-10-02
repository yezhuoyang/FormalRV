# Constructing decoder and allocation evidence together — 2026-09-19

This addresses R2/R3 composition. `NativeResourceComposition.Certificate` packages the actual
target decoder's derivation with the allocation derivation for the same decoded tree. It reuses
`TargetComposition`, `NativePlanWindows` and `ReservationTraversal`; no resource semantics or
second target interpreter is added.

The primitive constructors consume the existing native admission checks:

- Measurement reads the actual target body and constructs the complete surgery protocol
  certificate. The protocol's allocation windows follow from that certificate.
- T, Y+ and CCZ preparation read the checked allocation/delivery pair and derive its logical
  interval from the checked cursor update.
- Symbolic rotation uses the checked physical/record intervals and monotone cursor update.

Each prepends to a certified continuation, producing decoding and allocation evidence together.
Guard, range and call constructors compose these combined certificates. Range bodies remain
quantified over their actual iteration domains. The file endpoint proves acceptance of the
existing `NativeResourceAudit.certify` from the constructed body and checked header capacity.
The source/artifact coverage certificate remains a separate required input of the public
combined artifact path; this does not claim source coverage from target decoding alone.

`Examples/ResourceComposition/Constructed.lean` uses the actual native ReservationLoop body
already read by `Uniform`. It contains CCZ preparation, lattice surgery and a symbolic rotation.
Its constructor consumes only actual leaf-check results and recorded cursor/syntax seams.
There is no manually authored action tree, protocol-band calculation or local window hypothesis.
The result quantifies over all parameter and synthesis-array environments, enclosing frames,
gadget tables and call-fuel values. It proves both successful independent expansion and
automatic reservation-producer acceptance. This is the relative loop body; general relocation
into every enclosing loop/call and induction over every accepted native plan remain open.

## Release defect found

`ReviewQecExamples.ps1` passed its first native suite, then failed on the actual
`RecursivePortRewrite.qppm` input. The source declares surface distance 1; the optional-source
path in `test/recursive_replay.ml` always supplied distance 3. The compiler correctly refused
that mismatch. The harness now uses `Code.resolve` on the source's declared code, matching
the public export path. A permanent dune test includes that exact distance-1 fixture.
This repairs a release/test defect, not a production compiler miscompilation. The source and
the compiler's strict code-selection check were preserved.

The second full review passed the native suite and all four explicit recursive-source checks,
then exposed a second harness defect: `bound_walk_export` recursively attempted to compile
the historical refusal fixtures. It now uses `Corpus_manifest.positive_sources`, retaining the
manifest's exact-inventory checks and all 36 required sources across every stage. The 15
historical controls remain the responsibility of the existing corpus/refusal checks. They are
not reclassified or overwritten. A required source's failed or incomplete lowering still fails
bound export, and the diagnostic includes its path. New controls exercise successful selection,
failed positives, unregistered sources and preservation of the previous certificate on failure.

This exposes the next real release blocker: `Lookup/Lookup.qppm` is still a required positive
and is refused because recursive binding changes the implicit global capacity `ctlW + 1`.
The already checked `GlobalCapacity/LookupInputs` variant is not a replacement for this release
requirement. The complete corpus bound fixture was therefore not regenerated, and the full
release gate remains failed. Fixing this requires a safe source/capacity binding treatment;
weakening the capacity check or silently skipping the original source is not an acceptable fix.

## Validation and remaining work

- `native-composition-proof4.log`: initial generic constructors pass their clean-proof gates.
- `native-composition-example-final.log`: normal build passes, 3986 jobs, including the uniform
  construction and same-body expansion/producer theorem.
- `native-composition-final.log`: final normal build passes, 3987 jobs, including all eleven
  generic clean-proof gates, the call constructor, the public file endpoint and both actual-body
  gates. The initial development failures are superseded by this completed build.
- `m5-release-current.log`: first full review attempt, stopped on the reproduced code mismatch.
- `m5-release-replay-fixed.log`: full review rerun after the harness fix. The permanent
  distance-1 regression passes at depths 0 through 3 and three outcome streams. The full native
  suite passes; review stops at the historical-control bound-export defect described above.
- `bound-manifest-export.log`: after manifest integration, the actual full positive corpus
  remains refused at Lookup's global-capacity capture. This is failure evidence, not certification.
- `bound-manifest-controls.log`: the focused corpus/driver/bound-export controls pass.
  Final diagnostics also pass in `bound-manifest-final-controls.log` (exit 0).
- `bound-manifest-final-corpus.log`: final actual export fails with the complete original
  Lookup source path and capacity-capture diagnostic (exit 2). No positive was waived.
- `m5-qec-corpus-current.log`: the independent full 51-source QEC audit finishes. All 34
  compilable positive artifacts are byte-identical; all 15 controls retain their expected status
  and preserved outputs. Both original Lookup sources remain required positives and fail the
  global-capacity check. Overall exit is 1, not a passing release. Seven differing historical
  control artifacts are intentional and were not overwritten.
  Logs are under `compiler/_scratch`.

The example is imported by the root and included in normal and direct fresh-file review checks.
M5 remains open: generic native-plan construction must derive relocated loop and recursive-call
certificates; remaining source/service links and the complete release matrix must pass. These
constructors provide the shared induction result, not a proof of that remaining induction.
The engineering estimate stays 96%.

Follow-up: [the formal-scope repair](FORMAL_SCOPE_CHECKPOINT.md) closes the Lookup refusal
described above. All 36 required QEC sources now compile and are fresh; all 409 regenerated
symbolic bound queries pass Lean. Both original Lookup files have checked scope-normalization
certificates. `NativeScopedArtifact` now connects checked formal normalization to the complete
artifact-admission endpoint, including the original `Lookup.qppm` and its registered QEC.
The original capacity-bug reproduction also has a same-file allocation certificate and a checked
46-qubit reservation. General construction, additional loop normalization, remaining services
and the full system release matrix remain open.

The [relocated construction follow-up](RELOCATED_RESOURCE_CONSTRUCTION_CHECKPOINT.md) now
constructs the actual complete reservation-loop certificate, using shared relocated leaf
constructors and its native pitch. This supersedes the relative-body-only boundary for that
example, while preserving the remaining general nested-control/recursive-plan induction gap.
