# Measurement planning before placement — 2026-09-17

`Local_plan.measurement_protocol` now computes an immutable, opaque measurement plan from the
admitted code and resolved operands, without allocation bases, a block name or a destination
record. Its resource projection is available before placement. `Rules1.lower_measp` uses this
pass and then `place_measurement`; the former combined constructor has been removed.

The plan owns the code-derived round count, exact scoped-parent extraction width, conservative
reservation, outcome width and original target. Placement cannot replace the code or operands.
It advances all four counters through `Resource_frame.advance`, using the plan's resource
projection. Loops and calls share this advancement operation. Emission uses the same plan for
preparation, merge, extraction,
both decodes and split. Exact extraction demand is not enlarged to the reservation envelope.

Historical note: D5 removed the unused `MeasurementManifest.lean` construction wrapper.
The native pass and its regression remain; the release endpoint consumes
`NativePlanMeasurements` directly through `NativeLocalContracts`.

At this checkpoint, `MeasurementManifest.lean` reused `SurgeryEmission.emit` and the existing
`NativePlanMeasurements.Certificate`. It proves that a manifest constructs that certificate,
that placement advances each resource by its manifest amount, and that exact extraction demand
fits in either the exact reservation or the operand envelope. Clean checks admit only standard
Lean axioms. This does not prove arbitrary OCaml execution: the existing independent native-plan
checker validates actual exported bodies and their cursor arithmetic.

## Validation

- `measurement_manifest` checks four code layouts (surface, Steane, [[4,2,2]], and a code with
  no stabilizer checks), concrete and symbolic parent aliases, different allocation scopes,
  two independent placement bases, all protocol instructions, and final-round result selection.
- All six native suites passed: the new manifest regression and the existing lowering-plan,
  surgery-semantics, call-summary, source-pass and recursive-stub suites.
- Fresh native plans are exported for actual `LoopMerge` and `GadgetLoop` Examples and
  the `CallResources`, `SharedParent`, `ScopedLoopParents` and non-CSS `ArtifactGeneralCode`
  fixtures. The generated checks cover source/root association, operands, records, ports,
  allocation, headers, reservations, measurement protocols and retained calls. All 90 generated
  clean theorem checks passed, as did the three generic manifest declarations.
- CallResources and GadgetLoop Lean/QEC exports are byte-identical to the preceding validated
  checkpoint. The existing review script already regenerates the corpus/alias/scope plans;
  its build and clean-check lists now also include the manifest theorem.

Logs: `compiler/_scratch/measurement-manifest-{lean,artifacts,advance-native,freshness}.log`.
Fresh combined artifact proof: `compiler/_scratch/ManifestValidation.lean`.

## Remaining boundaries

This extracts measurement planning, not the entire structured protocol pass. Preparation and
rotation planning retain their existing implementations. Loop and recursive summaries still use
R1 sizing probes; they do not yet consume a complete allocation-independent program manifest.
General scoped-to-addressed parent preservation, whole-program resource composition and the
parser/serializer trust boundary remain separate obligations. No new compiler defect is claimed
for this refactor; the benefit is removal of an allocation dependency and reuse of existing proofs.
The overall estimate stays at 88%, with the uncertainty stated in the completion plan.
