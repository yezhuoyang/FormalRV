# All-depth saved Lookup quantum specification

The actual quantum row for `unaryQROMSegCoh` in
`Examples/Lookup/Lookup.qppm` now follows from its original QParam source
quantum theorem at every recursion depth. The source and target are read
independently from the saved `.prog` and `.qppm`. This extends the earlier
depth-one saved-row result and applies the all-depth compiler certificate;
it does not reprove the Lookup algorithm.

## Accepted endpoints

`QromAllDepthSavedSpec.saved_quantum_of_source` takes the original
`Meaning.specTriple` for the actual source execution. Its conclusion is the
existing parsed `segmentTarget` quantum specification of the actual target
interpreter result. There is no assumed target semantics, cleanliness of a
state vector, postcondition locality, or guard-invisibility premise.

The remaining premises of this theorem are concrete scalar admission facts:

- The closed actual call parameters, source gadget lookup, and sufficient
  interpretation/scoping fuel (`16*d+64` and `95*d+512`).
- `QromQuantumGeometry.Geometry dataEnd D p`, including separation of the
  source data, public outcome records, and private compiler storage.
- The parsed output band's endpoint satisfies
  `pos + stride*W <= dataEnd`.
- `D <= ab`, `ab + sites d W <= mb`, `mb + slots d W <= M`, and `M < dim`.

The counts remain `sites d W = 3*W*2^d + 39*(2^d-1)` and
`slots d W = 9*W*2^d + 117*(2^d-1)`.

`QromAllDepthSavedSpec.family` discharges all compiler, geometry, and physical
capacity premises for the existing contiguous family at every natural depth
and width. Only the source quantum theorem remains. It uses dimension
`QromQuantumFamily.syndrome d W + 1`; arrays and source amplitudes remain
arbitrary. Width zero is admitted by the compiler; this does not claim the
authored algorithm requirements hold at width zero.

`QromParsedSpatial` interprets the actual source binders, including the
arbitrary amplitude family, and proves the pre/post wire bounds. Its
`parameters_pin` checks the specification context against the actual source
call parameter list. The same support proof handles contiguous and strided
bands and excludes the public measurement guards. `BandWireBounds` supplies
reusable bounds for the interpreter's range and strided-range semantics,
including empty and zero-stride bands.

The saved source quantum row has no approximation annotation. That absence
is checked from the parsed row before using the exact-source bridge. Its
target quantum row is therefore exact for this exact Clifford+T lowering.
The `quantumColumn` equivalence ignores resource/declaration fields only
because the quantum-triple interpreter does not interpret those fields.
It does not prove or remove the separate resource and width obligations.

## Reuse with approximate sources

`SpatialGuardedSpec` separates reusable wire support from explicit scalar
budget obligations. `wires_emission` proves that the specification error
transformation preserves that support. `inputs_of_spatial` derives clean
compiler inputs from wire admission, and `spatial_spec_of_lowering` combines
the source approximation theorem with a compiler capsule. It requires no
assumption that source approximation is zero.

`QromAllDepthApproxSpec.compiled` applies this interface to the same Lookup
binders and quantum assertions with an explicitly supplied inherited source
error. The new source error must itself be proved; it is not assumed to be
the error of the existing saved exact source row. `inherited_error` and
`target_error` check the resulting error fields:

```
target error = compiler error + continuity * source error
```

All input-cleanliness, wire-support, and guard-invisibility obligations are
discharged for these reannotations. The remaining `BudgetInputs` check
well-formed real nonnegative compiler/continuity expressions, a compiler
error ceiling, and the explicit continuity ceiling. In particular, the
continuity expression must dominate the packet's resource-map bound times
the reset-map factor. This milestone does not provide a closed parametric
formula for that multiplier or rewrite a saved exact `.qppm` row as an
approximate row. The existing spec transformation and its human-reviewable
obligations are reused.

## Remaining work

The concrete all-depth saved **segment gadget quantum row** is now covered.
It is not equivalent to a proof of the entire Lookup program, every Lookup
wrapper, or the Examples/Shor corpus. The remaining integration includes:

- Applying recursive packets through the actual coherent wrapper and root
  program, then through the Shor callers and their parsed specifications.
- Discharging written parametric continuity ceilings for inherited errors.
- Connecting the corpus's zero-origin printable SSA/access and capacity
  obligations with physical allocation, and proving remaining saved
  resource and outcome columns.

No additional `.qppm` file is marked fully verified by this milestone.
All-depth segment quantum assembly and its concrete saved-row support
obligations should not be reopened in the next milestone. Reuse
`QromAllDepthQuantum.stage`, `QromAllDepthSavedSpec.saved_quantum_of_source`,
and the spatial/budget split.

For caller integration, the authored program passes logical `cb = 0`, while
the already parsed operation resource proofs expose the corresponding
physical record base `ctlW + 1` (`LookupRetainedResources.program_exists`).
Reuse the frontend's existing placement convention when connecting quantum
packets; do not treat these different coordinate systems as identical.

## Verification evidence

Aggregate: `AllDepthSavedQuantum`. Evidence directory:
`AllDepthSavedQuantumEvidence/`.

- 4,222 successful aggregate build jobs.
- 470 accepted tracked declarations, including 18 new declarations.
- 21 passing Python audit tests.
- 895 matching source inputs, including 879 Lean modules and 11 stamped
  readers of external program/specification files.
- No missing/rejected declarations, source mismatches, unrecorded target
  inputs, or unresolved literal paths.

The source verification completed at `2026-09-10T20:32:18Z`. The manifest SHA
is `099b0c1351a0a5b56d63f5f5e133e0ba9e0433bb12842c66f3d8bc9c70374cbe`;
the build-log SHA is
`8f54c0583a9021b1b75fc6cffd87e765cc655ae4df29cd56d48bc5a862f4d647`.
Full validator metadata is in `AllDepthSavedQuantum.validation.json`.
No build remains active in the warm workspace
`C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`.
