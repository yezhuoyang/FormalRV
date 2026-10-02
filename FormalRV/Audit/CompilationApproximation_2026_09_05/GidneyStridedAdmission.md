# Gidney readout compilation at symbolic strided placements

`GidneyReadoutPlacedRows.original_source` proves the saved quantum, outcome,
operation-count and compiler-error rows for the actual `mxDescending` and
`mzDescending` gadgets, from their original QParam semantic proofs. It uses
the independently parsed source and target bodies and rows already reflected
by the readout checkpoint. No additional quantum gate rule is assumed.

The earlier restriction to `base=0`, `stride=1`, `cb=W` is removed. A `Layout`
contains arbitrary natural `W`, `base`, `stride`, `cb` and a protected endpoint
`D`, together with explicit arithmetic facts:

```
0 < stride
base + stride*W <= D
cb + W <= D
forall i < W, forall j < W, base + stride*i != cb+j
```

Data and output bands may be in either order or interleave. The record band
does not need to lie above the data band. Physical capacity remains explicit:
the chosen syndrome wire is `M = D + 12*W`, with `M < dim`. The data-band
endpoint condition is a conservative allocation condition; this theorem does
not assert admission at every smaller hardware dimension allowed by the source.

## Proof interface and reuse

The caller supplies a `Layout`, physical dimension admission, and the original
source quantum and outcome theorems at its parameter valuation. The result is
one actual target execution carrying all of these facts:

- The saved quantum and probability rows, interpreted with the target definition table.
- The saved legacy measurement/frame/T bounds and zero synthesis error.
- Fresh allocation and interpreter equations for that same target command.
- Distinct physical record writes, including hidden reset records, below `M`.
- Path-sensitive read-before-write, distinct VM creations, and handle capacity.

Once those source proofs and layout are in scope, the combined proof is one
application (`true` selects MX; `false` selects MZ):

```lean
exact GidneyReadoutPlacedRows.original_source xBasis dim layout fuel arrays
  capacity_admitted source_quantum source_outcomes
```

`ClosedProductionExecution` supplies the reusable execution witness and the
source-spec/admission join. It supports arbitrary explicit public record
origins. Existing per-program execution structures and theorem signatures are
preserved. The generalized readout proof reuses the existing compiler producer,
local frame capsule, source-spec transport, input-density congruence, outcome
transport, resource fold and SSA checker.

`qppm_prepare_closed` exposes the remaining scalar conditions for client
arithmetic, including quantified stride/disjointness facts. Every goal must
still be proved. The existing `qppm_solve_closed` interface retains its
complete-discharge behavior and all existing clients remain in the cumulative
build.

## Explicit resources and index conventions

Ancillas start physically at `D`; private physical records start at `D+3*W`.
MX consumes `3*W` ancilla handles, `6*W` printed private outcomes and `9*W`
private physical records including resets. MZ consumes zero of each. Both
write `W` public outputs at `[cb,cb+W)`. The legacy saved measurement/frame
upper bounds remain `7*W` for MX and `W` for MZ; T consumption is zero.

`public_zero_origin` proves distinct logical indices in `[0,W)` by subtracting
the explicit physical offset `cb`, and proves lossless address reconstruction.
Private VM reservations start at zero. This does not rename the corpus's
printed public indices or assert that all other files satisfy that convention.

`GidneyReadoutPlacements` supplies parameterized constructors with records after
the data, records before the data, and interleaved records. `shor_release`
specializes the first to `base=registerBase+1`, `stride=3`, the layout form
used by Shor release calls. These are reusable layout facts, not claims that
the complete enclosing callers have already been verified. The old contiguous
parameter environment and `14*W` workspace are recovered exactly.

## Approximation and remaining work

The actual readout gadgets and their saved rows have zero compiler error.
The generic and placed `admitted_approximate_source` / `approximate_source`
interfaces preserve the emitted compiler-plus-continuity-times-source error.
They do not erase inherited nonzero approximation. Their continuity and
spatial obligations are explicit; automatically discharging the readout
continuity ceiling for arbitrary error-annotated source rows remains open.

This closes the readout placement restriction, including stride-three layouts.
It does not close whole-program integration for the three Shor artifacts,
the remaining Examples, corpus-wide printable SSA/capacity declarations,
or unconnected specification columns. It adds no fully verified whole Shor file.

The next caller boundary is concrete: this endpoint executes the gadget body
with a fresh private allocator. Attaching it inside a larger retained call
must carry that caller's incoming/outgoing allocation cursor and parameter
bindings through the existing structural-call rules. The present theorem
does not assume that connection or count it as proved.

The cumulative target is `GidneyStridedAdmission`; evidence is saved under
`GidneyStridedAdmissionEvidence/`.

## Validation

The cumulative build completed successfully with 4,281 jobs. All 661 tracked
declarations were accepted, including 38 added for this checkpoint, with
no missing or rejected exports. All 21 audit tests pass. All 960 manifest
inputs match both the checkout and isolated build; these include all 959
target dependencies. The closure has 939 Lean modules and 20 stamped readers.
There are no unresolved literal paths or unrecorded target inputs.

Source verification completed at `2026-09-11T00:08:19Z`; validation completed
at `2026-09-11T00:08:24Z`. The machine-readable report is
`GidneyStridedAdmissionEvidence/GidneyStridedAdmission.validation.json`.
No CLI build remains active in the isolated workspace.
