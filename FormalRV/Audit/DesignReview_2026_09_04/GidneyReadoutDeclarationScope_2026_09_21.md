# Gidney readout declaration scope, 2026-09-21

The older completion review for `mxDescending` and `mzDescending` accepted a
manually aligned assertion context. That does not establish the complete source
claim at `blockCtx`, whose classical origin is the declaration's `q:` width.
Both rows are reopened. Their existing channel and local Hoare proofs remain valid
and must be reused. This is a source assertion/transcription issue and a correction
to review accounting; it is not a proved paper-circuit bug.

## Z readout counterexample

Lean checks `W=1`, `base=0`, `stride=1`, `cb=1`, `dim=3`, and `x=1`.
The actual parsed call resets data wire 0 and records its value 1 on wire 1.
The declaration has quantum width 1, so its authored `c[cb,cb+W)` outcome
reads wire 2. That wire stays zero. The input is positive, has trace 1, and
satisfies the actual parsed numeric guard and quantum input assertion.
The claimed probability 1 is therefore 0 for this admitted input.

## X readout scope gap

The declaration also has `q: base + stride*W`. Its conditional postcondition
and outcome subtract the independent variable `top` from the record offsets.
The existing proof requires `c.recBase = v "top"`; the source guard only
requires `top <= cb`. For the same layout with `top=0`, `blockCtx.recBase=1`,
so this proof premise fails. The checked diagnostic proves the mismatch;
it does not yet constitute a normalized X-readout outcome counterexample.

## Reuse and repair direction

Keep the existing measured-channel proofs, parser, and record projector.
Align each source record expression with its own declaration-derived origin,
state any needed separation/equality in the source guard, and derive those
guards in actual callers. Do not set `blockCtx`'s origin to zero or present
the manually aligned local theorem as a complete declaration-context proof.
Preserve every probability bound, including the final Gidney bound `1/8`.

The independent check passed 11 clean checks with only standard Lean axioms.
The failed list and context simplification checks are retained. The diagnostic
reuses `mzDescChan` and `mzDescending_lower`; it adds no interpreter.
The freshly validated aggregate and census are unchanged by this review,
and all 1537 source inputs plus 3 metadata files were rehashed.

After the two Fourier specifications close, three existing GE adder proofs
are recognized, and these two readout specifications reopen, the current
reviewed minimum is 64/152: GE 13/36, Cain 5/64, Gidney 46/52. This is a reviewed
minimum, not a percentage of mathematical work completed. The six open
Gidney specifications are `mxDescending`, `mzDescending`, `gOnePrime`,
`gPrimes`, `gApproxModexp`, and `gidney2025`.

Evidence: `compiler/_scratch/gidney-loop3-reuse-20260921/origin-review.json`,
`ReadoutOrigins.lean`, and `origins5.log`.
