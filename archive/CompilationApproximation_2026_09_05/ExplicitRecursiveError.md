# Explicit recursive approximation transport

The Lookup compiler now derives a written parametric continuity ceiling at
every recursion depth. The new whole-program endpoint consumes the proved
original source quantum specification with its inherited approximation
annotation. It concludes the generated target quantum specification without
asking the client to prove a resource-map Lipschitz bound or `BudgetInputs`.

For depth `d` and width `W`, write

```
N = 3*W*2^d + 39*(2^d-1)
R = 3*N
L = 576^N * 2^(1+R)
target error = L * source error
```

Lookup's Clifford+T lowering has compiler error zero. The inherited source
error is retained, including nonzero expressions. The general existing
emission rule remains `compiler error + continuity * source error`.
The bound is deliberately conservative and is not claimed to be tight.
The reset factor bounds a comparison witness used by the proof; it does not
insert resets into the emitted executable. The proof does not assume that
reset channels contract the full-register operator norm.

## Reusable calculation

`ProductionContinuity` and `DraftContinuity` reuse the existing primitive
resource bounds and draft admission conditions. Sequence adds exponents,
a measured conditional adds one, and a parametric loop multiplies the
per-iteration exponent by its trip count. Normalization, target association,
and allocation adaptation preserve the established bound.

`QromDraftContinuity` applies those rules to the existing Lookup producers:
front exponent 12, middle exponent 3, suffix exponent 17, and leaf-loop
exponent `3*W`. The suffix includes the measured conditional correction.
`QromBoundedPackets` attaches the inequalities to the actual packets.

`QromQuantitativeContract` retains an extra scalar conclusion about the
constructed resource map. `QromQuantitativeStep` is the shared recursive
quantum assembly. Its legacy predecessor now delegates to it; the quantum
assembly is not maintained twice. `QromQuantitativeAllDepth.actual` uses the
same target induction and proves `B <= 576^N`. `LookupBoundedPackets` carries
that result through the actual coherent wrapper and root frame. Existing
`QromAllDepthQuantum` and `LookupCallerPackets` signatures are preserved as
wrappers over the stronger results.

## Source theorem to written target row

`LookupContinuityExpression` defines the actual QParamSpecPPM expression and
proves its value, input resolution, reality, nonnegativity, and reset ceiling.
`LookupExplicitBudget` discharges its obligations under the original source
binders and amplitude family.

`LookupExplicitApproximation.from_source` takes the original `.prog` root's
approximate quantum theorem, together with scalar geometry and capacity
admission. `family` supplies all compiler admission for the established
contiguous layout and every natural `d,W`; only the source theorem remains.
Neither endpoint requires a target semantic theorem or a supplied continuity
witness. Supporting zero iterations does not assert that the authored
algorithm's positive-size requirements hold at zero.

`EmitLookupExplicitError.lean` uses the existing checked spec emitter to
produce the separate `LookupExplicitError.qppm`, assuming an inherited
source allowance of `1/8`. Its root postcondition explicitly contains
`L*(1/8)`. `LookupExplicitArtifact` independently reads that saved file,
checks its executable and complete gadget library against the original,
pins its parsed row and definitions, proves the nonzero error expression,
and applies the whole-program theorem to that saved quantum row.

The original `Examples/Lookup/Lookup.qppm` retains its exact source/target
postcondition. The separate example demonstrates nonzero inherited-error
transport; it does not claim a realized discrepancy of `1/8` or newly certify
the resource, SSA, access, or capacity declarations of the printed file.

## Remaining scope

This closes the explicit recursive continuity and whole-program inherited
quantum-error transport gap for Lookup. Whole-program integration for other
Examples and the three Shor artifacts, corpus-wide printable SSA/access and
capacity admission, and remaining non-quantum specification columns are
still open. No additional `.qppm` file is counted as fully verified across
all columns.

Aggregate: `ExplicitRecursiveError`. Validation evidence is stored in
`ExplicitRecursiveErrorEvidence/`; the progress file records the final
verified build, export count, and dependency snapshot.

Verified 2026-09-10 at 21:35 UTC: 4,257 build jobs, 561 accepted tracked
exports (57 new), 21 passing audit tests, and 934 matching dependency inputs
(915 Lean modules, 16 stamped external-input readers). No missing/rejected
exports, mismatches, unresolved paths, or unrecorded target inputs.

Manifest SHA-256:
`d507040334d8bb7f8cddd1653854c86f7dfc54e210c2028fe405e0187c40febf`.
Build-log SHA-256:
`0dd0cd33ffb307f9a1152ca6c0cb7dbaa27a7644f6a0d89fc2058d438605aec8`.
