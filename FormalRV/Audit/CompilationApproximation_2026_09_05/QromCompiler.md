# Compiler proof milestone — 2026-09-09

The actual depth-one `unaryQROMSegCoh` invocation from
`Examples/Lookup/Lookup.prog` and its saved `.qppm` now has a checked compiler
certificate and a source-specification transport theorem. Width and table data remain
symbolic. Both recursive base calls and the complete measured cleanup are included.

## Checked quantum results

`ClosedQromGenerated.conditions` in `ClosedQromQuantum.lean` discharges all generated
compilation conditions with:

```lean
qppm_solve_closed [context, parameters]
```

Its only additional arithmetic premises are `0 < W` and the explicit placement condition
`W + 4 + 500*(W+1) < dim`. The source/target compilation and scoping equations are the
independently checked equations in `ClosedQromPins`.

`ClosedQromGenerated.compiler_error` in `ClosedQromSemantics.lean` proves that the
generated compiler error is zero.
`compiled_correct` instantiates the generic compiler lowering theorem for the actual
saved target execution. `source_spec` uses `Generated.general_source` to derive the
emitted target quantum specification from a proved source specification. It assumes
no target quantum correctness theorem. The generic packet supplies the frame and
locality facts used by this transport.

The target error expression remains `compiler + continuity * source`. Thus a zero
compiler budget retains `continuity * source_error`. Source proofs, supplied and
well-formed budget expressions, input resource cleanliness, and postcondition locality
remain explicit premises. This endpoint is the quantum specification column; it does
not by itself certify the saved classical, outcome, or resource columns.

## Reusable changes

`CompilerSyntaxReduction` shares kernel reduction of circuit/index syntax and certificate
projections across obligations. It also normalizes hypotheses, including substituted
loop bounds and measured-frame guards. Arithmetic typeclass operations retain their
usual form so existing arithmetic tactics can recognize them. Every replacement must
be definitionally equal, and Lean checks the final proof terms.

The transport client keeps the already checked `generated` and `draft` definitions
locally irreducible during theorem application. This avoids expanding the certificate
again while applying the generic theorem. Their definitions remain available to the
kernel. No new axiom, admitted quantum rule, or native proposition evaluation is used.

`CompilerSyntaxRegression` checks distinct parameters, rejection of a shifted operand,
symbolic remainder bounds, and substitution in loop-bound hypotheses.

## Supporting record results

`ClosedQromRecordSSA` also proves uniqueness and capacity of the actual allocated
explicit measurement/reset records for this invocation. The checked private width is
`18*W + 117`; the public width is one. Private allocation starts at relative zero;
the public output uses the declared `cb` interface. `CircuitRecordSSA` supplies the
general transfer from namespace reservations to physical write uniqueness and bounds.

## Evidence and limits

The aggregate build completed successfully: 9,250 jobs and all 49 guarded exports
listed for this milestone accepted, with no missing or rejected exports. All 2,624
recorded private snapshot inputs still match their hashes; the aggregate dependency
closure has 1,049 inputs. The guarded semantic endpoints use only the standard Lean
axioms `propext`, `Quot.sound`, and `Classical.choice`.

The focused compiler build passed 4,051 jobs, including the three semantic endpoints
and all their `#verify_clean` checks. The repaired record build passed 4,060 jobs.
The 17 Python validation regressions passed. Focused logs are saved as
`QromCompiler.focused-success.build.log` and `QromRecords.focused-success.build.log`.
The previous aggregate evidence is preserved under `ReusableCompilation.before-qrom-compiler.*`.

**This validates the preserved source snapshot, not the subsequently edited checkout.**
Concurrent edits changed nine recorded checkout inputs during the build. Two are in
the aggregate dependency closure: `QParamSpec/Parser.lean` and
`Audit/Gidney2025/Gidney2025.prog`. The parser is also in the new milestone's
739-input dependency closure. The current-checkout validator therefore correctly
reports `success: false`; those edits have not been rechecked by this build.

`QromCompiler.snapshot-validation.json` records snapshot success separately from
current-checkout failure. `QromCompiler.validation.json` preserves the strict check,
including the differences, expected exports, and source/build hashes.
`QromCompiler.current-proof-inputs.json` records the narrower milestone source check.

This is one actual non-base invocation, at depth one and the explicit placement above.
All-depth quantum certificates, whole-program Examples/Shor coverage, automatic admission
for all saved specification rows, and corpus-wide SSA/capacity coverage remain unfinished.
