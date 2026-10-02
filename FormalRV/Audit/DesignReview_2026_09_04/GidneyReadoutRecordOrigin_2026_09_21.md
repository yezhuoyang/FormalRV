# Gidney Fourier record origin, 2026-09-21

**Subsequent scope review:** the Fourier repairs below remain proved, but
the later readout declaration review reopened `mxDescending` and `mzDescending`.
The current minimum is 64/152 (Gidney 46/52), with six Gidney specifications
open. The smaller open list and intermediate totals below are historical.
See [the correction](GidneyReadoutDeclarationScope_2026_09_21.md).

**Fourier assertion repair validated, 2026-09-21:** the parsed stage and
full measurement assertions now name the physical record positions at their
declared origin. Their complete logical proofs reuse the existing channel
proofs. No circuit body or success bound changed, and no proof framework was
added. The aggregate passed 4,942 jobs and 6,707 clean checks; fresh
bindings, census and frozen-input hashes matched. The reviewed minimum is
63/152, including Gidney2025 48/52. The final Gidney outcome remains open.
Detailed evidence is recorded below.

The standalone `gQftStage` outcome does not describe its actual recorded wire
when interpreted in the standard `blockCtx` from the declaration. This is an
audited assertion/declaration addressing mismatch, not a new quantum-channel
defect or a refutation of the paper's final outcome.

## Checked counterexample

Use `dim = 5`, `top = 2`, `base = k = 0`, `mb = 2`, and binder `r = 1`.
The actual parsed literal call applies H to wire 0 and records the result on
wire 2. Its source input is the minus state on wire 0 with fresh record wire 2;
the other wires in the witness are zero. The input is positive and trace one,
and the authored `requires` and quantum input assertion both hold.
The record is already at or beyond the declared quantum width, so adding
record separation alone cannot repair this example.

The existing `HoareQftStageContract.stage_channel_pure` proves that the output
has wires 0 and 2 set to one. The declaration is `q: top`, so the framework's
`blockCtx` sets the assertion record origin to 2. Consequently the authored
`Pr[c[mb,mb+1) = r] = 1` reads wire 4. The actual probability there is zero.
The diagnostic binds this result to the actual parsed call through the existing
`stage_lower` theorem; it does not replace the interpreter or channel proof.

Evidence in `compiler/_scratch/gidney-addback-scope-20260921`:
`QftRecordDiagnostic.lean`, `qft-diagnostic5.log`, and its zero exit record.
All six checks pass with only standard Lean axioms. Earlier unsuccessful probe
logs remain diagnostic history; they are not accepted evidence.
The earlier passing fourth probe used a record below `top`; its source is
preserved in `QftRecordDiagnostic-before-after-top.lean`. The fifth probe above
establishes the stronger, separated-record example.

## Scope and repair direction

The existing local semantic proof explicitly sets record origin zero and is
valid in that context. It must be reused. It does not establish the standalone
outcome under the declaration-derived origin. This is the previously recorded
context question, now resolved by an actual parsed-program counterexample.

The source already uses declaration-relative record offsets elsewhere, for
example `mxDescending` and `gidneyModAddBackRec`. A repair should follow that
existing convention and prove the source-context correspondence explicitly.
Reuse `RecordPlacement.relative_range_wires` from the existing
`FormalRV/QParamSpec/Hoare/RecordRelativePlacement.lean` module.
For this stage, offset `mb-top` requires record separation `top <= mb`; the
parent already places its records after `top`. The exact parent-to-stage guard
proof passed Lean for every stage, including the first. `gQftMeasure` has the analogous
outcome expression and already states `top <= cb`; its repair should reuse
the maintained measurement proof. No Fourier source or proof is changed by
this diagnostic, and neither row is newly counted complete.

Do not change `blockCtx` to ignore the declared record origin, duplicate the
Fourier channel proof, or change the authored probability-one bound. The main
Gidney `1/8` outcome remains open independently of this standalone-row defect.

## Isolated repair checks

The candidate source changes only the two outcome bands and the stage's missing
`top <= mb` placement precondition. It changes no circuit body or success bound.
Production sources remain frozen for the separate add-back aggregate validation.

The candidate stage proof passed all eight axiom checks, including its semantic
assertion, actual parsed-call binding, and declaration-context correspondence.
It reuses the original channel and physical-state proofs without modification;
the offset calculation uses the existing `RecordPlacement.relative_range_wires`.
Evidence is `compiler/_scratch/gidney-fourier-origin-20260921/Stage.lean`,
`stage1.log`, and its zero exit record. These are candidate checks, not an
integrated checkpoint or additional completed-specification count.

The parent guard supplies the proposed stage guard for every `u < w`:
the wire and record fit, differ, and the record lies at or beyond `top`.
This uses the maintained `geo_of_requires` theorem and the parent's existing
`top <= cb` clause. Evidence is `stage-admission2.log` in the same scratch folder,
checking `QftStageAdmission.all_stages` from the add-back run's scratch file.
The earlier admission probe failed because an imported object was temporarily
absent during the aggregate rebuild; it supplied no negative mathematical result.

The full measurement candidate also passed its semantic and actual parsed-call
proofs (`Measure.lean`, `measure1.log`). Its only additional placement premise is
derived from the existing `top <= cb` source guard. The stage now also has a
checked endpoint explicitly instantiated at `blockCtx`, reusing its original
parsed-call proof.

The original separated-record counterexample becomes a positive regression:
at `dim=5, top=2, mb=2, base=k=0, r=1`, the repaired guard still admits the
same positive, trace-one input and the repaired outcome holds. All six regression
checks and all nine candidate stage checks pass in `stage-regression2.log`.
The first regression probe had two local elaboration errors and is not evidence.
Neither isolated candidate is installed or counted complete yet.

The measurement endpoint is also explicitly instantiated at `blockCtx` and passes
all eighteen checks in `measure2.log`. The candidate proof files and accepted logs
are hashed in `candidate-validation.json`. The preservation review checks the
five necessary source-adapter statement changes, preserves all prior docstrings
and independent mathematical statements, and enforces the 100-character limit
on new Lean lines. The guarded installer is prepared but has not been run.
The fifth change updates the existing deterministic-record shape pin in
`OutcomesChain`; its top-level event and probability proofs are unchanged.

The existing `HoareQftAdmission.callCtx` candidate preserves its parent's record
origin when binding the local formals. Both declarations use `q: top`, and none
of those formals changes `top`. This removes the former zero-origin override.
Both existing caller-precondition proofs pass unchanged, together with the
record-origin preservation fact (`call-admission2.log`, three clean checks).
An earlier attempt recomputed the origin with noncomputable `toN` and failed
code generation; the simpler inherited-origin version preserves computability.
The prepared patch now covers the source plus five existing Lean modules.

## Integrated validation

The source and five existing Lean modules are installed.
The aggregate passed 4,942 jobs, 6,707 axiom-clean checks and a fresh census
of 32,506 theorem declarations with 332 source bindings.
All 1,537 source inputs and 3 metadata files were rehashed
across canonical, snapshot and frozen copies. Every source reader was freshly
built. The older isolated-check sections above record their then-pending state.

The original stage counterexample remains an archived diagnosis; the repaired
source admits that same input and proves the intended probability-one outcome.
The existing channel mathematics is preserved. Exactly two whole logical
specifications are newly reviewed complete: `gQftStage` and `gQftMeasure`.
The current reviewed minimum is 63/152 (Gidney2025 48/52). The four remaining
Gidney specifications are `gOnePrime`, `gPrimes`, `gApproxModexp`, and
`gidney2025`; the authored final success bound remains `1/8` and is open.

Evidence: `compiler/_scratch/gidney-fourier-origin-20260921/validation.json`,
`census-validation.json`, `fourier-review.json`, and preservation reports.
