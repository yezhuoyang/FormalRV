# Native call resource checkpoint — 2026-09-17

This advances R2/R4 of `COMPLETION_PLAN.md`. The target is the actual `Rules1.Call` arm and
`Resource_frame.call`, not an independently invented compiler.

## What is checked

`NativePlanCalls.checkFile` includes all preceding coverage, reservation and measurement gates.
For every retained call it additionally checks:

- The source/target declaration and selected summary have the same parameter and family ABI.
- The five hidden numeric arguments are the caller's data offset and entry resource cursors;
  the two family arguments identify the emitted data and encoded-ancilla families.
- Each exit cursor equals entry plus the callee width after simultaneous user substitution.
  `demand_eval` proves its value for every environment. Self calls use the caller's rank-zero
  guard, exactly as `Resource_frame.call` does; the rank expression is not substituted twice.
- Ordinary summary bodies match the emitted callee root, whose entry resources are zero;
  summary widths equal that root's final cursors. A coherently falsified cheap summary and
  caller exit therefore cannot certify a more expensive callee body.
- A self call belongs to its selected owner, uses a declared decreasing edge, and carries
  the solved widths from an accepted `RecursiveResourceCheck.checkLayout` report associated
  with that root's actual final cursors. Existing recurrence proofs are reused.

`checked_cursor` extracts the numerical check from accepted call evidence; `cursor_values`
and `demand_eval` give its all-environment meaning. `hidden_values` similarly proves the
hidden-base equalities. These declarations pass `#verify_clean` with standard Lean axioms.

## Native change and regression coverage

The final recursive stub previously discarded its solved report. A checker had to retrieve
it from another call, which fails for an emitted recursive definition with no external caller.
`rules1.ml` now attaches the existing solved report directly to the final self-call interface.
The zero-width probe remains uncaptured. This fixes an evidence-export gap; it does not change
the generated QEC circuit, calling convention or computed resource widths.

`CallResources.qppm` combines distance-three extraction, three-port CCZ preparation, symbolic
rotation and a loop. The caller has nonzero resource cursors and swaps the callee's two
parameters. `UncalledRecursive.qppm` exercises the missing-report case. Both are in the native
plan regression and the fresh-example review batch.

`NativePlanCallControls` uses the real recursive preparation example. Its 14 corruptions cover
all five hidden bases, erased ordinary/recursive widths with matching cheap exits, lost physical,
logical and record cursors, wrong body/formals/rank and missing recursive evidence. They are
required to pass the preceding local gates and fail the new call gate.

The review batch includes both new sources plus RotationContext, ChoiceRecords, CoverageControl,
ReservationLoop, RecursiveLoop, RecursivePortRewrite, SharedParent, ScopedLoopParents and the
actual corpus LoopMerge/GadgetLoop examples. The saved recursive and reservation fixtures are
regenerated. `export_plan` emits one kernel decision for the strongest gate; previous exported
theorem interfaces are projections, avoiding duplicate checking.

## Remaining boundary

Acceptance is independent certification of supplied artifacts, not universal OCaml refinement.
The local cursor equations and a valid numerical recurrence do not by themselves establish
recursive source admission, termination or adequacy of the native local-cost probe. Source
operand/port and record-export resolution, scoped/addressed parent coherence, binder/allocation
freshness, and root/gadget header capacities remain separate obligations. Existing extraction
and surgery circuit proofs must still connect through those source/allocation checks. No
fault-tolerance or noise claim is introduced.

Validation logs for this checkpoint are under `compiler/_scratch/`:
`native-calls-verified.log`, `native-calls-fresh-final.log`, `native-calls-release-final.log`,
`native-calls-plan-regression-final.log` and `native-calls-surgery-regression-final.log`.
All 12 fresh plans passed, all 14 call corruptions were rejected, both native regressions
passed, and the targeted Lean build completed successfully (4065 jobs, including replay).
The release log covers the four targeted native-plan control suites and their dependencies;
it is not a claim that the full root build or entire release driver was run.
