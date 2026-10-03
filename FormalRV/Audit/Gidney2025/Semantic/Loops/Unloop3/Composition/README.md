# Gidney2025: Loops/Unloop3/Composition

<!-- gidney-addback-mixed-20260926 -->
September 26: the checked add-back extension handles mixed readout labels,
reusing shared polarization, mixture and label-admission proofs. The actual
lookup/subtraction/readout/add-back sequence is composed, including both record sums.
Enclosing parent input admission and the whole reverse-step assertion remain open.
Validation: aggregate build, source bindings and fresh census passed. No new whole specification is counted.
<!-- /gidney-addback-mixed-20260926 -->

<!-- gidney-mixed-input-20260925 -->
September 26: the actual two copies, lookup, subtraction and first readout
compose through parsed assertions on the mixed state. Seven new helpers
reuse existing Hoare rules; three proofs were generalized in place. Four
additional lookup-locality bypass/dependent declarations were removed.
Parent admission and the final >=1/8 outcome remain open.
Validation: aggregate source validation and fresh implementation census passed. See the current gap map for scope.
<!-- /gidney-mixed-input-20260925 -->

September 25 continuation: the actual mixed subtraction/readout handoff and
supported-matrix subtraction consumer reuse parsed assertions and shared proofs.
The 21 new helper theorems pass 59 focused checks. Review removed 100 callee-body
bypasses and dependent claims, with no authored specification removed. Whole
parent composition and the final at-least-1/8 outcome remain open. Last verified
Gidney lower bound:19/52; new whole specifications claimed:0.

Current aggregate validation is blocked by another paper's source changes and
build errors. The component build includes every changed Lean module and excludes
two untouched modules with those failing external dependencies. See the latest
semantic gap map for exact scope, evidence and pending census; do not infer a
whole-paper result from the older entries below.

September 25: the current aggregate and fresh census pass, with
6684 accepted clean gates and 332 matching parsed-spec bindings.
The readout-admission lemma `mx_subtracted_family` is installed in the existing
reverse-step module. It handles the coherent representative; composition on the
actual marginal output is still open. Thirty-three reviewed bypassing/dependent
declarations were removed. Nineteen existing primitive specifications were
manually reviewed and revalidated; this is a lower bound, with zero new whole
specifications closed. Gidney2025's final 1/8 outcome and the exact global count remain open;
see the latest gap map for scope and evidence.

The reverse suffix now composes both products, both phase loops and
both releases through parsed assertions in `products_vents_releases_family`.
Both product-word release inputs are derived, and the data labels are restored.
`mx_table_family` reuses the existing graph-readout assertion and proves that the
retained address determines the measured word. Focused checks pass; actual incoming
state admission, complete reverse/parent proofs, aggregate validation and final
outcome remain open. See the latest gap-map entry before using older counts.

Encapsulated phase repair, 2026-09-24: the reverse product calls and both
phase-correction loops now compose through parsed pre/postconditions in
`HoareUnloop3StepCells.products_vents_family`. The fourth-loop proof reuses the
same shared phase and loop facts. Archived-cache checks passed; current aggregate
validation, the fresh census and the final outcome remain open.

[Back to semantic index](../../../README.md)

File placement identifies the subject; it does not assert that every obligation is closed.

The September 24 cleanup removed reviewed phase/release assertion bypasses and
dependent whole-step claims. `HoareUnloop3StepCells.products_family` now composes
the two product calls through their parsed pre/postconditions. Its separate Lean
check passed; aggregate validation and the rest of the reverse composition remain open.

- [HoareUnloop3HalfCells](HoareUnloop3HalfCells.lean)
- [HoareUnloop3HalfLowering](HoareUnloop3HalfLowering.lean)
- [HoareUnloop3RoundCells](HoareUnloop3RoundCells.lean)
- [HoareUnloop3RoundLowering](HoareUnloop3RoundLowering.lean)
- [HoareUnloop3RoundsCells](HoareUnloop3RoundsCells.lean)
- [HoareUnloop3RoundsLowering](HoareUnloop3RoundsLowering.lean)
- [HoareUnloop3StepCells](HoareUnloop3StepCells.lean)
- [HoareUnloop3StepLowering](HoareUnloop3StepLowering.lean)
- [HoareUnloop3StepRow](HoareUnloop3StepRow.lean)
- [HoareUnloop3StrictFamily](HoareUnloop3StrictFamily.lean)
- [HoareUnloop3StrictPairs](HoareUnloop3StrictPairs.lean)
- [HoareUnloop3StrictReadout](HoareUnloop3StrictReadout.lean)
- [HoareUnloop3StrictSuffix](HoareUnloop3StrictSuffix.lean)
- [HoareUnloop3StrictWhole](HoareUnloop3StrictWhole.lean)
- [HoareUnloop3TopCells](HoareUnloop3TopCells.lean)
- [HoareUnloop3TopLowering](HoareUnloop3TopLowering.lean)
