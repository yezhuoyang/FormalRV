# Gidney2025 add-back input scope, 2026-09-21

The standard `gidneyModAddBack` assertion omitted scratch initialization and record
separation. Its existing prepared-input theorem initializes every unnamed wire to
zero and has additional geometry hypotheses. Those are sufficient for that theorem,
but the old local `assumes` did not require them for arbitrary input states.

## Certified diagnosis

The checked counterexample uses `bits = 1`, `p = 1`, `b = 0`, `cb = 9`, and
`dim = 11`. Only wire 0 starts at one. Both target wires and the flag are zero,
so the old source precondition holds; the record slots are fresh and disjoint.
The existing `MxLC_modAddBack` theorem computes the actual parsed command's output.
Its first target bit is one in every branch, while the old postcondition requires
zero. The input is positive and has trace one.

This is a missing input assumption in the audited transcription, not a new
arithmetic proof or a paper-bug finding. The old preparation theorem remains valid
in its stated scope. Evidence is the checked `Regression.lean` and `regression5.log`
under `compiler/_scratch/gidney-addback-scope-20260921`; they refer to the prior
validated source bytes, preserved in that run's `before` directory and the prior
checkpoint's frozen closure.

## Repair and proof reuse

The actual `.prog` assertion now requires `3*(bits+2) <= cb`, and explicitly
initializes the read rail, carry rail and all `bits+1` record slots to zero.
The original data/flag assumptions, result, binder and `outcomes none` remain.
No gate, classical computation, resource expression or final `1/8` target changes.

The existing `HoareModAddBackChain.sequence` already proves the required result for
arbitrary matrices supported on those input cells. The new proof in the existing
`HoareModAddBackSourceSemantic` module supplies those cells from the repaired parsed
assertion. It reuses the existing arithmetic evaluator, wire interpretation,
physical-validity proof and literal-call lowering. Its final endpoint covers every
authored value of `b` and every valid input satisfying the source assumptions.
There is no additional semantic hypothesis or prepared-spectator restriction.

The old `ModAddBackRow.gidneyModAddBack_correct` statement and docstring are preserved.
Its proof only needs to observe that the added zero writers do not change its
already fully initialized input vector. No parallel implementation proof or new
Hoare infrastructure is introduced.

## Validation status

The aggregate passed 4,942 jobs and all 6,700 expected axiom-clean
checks, with no errors, missing checks or source drift. The full-scope proof
and actual parsed-call endpoint are integrated in the existing module. The
old-source physical counterexample passed its separate archived Lean check.

A separate current-source admission check proves the repaired guard and
input assertion hold for a positive, trace-one state at bits=1, p=1, cb=9,
dim=11. The repaired input starts entirely at zero.

The fresh census scanned 32,498 theorem declarations and matched all
332 source bindings. A final fresh parser matched the top specification
and definitions. All 1,537 inputs plus 3 build metadata files
were rehashed across canonical, snapshot and frozen copies after the census.
An external additive `nexpr_canon` build target was preserved; the aggregate
was replayed successfully after refreshing the frozen build configuration.
The initial metadata mismatch and original successful build are archived.
All prior public statements and docstrings were preserved. No production
module or Hoare infrastructure was added.

The reviewed minimum is now 61 of 152 assertions: GE2021 10/36, CainXu2026
5/64, Gidney2025 46/52. This is a lower bound from individual review, not a
work-completion percentage. Exactly one whole specification was newly closed:
`gidneyModAddBack`. Evidence is in this run's `validation.json`,
`census-validation.json`, `addback-review.json`, `source-refresh-coverage.json`
and preservation reports. Lean 4.29.1 used two threads and one owned build.

Gidney2025's final outcome remains open. Its coherent arithmetic composition,
top-level table/vent equations, fixed-instance/CRT analysis and circuit event-error
bound are still separate work.

## Corrected remaining-work record

The A2 readout repair was already installed on 2026-09-18, with parsed-source
lowering, a conditional step proof and basis-parent composition. The installed
section of [the third-loop design note](GidneyThirdLoopReadouts_2026_09_16.md)
records its validation. The current `gLoop3Step` source includes the conditional
ANF vent before `powerProductRelease`; `HoareLoop3A2Bound` and
`HoareLoop3A2ParentCall` prove the corresponding parsed bindings and composition.
The retained identifier `candidate` is a `prog_env` binding of the canonical
`Gidney2025.prog`, not an uninstalled alternative source.
The September 20 remaining-work summary and memory incorrectly carried forward
the earlier "not applied" status. They are superseded here. Reuse these installed
proofs for the remaining coherent parent and reverse arithmetic composition;
do not reinstall the repair or duplicate its proofs.
