# Gidney saved-record proof reuse after the expression refactor

The already checked record-order extension is now appended to two existing modules:
`QParamSpec.Hoare.RecordOrderSelection` and `HoareLoop3ParentCoherent`.
There are no new production modules, alternative interpreters or Hoare frameworks.
Every previous proof body, public statement and docstring in those modules is preserved.
No `.prog` source, input requirement or success bound changed.

## What the extension establishes

`reorderReading` uses the existing `BasisRail.bitWord`. The existing projector
permutation theorem proves `branch_reorder`: the reordered reading selects the
same physical density-matrix branch. `readingEquiv` proves that this reindexing
neither omits nor duplicates an outcome; `classical_perm` transports the full sum.

The parent's `post_to_packed` applies these results to the already proved
permutation between chronological loop records and `Loop3SavedRecordSource.selected`.
`body_packed` is Hoare consequence applied to the existing complete body proof.
The command is still the command whose lowering from the parsed source is proved
by `HoareLoop3A2ParentContract.lower`. Its table and layout premises still come
from the parsed `gLoop3` row. All saved phases and discarded scratch are retained.

This connects the forward proof to the physical record order needed by reverse
cleanup. It does not establish reverse phase cancellation or the final outcome.
It also does not create an additional completed source specification: the existing
`gLoop3` source assertion was already counted at its authored basis-input strength.

## Refactor and preservation review

The shared `NExpr` carrier and the existing `nexpr_eval` / `nexpr_env` rules are
retained. This extension needs no expression evaluator, normalization tactic or
additional arithmetic simplifier. Its archived proof sources and logs still match
their recorded hashes. No archived evidence was rewritten.

Compared with the September 21 checkpoint, 127 prior closure inputs had changed
before this task's two additive edits. None of those changes was to a `.prog` source.
The new closure includes six additional inputs. Old aggregate validation is therefore
historical evidence, not a certification of the current source bytes.

## Validation status

The complete extended `RecordOrderSelection.lean` passed a read-only Lean 4.29.1
check with all 10 clean gates, using the available refactored core and two threads.
The parent extension had passed its archived check; its current aggregate check
is pending. All 1,550 source inputs and three metadata files were frozen and
rehashed across the canonical tree, the isolated build snapshot and the frozen copy.
The preservation review found no new import cycle. The audit layout check passed.

A serialized runner waits for the existing shared build before starting one
source-aware audit build in the isolated snapshot. It then runs the maintained
clean-gate validator, fresh implementation census and fresh top-level binding check.
It aborts before building if frozen inputs have changed. A successful runner still
requires final review and rehash before a validation checkpoint is recorded.

The broader shared rebuild has failures outside this audit's import closure.
One is a generic forward-call equation that omits the new direction condition.
A four-gate diagnostic on the current `Elab` proves a counterexample using the
internal `!rev!` marker. This is a library migration issue, not a counterexample
to an authored paper program; the surface syntax excludes that marker.
No generic theorem statement was weakened or replaced by this task.
Those broader failures are not claimed as dependencies of this audit extension.

Evidence is in `compiler/_scratch/gidney-packed-reuse-20260924/`: `plan.json`,
`installation.json`, `inputs.json`, `pending-review.json`, `record-order.log`,
`direction-guard-validation.json` and `runner.json`. `validation.json` remains
unverified until the full audit validation succeeds. No milestone is claimed here.

## Remaining outcome work and accounting

Next, establish the reverse half-loop's coherent action and the correlated
precondition of the already proved `HoareUnloop3RecordSource.actual_vent_cancels`.
Reuse the existing arithmetic, lookup, readout and vent channel proofs. Then compose
the prime loops and prove the actual approximation bound. Record reindexing alone
does not supply these missing semantic premises.

The last fully validated reviewed minimum is **64/152**: GE2021 13/36,
CainXu2026 5/64 and Gidney2025 46/52. It is not a current-tree certification or a
percentage of remaining mathematical work. No specification is newly counted here.
The two readout declaration-scope defects remain open. The final Gidney `1/8`
outcome remains open and unchanged.
