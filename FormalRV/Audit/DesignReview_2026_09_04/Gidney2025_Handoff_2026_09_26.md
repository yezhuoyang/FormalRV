# Gidney2025 proof handoff — September 26, 2026

## Read this before starting

Focus only on Gidney2025. The objective is correctness of the actual parsed
`Gidney2025.prog`, including its unchanged final success probability >=1/8.
GE2021 and CainXu2026 belong to other agents. Do not restart from the older
Loop4-step prompt: much of that history predates the full-state migration and
the user's later encapsulation decision.

**Current whole-spec status: zero new whole specifications closed in this
continuation. Historical reviewed Gidney minimum: 19/52, pending aggregate
revalidation. Final >=1/8: open. Exact three-paper total: not established.**
Do not turn a helper count, a conclusion-theorem census, or a conditional
parent theorem into a whole-paper completion claim.

Read the memory index as well:
`C:/Users/yezhu/.claude/projects/C--Users-yezhu-Documents-FormalRV/memory/MEMORY.md`.
The newest handoff entry supersedes the older entries claiming active jobs.

## Non-negotiable rules

- Use the existing Hoare framework and the actual parsed callee pre/postconditions.
  No named-callee inlining or proofs of caller framing from a callee's body.
  Primitive statements in the parent may be proved from their actual semantics.
- Explicit hypotheses supplying parsed callee Hoare rows are allowed while their
  implementations remain open. Do not count such a parent as closed prematurely.
- Reuse previous proofs. Extract repeated arguments and replace their old bodies;
  do not leave parallel proof infrastructure or duplicate concrete implementations.
- All program obligations belong in QParamSpec in `.prog`, bound to their actual
  parsed gadget/program. Do not silently replace an assertion or its program.
- No `sorry`, `admit`, new axioms, `native_decide`, circular premises, replacement
  interpreters, weakened success bounds, or guessed paper implementations.
- Use standard terms: assertion, precondition, postcondition, Hoare logic.
- The user dropped the separate recursive-certification requirement. Do not revive
  its deleted machinery. Encapsulation and explicit assertion use remain mandatory.
- Preserve the dirty shared tree: no reset, clean, stage, commit, or unrelated deletion.
  Generated `.qppm`/`.qec`/`.sysprog` artifacts are another agent's responsibility.
  Never run `tmp/repair_x_readout_source.py`.
- PowerShell with `login:false`, Lean 4.29.1, `LEAN_NUM_THREADS=2`.
  Only one cache-mutating build at a time. Do not kill other agents' processes.
- After `.prog` edits use `scripts/build/build_hoare.py --source-directory <paper dir>`
  or `--target <module>`; ordinary Lake does not refresh source-reading declarations.
- New Lean lines <=100 characters. Scratch files belong in `compiler/_scratch`.
  Preserve namespaces and subject indexes. No temporary production modules.
- Freeze and hash the aggregate import closure, run fresh bindings and implementation
  census, and update FullChainValidation, CHAIN_STATUS_PAPERS, gap map and design notes.
  A passing build alone does not establish encapsulation or paper correctness.

## Latest live check: no Gidney job is running

At handoff, the Gidney validator PID46016 no longer existed, and tool sessions27969
and31834 were unknown. `aggregatecopy28/runner.json` had been stale (`building`);
it is now correctly marked `interrupted`. The partial log and old runner are preserved
under `aggregatecopy28/interrupted-at-handoff/`.

**All 1512 frozen input hashes still matched the live files at handoff.**
Other agents had active cache writers, including LayoutDerive and LayoutConv.
Check the current process state before restarting anything; do not assume these
specific PIDs remain current. No restart was performed for this handoff.

Directory abbreviations used below:

| Name | Directory under `compiler/_scratch/` |
| --- | --- |
| OLD | `gidney-mixed-input-20260925` |
| ADD | `gidney-addback-mixed-20260926` |
| FLAG | `gidney-flag-admission-20260926` |

## Validation and queued integration

OLD's source-aware `aggregatecopy26` run refreshed all149 source-reading modules,
with94 aggregate targets,1512 frozen inputs and321 parsed source bindings from13
programs. It failed at three stale `#verify_clean` names in
`HoareLoop4WholeGraphRows.lean`. Retry27 exposed one further stale name in
`HoareLoop4ProductGraphRows.lean`. Both files already said their inlining-based
proofs had been removed on September25; only empty sections and stale checks remained.

Those empty sections and four stale references were removed. No proof declaration
or authored obligation was deleted in this cleanup. A scoped declaration-name scan
found no additional such missing names; this scan was diagnostic, not certification.
The Loop4/Readout Markdown index was updated. Failed26/27 evidence is preserved.

Retry28 uses the same94 targets and the completed source refresh, verifies source
and source-reader hashes, and uses an incremental build. It was interrupted.
There is no need to repeat the149-module source refresh unless relevant source inputs
have changed. The maintained serial validator handles waiting for the shared cache.

The intended resume entry point is OLD/`retry28.ps1`, after checking processes and
frozen hashes. It performs, in sequence:

1. `validate_incremental.py` on `aggregatecopy28` with `--incremental`.
2. Fresh Gidney census analysis and `review_incremental.py aggregatecopy28`.
3. `record.py` for the validated preceding snapshot.
4. ADD/`advance.ps1`, which installs and validates the thirteen-helper batch below.

The partial interrupted log is already archived. A resumed run can safely replace
the working log, while preserving the frozen snapshot and archived evidence.
Review scripts explicitly retain the source-refresh provenance from26 and check
that its program and reader inputs remain unchanged.

**ADD/before.json did not exist at handoff. Its thirteen helpers are not yet installed.**
Do not manually install them while the resume script is also running. Its guarded
installer checks all source hashes and checked scratch fragments before any write.
It edits five existing modules, creates no production module, freezes, builds,
runs bindings/census, reviews gates/hashes, and records the result.

## Thirteen checked helpers awaiting the first installation

ADD/`prefix-addback4-input.lean` and its log/exit file passed all twelve gates.
ADD/`flag-pair4-input.lean` passed the thirteenth. Exact fragments are checked by
ADD/install.py; do not casually alter these guarded fragments.

The five destinations are existing modules under Gidney2025/Semantic:

- `Arithmetic/Modular/HoareModAddBackSourceConsume.lean`
- `Loops/Loop3/Composition/HoareLoop3AddBackFamily.lean`
- `Loops/Unloop3/Composition/HoareUnloop3StepCells.lean`
- `Readout/Graph/HoareReadoutGraphCaller.lean`
- `Lookup/HoareLookupConsume.lean`

Key results:

- Parsed add-back row extended to off-diagonal pairs and arbitrary weighted mixtures.
- The graph readout's canonical delta ket identified with its existing phased basis label.
- Lookup/subtraction postconditions supply the clean cells needed by add-back.
- `addback_on_readout_matrix` admits every nonzero matrix pair to that parsed row.
- `addback_after_lookup_readout` composes actual statements3–10: lookup, subtraction,
  first readout, and five add-back statements. It sums both record branches and keeps
  the exact factors `(1/2)^(ell+1)` and `1/2` and all relative phases.
- `flag_dance_pair` proves actual primitive statements11–14. Equal saved readings
  retain the pair, reset the flag, and write `m XOR old` into the next record.
  Different saved readings annihilate the off-diagonal pair.

The add-back implementation uses `HoareModAddBackSource.at_from_child` with explicit
parsed `conditionalAddPNC` rows. Do not replace this with `Source.placed`, which
would fill the premise with the old raw-body implementation. Do not fill subtraction
or conditional-add hypotheses from unreviewed raw-body proofs.

## Newest result: actual statements3–14 accepted in scratch

FLAG/`flag-prefix2-input.lean`, log `flag-prefix2.log`, contains a clean gate acceptance
for `HoareUnloop3StepCells.flag_after_lookup_readout` using only the standard axioms
`propext`, `Quot.sound`, and `Classical.choice`.

This is the actual lookup-through-second-flag-correction sequence. It consumes the
previous parsed-row composition and derives the next-record freshness from initial
cells through the parsed lookup/subtraction rows. It preserves arbitrary off-diagonal
entries, both record sums, phases, and exact weights. The retained pair survives iff
the saved readings agree. Forgotten records must avoid the four primitive correction
wires; this framing uses only the parent's explicit primitives.

**The combined file exits1**, because two generalized helper candidates appended
AFTER that accepted theorem had four mechanical `dsimp made no progress` failures.
Do not describe the entire file as passing or install those failing candidates.
The accepted theorem itself was checked before those later errors.

Checked ingredients:

- FLAG/`subtraction-cells2-input.lean`, exit0: new
  `HoareModAddSubActionConsume.row_on_cells`, via existing
  `triple_of_basis_support`, `row_on_action_pair`, and retained-marginal cell support.
  Also checks a shorter replacement for the old concrete subtraction-clean proof.
- FLAG/`admission1-input.lean`, exit0: next-record preservation through lookup and
  subtraction; `flag_dance_marginal`; `addback_flag_cells`; existing ingredients.
- `flag_dance_marginal` works on arbitrary weighted retained pair mixtures.
  Its premises are required only for nonzero weights.
- `addback_flag_cells` extracts reset flag, add-back reading, next record and saved
  record facts from the existing add-back output label.
- `meets_of_satCells_entry` was extracted from the existing matrix-entry argument
  and accepted in the combined prefix checks. Reuse it when removing that duplication.

Do not install the concrete `_next` variants alongside duplicate old proofs. They
were a proof-development step. Complete the in-place refactor described next.

## Immediate next proof work and deduplication

FLAG/`subtraction-clean-framed.lean` and `prefix-clean-framed.lean` generalize the
two clean-cell results to an arbitrary extra cell list strictly beyond `fixup v`.
They use the same parsed rows and existing support rule; they do not infer callee
locality from an implementation.

The four failed `dsimp` sites have been changed to `try dsimp` in these candidates.
FLAG/`framed1-input.lean` contains the corrected candidates plus their dependencies.
Its log is empty and it has no exit file: that check was interrupted and is NOT proved.
No checker remains active. Resume this small check, rather than rechecking all13
unchanged earlier fragments.

After it passes:

1. Keep one generalized `*_with_cells` proof for each of the two cell results.
   Replace the old concrete proof bodies with short specializations at `extra=[]`,
   preserving their existing signatures and callers.
2. Use `extra=recFix2 v` in `flag_after_lookup_readout`; discharge its bounds from
   `recFix2_fit` and the singleton definition. Remove dependence on scratch `_next`
   variants. Recheck this final composition.
3. Put `row_on_cells` in the existing HoareModAddSubActionConsume module.
4. Put `meets_of_satCells_entry` in the existing PairSupport module and replace the
   repeated entry-admission argument in `addback_on_readout_matrix`. The two existing
   PairSupport consumers have the same argument and can reuse it too. This extraction
   is planned; those production edits and their checks have NOT been done.
5. Add the flag-mixture, output-label and actual-prefix results to existing StepCells.
   Reuse its imports/namespaces and maintain <=100 columns. No new production module.
6. Only after ADD's preceding integration is validated, install this second refactor
   with hash guards, freeze the new aggregate, run the fresh census/bindings and update
   the reports. No second-batch installer exists yet.

Useful mechanical lessons: qualify `BasisForget.forgetRest_smul`; Matrix's pair-scalar
normalization yields `star kappa_j * kappa_i`, so using that order avoids extra algebra.
Use explicit `BaseCom` annotations and `BaseUCom.X`. `prefix` is a reserved Lean word.
Additional `dsimp only` may fail on generalized variable cells; use `try dsimp` there.

## Remaining mathematical work toward the paper outcome

The reverse step has23 actual statements:

1–2 two copies; 3lookup; 4subtraction; 5first readout; 6–10add-back;
11–14flag correction; 15conditional second lookup/comparison/readout;
16–17products; 18–19vents; 20–21releases; 22–23uncopies.

The earlier `mx_readout_after_copies` already handles1–5. The new scratch result
handles3–14. Existing `products_vents_releases_family` handles16–21 through parsed
assertions: REUSE it. Next substantial gap is15, then branch/phase matching,
uncopies, incoming parent admission, and the whole coherent reverse-step row.
The current authored `gUnloop3Step` row is still basis cleanup; do not claim it is
the coherent parent result. The surrounding loops and final >=1/8 remain open.

The user already selected extending QParamSpec with conditional `ensures` to preserve
the third loop's paper circuit. Do not ask that old choice again or invent a circuit
repair. Consult the current source and design notes before additional source changes.

## Reports and evidence

Updated handoff state is in FLAG/status.json and the `gidneyFlagAdmission20260926`
entry of `DesignReview_2026_09_04/FullChainValidation.json`. The global status,
Gidney gap map, reverse-flag design note and Loop4/Readout index were updated.
The snapshot records explicitly distinguish checked scratch theorems, installed
production proofs, aggregate validation, and whole authored specifications.

No `.prog` edit was made in these continuations. No generated stage was edited.
Only the two empty Loop4 boundary modules received production Lean cleanup during
this last continuation; the proof batches remain uninstalled at handoff.
