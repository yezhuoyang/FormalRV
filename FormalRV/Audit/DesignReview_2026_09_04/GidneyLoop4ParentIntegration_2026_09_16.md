# Fourth-loop parent integration after the coherent step

This is a proof plan, not a verified row or checkpoint. The canonical `gLoop4` specification
has already been changed to a coherent spectator family. Replacing its old basis-step call
with a coherent-row specialization is necessary but cannot by itself prove that new loop row.

The new `HoareLoop4Specialize.cells_of_block` draft supplies the basis consequence from a
hypothesized actual `gL4StepReq` Block. It uses a Dirac amplitude at the caller's prime index.
Its dependency gate excludes the implementation and raw channel; its contract-use gate
requires the row argument to be used. Compile it before adapting the old cells consumer.

For the coherent loop, use the step row on a finite caller family through a fiber amplitude,
following the existing cascade and constant-adder consumers. The canonical family index is
`(bitWord spectator cb, residue, accumulator)`. Its bounds come from the parent's residue
domain and the maintained accumulator invariant `< trunc`. The source family has duplicate
labels where its later bands overwrite spectator bits; collecting amplitudes by the canonical
index remains valid. Do not assume injectivity of the physical labels.

The adapter should produce a marginal that forgets exactly the current step's records.
The row's output assertion forgets every wire at or above the current `cb`. To obtain the
smaller marginal needed for composition, use the actual command's avoidance above the end
of its record band and the input family's zero state there. Resetting those outside wires
fixes the input and commutes with the command, so it also fixes the output. Split the row's
forgetting into the current record interval and that outside interval. This is a locality
argument, with no raw arithmetic or phase channel needed to identify the retained result.

Induct over the windows, maintaining the coherent family at the prefix accumulator and
forgetting only records from completed windows. The next step avoids those earlier records,
so their resets commute through its command. Apply the step-row adapter to the already
established coherent input marginal, then append its new record interval. Fresh future
records remain zero. At the final window, the actual parsed loop writer is the maintained
family with the full modular contribution sum; the literal source arithmetic still needs its
existing expression-value bridge.

Both directions of the source table-law transfer are required: each loop `requires` group
quantifies the window and supplies the step's first ANF cube, both vent cubes, and comparison
cube at its rebased offset. The old `step_law_of_loop` handles only the first cube and must
not be reused as if it discharged all three groups. The new family bound also replaces the
old scalar `acc0 < trunc` guard in all arithmetic admissibility arguments.

After the loop row is compiled, bind it to the actual lowered parsed loop and verify real
callee-row use. The aggregate, frozen import closure and fresh implementation census must
be checked together before recording a milestone. The third-loop conditional `ensures`
extension remains the user's authorized next route; A2 has not been applied.


## Parent admission and consumers checked (2026-09-16)

The all-law transfer now passes: `HoareLoop4TableAtoms`, `HoareLoop4LawNumeric` and
`HoareLoop4LoopAdmission` interpret and transfer the first cube, both vent cubes and the
comparison cube from the actual parent `requires`, including at each callee amplitude.
`HoareLoop4LoopStep.step_cells_of_row` consumes a supplied coherent step Block through
`HoareLoop4Specialize.cells_of_block`; its gates exclude the raw step implementation.
`step_cells` supplies the actual step Block. `HoareLoop4LoopCells` now folds these results
through the parent command. Its basis proof passes (`tmp/l4loop-basis-migration-build1.log`,
4121 jobs). The prime and residue bounds come from the source binder/family domains; no new
specification obligation was silently added.

`HoareLoop4StepConsume.row_on_family` also passes: caller amplitudes are summed over source
index fibers, so no physical-label injectivity is assumed. Its contract-use gate verifies
use of the supplied Block, and its dependency gate excludes the implementation/channel.
`HoareLoop4StepRecordConsume.row_on_records` removes only resets of initially zero future
wires that the command avoids, using `marginal_pair_retain_spectators`. This preserves the
future record bands needed by coherent loop induction. These helpers pass in focused builds
(`tmp/l4loop-consume-build1.log`, 4121 jobs; `tmp/l4step-record-consume-build1.log`, 4116).

The new coherent `gLoop4` source specification is still unproved. Its former basis-only
Block/parsed-contract wrappers cannot prove the strengthened assertion and have been retired,
with the original draft preserved in `FormalRV/Audit/Gidney2025/Semantic/Reports/History/HoareLoop4LoopCells.before-coherent-consumer.lean.txt`.
`template_cells` is explicitly only a basis consequence. The source spec remains present and
unchanged. A fresh census must reflect this open row rather than count the obsolete theorem.
This is a remaining proof/composition gap, not a newly found paper bug.

The aggregate now imports the coherent finite-family and retained-record consumers. A fresh
source-aware aggregate build is running against 1278 frozen inputs (`tmp/l4step-row-inputs.json`,
`tmp/l4step-row-aggregate-inputs.json`, `tmp/l4step-row-build.log`). Validation, rehash and census
are pending. No eleventh checkpoint or aggregate milestone is recorded yet.


## Coherent parent draft and interrupted snapshot (2026-09-16)

Six new modules outside the frozen aggregate draft the remaining coherent `gLoop4` proof:
`HoareLoop4LoopLocality`, `Labels`, `Coherent`, `Family`, `Writers` and `Contract` (same prefix).
The fold consumes `row_on_records` through a supplied actual step Block; its dependency gate
excludes the raw step implementation. It forgets the concatenated current and previous record
lists, commuting the previous resets through the next command by wire avoidance. The writer
bridge expands the actual source family and identifies its modular lookup sum with the fold.
These are drafts under verification, not yet a proved source row or imported aggregate result.

The source-aware aggregate attempt `tmp/l4step-row-build.log` encountered a concurrent change
to `FormalRV/QParamPPM/File.lean`, a frozen input, and temporary missing `File.olean` imports in
`FoldInduction` and `RunDictionary`. The other agent's source is preserved. The attempt cannot
certify its frozen snapshot even if later tasks finish. Finish the running build, preserve its
log, refreeze, and retry against the changed closure. The `.prog` source remains at the recorded
coherent-row/two-law hash. No new source edits were made during this draft pass.

LSP setup attempted to prepare dependencies during the aggregate build; its owned locality
worker/setup process was stopped to keep this task to one cache-mutating build. Direct draft
checks initially encountered absent rebuilding imports, with no proof diagnostics. Once all
dependency artifacts were available, a combined check of the six exact draft bodies was started
with direct Lean and no output artifact, `tmp/l4loop-combined-direct.log`. Separate module builds,
aggregate integration, frozen hashes, and a fresh implementation census remain required. No
eleventh checkpoint is recorded. The third-loop conditional-ensures route remains authorized.


## Coherent parent bodies pass isolated checking (2026-09-16)

All six new module bodies pass together under Lean 4.29.1, with no errors or warnings:
`tmp/l4loop-snapshot-direct2.log`, `tmp/l4loop-snapshot-validation.json`. The check uses a
read-only snapshot of 705 existing project dependency artifacts, while the source-aware
aggregate rebuild continues separately. It writes no Lean cache artifacts. The four first-pass
errors were context-reduction/rewrite issues; they are repaired. All 35 clean checks, 10
dependency gates and two contract-use gates pass. This is isolated proof-body evidence only.

`LoopCoherent.loop_on_family_of_rows` consumes a supplied step Block at every iteration, and
its dependency gate excludes the step implementation and raw channel. `LoopWriters` identifies
the literal source input/output writers and the modular prefix sum. `LoopContract.block` and
`parsed_contract` establish the coherent `gL4Req` row in that isolated check and pin the actual
parsed call. No new hypotheses beyond the parsed requires/binders/family domain were added.

The six modules still need ordinary separate module builds and an aggregate import. The current
aggregate attempt was invalidated by the concurrent `QParamPPM/File.lean` change and cannot be
used as a checkpoint. Finish it, build the new modules, integrate them, refreeze, run the aggregate
and a fresh census, and rehash after the census. `tmp/validate_l4_loop_row.py` and the
`tmp/l4loop-row-*` census drivers are prepared but not run. No eleventh checkpoint is recorded.
The separate conditional-ensures implementation note records the authorized third-loop route's
normalization and classical-mixture obligations; no framework or third-loop source edit occurred.


## Aggregate integration; shared-cache wait (2026-09-16)

`Audit.Hoare` now imports `HoareLoop4LoopContract`; all six parent modules are in its closure.
The basis module's header points to that separate coherent row. The new frozen closure has
1284 inputs, all helper inputs included. No further `.prog` edit was made. The combined proof
check remains valid (35 clean, 10 dependency, 2 contract-use checks); separate builds and the
fresh implementation census are still pending.

The already invalidated first aggregate run was stopped with completed artifacts preserved.
The new aggregate restart was also stopped after discovering another agent's ROOT-cache build
of `FormalRV.Examples.CompilerExport.ArtifactControlRead`, `ArtifactRotationRead`,
`ArtifactCallConstruction`, and `ArtifactReadControls` (observed real Lake PID 36776). Do not
stop that agent's build. The compiler-closure build in `.codex/scratch` (Lake PID 2172) uses a
different cache. This task has no active build now. Recheck process identities before using any
PID; these observations are not durable process handles.

When the root cache is free, rerun `python tmp/validate_l4_loop_row.py` with PowerShell,
`login:false`, and `LEAN_NUM_THREADS=2`. It refreezes the closure and performs an ordinary Lake
retry. The prior source-aware attempt already invalidated every affected reader trace, and
the `.prog` bytes have not changed since; do not unnecessarily force all readers again.
Keep the prior/deferred logs, then run the fresh `l4loop-row` census and rehash after it.
`tmp/l4loop-row-inventory-bindings.py` has run (499 bindings, 36 sources); that inventory alone
is not implementation evidence. The new census analyzer rejects malformed records.

The remaining callee-use note distinguishes the step's raw channels from real row consumption;
the readout callee itself needs conditional ensures, and the transplanted product/release rows
are still basis rows. No eleventh checkpoint, complete recursive chain, or final outcome is
claimed. The user-authorized third-loop conditional-ensures route is unchanged.

## Parser refresh after a successful frozen aggregate (2026-09-16, 19:05)

The 4710-job build and fresh census passed on the 1284-input snapshot, with 172 clean,
53 dependency and eight contract-use gates, zero missing. The census pins the new coherent
`HoareLoop4LoopContract.parsed_contract`, and `gLoop4` consumes `gLoop4Step`. Counts remain
49/48/34 and 17/48 for Gidney; GE is 34/34/29 and 23/33, Cain is 51/51/35 and 36/50.
The sole live hash mismatch was a concurrent exponent-associativity repair in
`FormalRV/QParamSpec/Parser.lean`. No checkpoint eleven was recorded. The completed evidence
and all old source inputs are archived at `tmp/l4loop-before-parser-refresh`.

`tmp/refresh_l4_parser_snapshot.py` ran once, preserving that evidence and updating only the
snapshot parser to the live bytes. Do not rerun it. Parser hash is now
`93baf63051b627498b4749d05cf3071c4317267e9c75592bb7f0aef26be6dfed`.
The same pipeline `tmp/run_l4_isolated_validation.py` is running again, session 23494,
with run log `tmp/l4loop-isolated-run.log`. It rebuilds normally, recenses and rehashes all
1284 inputs. Do not start a second cache build or record checkpoint eleven until it passes.
`tmp/record_l4_coherent_checkpoint.py` is still prepared but unrun.

The three conditional preparation modules passed a normal 3860-job snapshot build (26 clean,
three dependency gates). `RecordNormalization` and `RecordPlacement` each passed five clean
checks and one dependency gate via read-only Lean. `HoareXReadoutWeights` additionally passed
its two clean and two dependency gates in a combined read-only check with normalization,
using the pre-refresh artifacts. It proves the actual branch Born weight and explicit scaled
ket form; it is not a parsed conditional contract. A generic `RecordConsume` module is now
under read-only checking against the older immutable `tmp/l4loop-draft-imports` cache.
All these modules remain outside the aggregate. No AST, source clause or third-loop A2
repair has been applied. The user choice remains conditional ensures; do not ask again.

## Standing checkpoint eleven recorded

**Current checkpoint (2026-09-16, eleventh in the standing sequence): coherent
`gLoop4Step` and `gLoop4` rows validated.** Both rows use the actual parsed spectator families
and their explicit source table laws. The parent fold consumes the coherent step Block at
every iteration, retains future clean records, and binds the actual parsed call. The previous
basis consumer derives its cells from the coherent step. The two new table laws are
transcription/spec repairs; circuit bodies, resource clauses and success bounds are unchanged.
Aggregate validation passed **4710 jobs**, with 1284 frozen inputs,
172 clean checks, 53 dependency gates and
8 contract-use gates; zero missing gates. This used an independent
source/cache snapshot after repeated shared-cache collisions. Both snapshot and live hashes
match after the fresh census. Gidney2025: 49 spec rows, 48 with implementation theorems, 34 call-bound, 17/48 consumed by another row. Rows without an implementation theorem: ['gApproxModexp'].
These counts do not establish full recursive adequacy or use. Conditional third-loop rows,
remaining fourth-step callee-row consumption and the final Gidney outcome are still open.
See `tmp/l4loop-row-validation.json`, `tmp/l4loop-row-impl-census-report.json` and
`tmp/l4loop-row-post-census-rehash.json`.

