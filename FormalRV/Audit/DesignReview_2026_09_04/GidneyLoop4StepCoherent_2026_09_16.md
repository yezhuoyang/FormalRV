# The fourth loop's step as a coherent row: design and two transcription gaps (2026-09-16)

**Source migration applied (2026-09-16, proof integration in progress):** both source rows
now have the coherent families and both new table-law requirements. Their accumulator
bounds are in the family sums. The bodies/resources are unchanged. The previous verified
helper snapshot predates this edit; a new source-aware build is in progress, and the
aggregate is not yet revalidated. The historical descriptions below distinguish the
former basis rows from this migration.

Scope: `spec gLoop4Step` in `FormalRV/Audit/Gidney2025/Gidney2025.prog` (per-basis today:
`∀ i < P . ∀ acc < 2^(f+1) . ∀ res < 2^(ell+1) .`, proved as cells in
`Gidney2025/HoareLoop4StepCells`).  Option A asks for a coherent `∀ i < P . ∀α .` row at spectator
scope that CONSUMES the callee rows re-shaped this week — `cxCascade`, `lookupPP`,
`gidneyModAddSub`, `conditionalAddPNC`, `gidneyCompare`, `maskedPhaseFlips` — with the readouts and
power products at the channel level, as `gLoop1` does.  This note records the design and the two
facts the transcription does not state, found while scoping it.

## The body (17 statements, `HoareLoop4StepLowering.body_shape`)

copy (cascade) · lookup1 (`lookupPP`, cube `tOff`) · subtract (`gidneyModAddSub`, the encoded
two's-complement subtrahend from lookup1 lands on rail 1) · mx1 (X-readout of rail 0, the lookup
word) · the inline add-back (CX of the sign bit into the flag, `conditionalAddPNC` of `trunc`
controlled on the flag, `H`, measure the flag into the fixup slot, `when fix: X(flag)`) ·
`when fix: lookup2 (cube tOff + 2^w4) ; gidneyCompare ; mx2` · two power products · phaseA (masked
flips keyed by mx1's records, cube `tOff`) · phaseB (keyed by mx2's records, cube `tOff + 2^w4`) ·
two releases · uncopy.

## Why the row is statable

Every measurement in the body is a measurement-based uncomputation whose branch is corrected: the
two X-readouts by the masked phase flips (the first loop's vent pattern), the flag readout by the
`when fix:` branch. Every branch has the same retained coherent family AFTER its records are
forgotten, provided the corrections cancel the phases.

**Composition correction, 2026-09-16:** a single uniform mixture over the whole record band is
false. On flag outcome zero the second lookup, comparison and readout are skipped, and their
records remain zero. On outcome one they have their own normalized mixtures. The proof must
preserve this conditional record distribution until forgetting. This corrects the proof design;
it is not an additional paper or transcription bug. `HoareLoop4StepComposition.outputDensity`
states the exact nested distribution, and `HoareLoop4StepOutput.forget_outputDensity` removes it.

## Gap 1 — the vent law: nothing relates `Tbar` to `Tanf`

The X-readout of a rail holding the lookup word `a` with outcome `m` marks the branch with
`(-1)^{m·a}` (`HoareXReadoutInstrument.chain_family`).  `a = anfFold(Tanf, cube, addr)` is the
XOR of the cube's entries over the submasks of the address, and the masked flips apply, for each
set outcome bit `b`, the CZ grid between the two power-product bands read from `Tbar`.
These bands contain all selected-bit monomials, not a one-hot encoding:
`(-1)^{Σ_{S_L ⊆ addr_L, S_H ⊆ addr_H} bit(Tbar[cube*4096 + b*2^(w4//2) + S_L], S_H)}`.  The two
cancel exactly when, for every `b < f+1`, `mL < 2^(w4//2)`, `mH < 2^(w4 - w4//2)`:

```
bit(Tbar[cube*4096 + b*2^(w4//2) + mL], mH) = bit(Tanf[cube + mL + 2^(w4//2)*mH], b)
```

at both cubes `tOff` and `tOff + 2^w4`.  The program declares `arrays Tanf, Tbar` and no
`requires` anywhere relates them; `czVent`'s resource definition reads `Tbar` at exactly these
rows, so the layout is the author's, but the identity is an assumption about how the two tables
were BUILT (the reference builds `Tbar` as the bit-sliced ANF table).  GE2021 states the same
relation for its unlookup as a Lean hypothesis (`HoareUnlookupCoh.whole_superposition`'s `hTbar`,
the packed-ANF relation) and its parsed row never needed it because that row is per-basis.  Same
class as the table law repaired on 2026-09-15: without it the coherent row is FALSE for an
arbitrary `Tbar`.  The repair is a `requires` conjunct, written with the program's own `bit`.

## Gap 2 — the comparison cube: nothing fixes what the second lookup holds

After the subtraction the accumulator's sign bit `wrap = [acc < s]` (`s = (trunc − L) % trunc`,
`L = lookup4Val`) is copied to the flag, `trunc` is added back under the flag, and the flag is
read out in the X basis: branch `m` carries `(-1)^{m·wrap}`.  The `when fix:` branch (run only when
`m = 1`) recomputes the sign coherently: `gidneyCompare(f+1, …)` applies
`(-1)^{[2^(f+1) ≤ table2(addr) + acc']}` with `acc' = (acc − s) mod trunc` the corrected
accumulator.  The phases cancel exactly when `[2^(f+1) ≤ table2 + acc'] = [acc < s]` for every
`acc < trunc`, i.e. when

```
lookupVal(w4, f+1, tOff + 2^w4, addr) = 2^(f+1) − (trunc − (trunc − lookup4Val(w4, i, j, addr)) % trunc)
```

(the reference's `qpu.z(Q_acc[:-1] >= table2[Q_k])` with `table2 = L mod trunc`, `0 ↦ trunc`,
seen through the comparator's `2^n ≤ a + b` carry).  The step's `requires` fixes the FIRST cube
(the 09-15 law) and says nothing about the second; without this law the branch's sign is
arbitrary and the coherent row is false.  Same repair: a `requires` conjunct, and the loop row
carries both laws for every trip (as it carries the first law today).

## State of the work (2026-09-16, continuation)

The helper development is proved and checked, without changing a `.prog` source:

1. `HoareLoop4StepLabels`: all eight draft errors repaired (`flagW_eq` is the usable rewrite
   after `flag` unfolds). Pointwise facts now cover lookup2, mx2, both products, both releases
   and uncopy, including spectator preservation.
2. `HoareLoop4StepChannel`: the statement channels, both coherent masked-phase vent folds,
   the two lookup-readout cancellations and the flag/comparison cancellation. `VentLaw` and
   the comparison encoding remain explicit Lean hypotheses at this stage. The vent uses
   `masked_phase_pair`; `mpf_fixes_smul_pureOf` alone cannot prove an off-diagonal phase.
3. `HoareLoop4StepComposition`: the actual 17-statement command is composed in order.
   `command_eval` yields the exact conditional record distribution; `parsed_eval` binds it
   to the actual parsed `gLoop4Step` call through `HoareLoop4StepLowering.call_lower`.
4. `HoareLoop4StepOutput`: `g16_outLabel` identifies every real output wire; `sum_mx1` and
   `sum_mx2` use `sum_branch_mix`; `forget_outputDensity` proves normalized record forgetting;
   `command_marginal` gives the coherent retained family; `accOut_modular` identifies the
   accumulator with the source row's modular sum, using the existing arithmetic theorem.
5. `HoareCascadeConsume`: the actual coherent `cxCascade` row is instantiated at the caller's
   fiber amplitude. `row_on_superposition` works for every finite family and real-wire label,
   including spectators. The fourth-step `copy_step` now uses that adapter and the proved row;
   both copy and uncopy in `command_eval` therefore consume the cascade contract. Two
   `#contract_uses` checks reject an unused row argument, and the adapter's dependency gates
   exclude the implementation theorem and raw pair channel. This closes that use edge only.
6. `HoareLoop4StepSupport`: the original shared geometry, arithmetic and cell support was
   extracted from `HoareLoop4StepCells`, preserving declaration names. At that pre-migration snapshot the old row wrapper
   still compiled, while Labels imported Support. This removes the direct import cycle.

The four coherent helper modules and `HoareCascadeConsume` remain outside
`FormalRV.Audit.Hoare`'s import closure. They are checked as
an explicit additional build target. **This is helper progress, not the eleventh checkpoint.**
The coherent parsed source row and its recursive callee-row consumption are NOT proved by a
collection of raw channel lemmas. At that snapshot the two `requires` repairs and the `gLoop4Step`/`gLoop4`
spectator-family edits were unapplied; they are now applied as recorded above. No success bound or circuit body changed.

Historical helper validation and census: `tmp/l4coherent-use-validation.json`,
`tmp/l4coherent-use-build.log`, `tmp/l4coherent-use-impl-census-report.json`. The frozen aggregate
and combined input manifests are `tmp/l4coherent-use-aggregate-inputs.json` and
`tmp/l4coherent-use-inputs.json`. The previous helper-only snapshot remains under
`tmp/l4coherent-helpers-*`. The ledger records current progress separately from the ten
completed checkpoints; no eleventh checkpoint is claimed.

The third-loop decision is now resolved: the user authorized conditional `ensures` on
2026-09-16, preserving the paper circuit. Implement after the fourth-loop row. A2 is still
unapplied and `.qppm` remains the other agent's responsibility.

## The plan

1. DONE at the helper level: the label family of the step, one channel lemma
   per statement (cascade family, `lookup_superposition`, `addNoCarry_superposition`,
   `chain_family`, the conditional adder's `channel`, the flag readout as a two-branch mixture,
   `compare_family`, `whole_superposition`, the masked-flip vent folds, `release_superposition`),
   the three cancellations (vent A, flag/compare, vent B — the vent ones by the bit-slice
   parity, `tblAcc_eq_anfFold_bit`'s pattern), the branch sums (`sum_branch_mix`) and
   `command_eval`, with the two laws as Lean hypotheses. Keep the conditional record mixture
   described above; do not replace it by a uniform whole-band mixture.
2. APPLIED: the `.prog` edit; row integration still pending: `gLoop4Step`/`gLoop4` to `∀ i < P . ∀α .` at spectator scope (register word on
   `[0, cb)` first, bands after, records unnamed on exit) plus the two laws in `requires`; the row
   (`family_density`, `prepared`, `block_of_avoids`, `parsed_contract`); the per-basis loop row
   `gLoop4` re-pointed to consume the coherent step through `cells_of_block`.
3. Consume the coherent callee rows in the coherent parent proof, including both actual lookup
   placements, the placed arithmetic/comparison rows and the two masked-phase loops. Mere
   transitive dependence of raw channels on unrelated row declarations is not consumption.
4. Validation with fresh bindings, census, record; the admission `gOnePrime → gLoop4` keeps the
   laws as the caller's open obligation (as today for the first law).

## Source migration cautions

The direct cycle has been removed: `HoareLoop4StepLabels` imports `HoareLoop4StepSupport`,
which supplies `Layout`, geometry and avoidance facts under the original namespace.
`HoareLoop4StepCells` imports Support and retains the old source-bound `block` and
`parsed_contract`. It can now be replaced by a wrapper importing the new coherent row without
that direct cycle. Keep checking the complete import graph during the replacement.

The source migration also reaches `HoareLoop4Window.source_assumes` and its input-regression
theorems: they currently identify a basis writer. Adapt them through the coherent family's
Dirac specialization, preserving the padding and workspace regression checks. Likewise,
`HoareLoop4Admission.lookupBody` currently extracts the summand only from an outer `.w` ket;
after a family edit it must inspect the nested writer template and re-certify the literal
source expression. Do not allow its fallback `.lit 0` to become the arithmetic target.

The old `acc < trunc`/`acc0 < trunc` requirements are per-basis binder restrictions. When moving
to an amplitude family, preserve that domain in the family's accumulator summation (or an
equivalent explicit source condition); it must not silently disappear. The generic channel
requires `a x < trunc` for every family member. The old `Layout.acc_lt` concerns `v "acc"`,
which is different from that member-wise hypothesis and cannot discharge it.

A concrete family spelling that preserves the domain is
`Σ z < 2^cb . Σ res < 2^(ell+1) . Σ acc < trunc .
α(z + 2^cb*(res + 2^(ell+1)*acc)) · (|z⟩_q[0, cb) ⊗ …)` for the step, with `acc0`
in place of `acc` for the loop. Write the existing data/workspace bands AFTER the spectator
word, and the zero record band last on entry; omit the record band on exit. Use the SAME
amplitude index on both sides. Keep the source's existing arithmetic result expressions.
This source migration is now applied. The parser requires `*` in place of `·`. The arithmetic guard
should keep `Mtrunc(765770679491, 20) ≤ trunc`; the accumulator restriction moves into the
family bound and must then be supplied to the channel member by member. The loop's record
width is `W4*stepSize`, not a single step's width.

`command_marginal` currently returns `accOut`. Use `accOut_modular` with the source's first
lookup law and its existing contribution bound to obtain the literal `lookup4Val` expression.
The current layout/table numerical lemmas can assist that bridge, but the new requires laws
must be evaluated from the actual parsed `SpecBlock`; do not replace them with free hypotheses
in the final row theorem.


## Migration integration update (2026-09-16)

The canonical source parses and its fresh bindings compile (3715 jobs,
`tmp/l4source-bindings3-build.log`). Admission compiles (3906 jobs,
`tmp/l4admission-coherent-build1.log`): the original lookup and accumulator expressions are
still pinned by `rfl` after traversing the family to its writer template. The arithmetic guard
retains the truncation lower bound; each family member supplies the accumulator bound.

The adapted Window module passes a direct Lean check (`tmp/l4window-direct1.log`). Its
old basis-only input regression results now have `template_input_` names. These are template
checks, not proofs of the new coherent assertion. Coherent regression checks remain open.

New Family, TableLaws, StepAvoids and StepContract modules are drafts under verification.
They connect the actual parsed families and laws to the existing channel and locality proof.
No new source row, recursive-use milestone, aggregate validation or checkpoint is claimed.
The old StepCells/LoopCells wrappers still require replacement. The source-aware aggregate
must pass and be frozen, rehashed and censused after that integration.

Parser details discovered during migration: the chained bounded quantifiers of one vent law
must remain on one source line; a continuation beginning with `∀` is parsed as a binder line.
Use `*` for scalar multiplication in this source grammar, not the mathematical middle dot.
The two failed intermediate logs are retained; the successful bindings log above supersedes
them. No circuit, resource or success-bound change was needed for these syntax corrections.


The scope comparison against `tmp/Gidney2025.prog.before-l4-coherent` passes:
`tmp/l4source-migration-scope-check.json`. Ignoring comments and blank lines, source outside
the two target specs is unchanged; both target outcomes/resource clauses are unchanged.
This is a change-scope check, not a logical-circuit proof or implementation census.

The first bridge build reached an obsolete `acc < trunc` projection in AdderReadout. The
helper now receives that bound explicitly from a family member. Its direct Lean check and
the resumed dependency build pass. LookupPrefix propagates the member bound and also passes
the resumed build. `tmp/l4source-coherent-bridges-build2.log` is the active integration build;
`HoareLoop4Specialize` is the draft `cells_of_block` consumer, with a contract-use gate.


## Checked step-row bridges (2026-09-16; parent migration continues)

The focused build of `HoareLoop4Specialize` and `HoareLoop4StepCells` passes 4115 jobs
(`tmp/l4source-coherent-bridges-build9.log`). The Family, TableLaws, StepAvoids and
StepContract modules pass their clean and dependency gates. `StepContract.parsed_contract`
binds the coherent Block to the actual parsed `gLoop4Step` call. Both vent laws and the
comparison law are discharged from the newly parsed source `requires`; they are no longer
external channel hypotheses at this wrapper. `StepCells` delegates its actual row to this
proof. The preserved template/suffix helpers are not used to establish the coherent row.

`HoareLoop4Specialize.cells_of_block` passes its contract-use gate and its dependency gate
excluding the step implementation and raw channel. It derives fixed-cell behavior from a
supplied coherent Block through a Dirac amplitude, including the spectator scope. The parent
has not yet been adapted to call this rule or transfer all three table-law groups. Its old
fixed-basis wrapper is still incompatible with the new coherent `gLoop4` source row.

This is focused compiler evidence, not an aggregate checkpoint or fresh implementation
census. The aggregate remains pending; the old census is historical. Remaining recursive
callee-row use, coherent loop composition and the final outcome remain open. No eleventh
checkpoint is recorded. Conditional `ensures` for the third loop remains authorized; A2 is
unapplied. No `.qppm`, circuit body, resource clause or success bound was changed.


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


## Independent aggregate validation and branch-family algebra (2026-09-16)

A second root-cache collision required stopping only this task's aggregate build. Its evidence
is preserved as `tmp/l4loop-row-*-shared-collision2.*`. The replacement validation workspace is
`C:/Users/yezhu/.codex/scratch/FormalRV-audit-loop4-20260916-1755`. Its 1284 frozen inputs match
the live tree, and all nine dependency caches and the project cache are independent copies;
no writable cache is linked back to the shared workspace. `tmp/l4loop-isolated-snapshot.json`
records the copy. No unstable artifact was copied.

`python tmp/run_l4_isolated_validation.py` is running. It builds the original aggregate/helper
targets in that workspace, then inventories bindings, runs the fresh implementation census,
analyzes it, rehashes both snapshot and live sources, checks the live aggregate closure, and
copies the reports/logs back. Progress: `tmp/l4loop-isolated-run.log`; while the build runs,
its full log is in the isolated workspace's `tmp/l4loop-row-build.log`. A failure stops the
pipeline without recording a checkpoint. This is an ordinary Lake build of copied actual
sources, not the earlier combined proof-body check. No eleventh checkpoint is recorded yet.

`RecordFamily.lean` now extends the separate algebra preparation with projection of finite
coherent families, selected pure branch vectors, linear branch sums, and selection/classical
reconstruction of arbitrarily weighted branch sums. Repeated labels require no injectivity
assumption. The two algebra modules pass 20 clean checks and one dependency gate together
(`tmp/record-family-validation.json`), but remain outside the aggregate and need normal builds.
The conditional source clause and all third-loop source changes remain unimplemented.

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

**Current validated continuation of checkpoint eleven (2026-09-17):** the actual
parsed fourth-step proof consumes both lookup rows, modular addition, masked add-back,
comparison and both masked-phase row families. The parent still consumes the coherent step
at every trip. The aggregate passed 4731 jobs over 1305 frozen inputs,
with 264 clean checks, 83 dependency gates and
41 use gates; none is missing. Fresh bindings, census and both live
and snapshot rehashes passed. Evidence: `tmp/l4phase-integrated-validation.json`,
`tmp/l4phase-integrated-impl-census-report.json` and the post-census rehash report.
Gidney has 49 rows, 48 with implementations,
34 call-bound and 19/48
consumed. Rows without an implementation theorem: ['gApproxModexp'].
These counts do not prove complete recursive adequacy. Readouts, product preparation and
releases still require actual parent-row consumption. Conditional third-loop rows, repair A2
and the final Gidney outcome remain open. No source body, success bound or `.qppm` changed.


## Canonical coherent readout installed and freshly rebound, 2026-09-18

The strengthened conditional readout row is installed with its exact probability,
all-binder parsed gadget binding, arithmetic reset consumers and fourth-step row composition.
The installer preserved 17 replaced dirty files and installed
57 checked source paths. Circuit bodies, success bounds and all seven
readout resource expressions are unchanged. This strengthens the source interface; it does
not identify a new paper bug. The first-loop binder elaboration repair changes only a proof.

The maintained post-install source refresh passed 4919 jobs with
6499 clean, 764 dependency and
168 contract-use gates. Zero missing gates or changed hashes across
all 1510 aggregate inputs and all three metadata files. Evidence:
`tmp/readout-canonical-migration/canonical-installation/validation.json`.

The implementation census ran freshly before installation on these exact inputs;
their identity was rechecked after installation and source refresh. Historical source
bindings are excluded and nested source-binding namespaces are resolved. This is not
a second census run or a strict closure count. The fourth-step composition consumes
eleven supplied rows, but remaining recursive gaps and final paper outcomes stay open.
Zero of the three complete paper proofs are certified. No new paper checkpoint is claimed.
