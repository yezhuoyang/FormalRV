# Installing the checked A2 candidate without obsolete source pins

This is a migration inventory, not a completed checkpoint. The candidate's complete
conditional semantic row and closed parent-cell transition are checked. The canonical
`Gidney2025.prog` is still unchanged. The missing readout vent remains a transcription
repair; no additional paper defect is inferred from the migration work below.

The candidate is the eleven-statement body in
`tmp/loop3-a2-conditional-draft/candidate.txt`, with SHA-256
`1c2e50f68276aa2c44c0e1a7115e506c9551ef6aa3060c1b7d7da7e43a2ba953`.
Its new conditional row preserves the half weight, wrap phase, and spectator scope.
The actual body lowerer uses `G + 44`; the call-site lowerer is checked at `G + 45`.
These are explicit proved fuel choices, not assertions of minimal fuel.

## Dependencies that must move together

1. `Resource/Loop3.lean` mixes the two modular-add leaf price theorems with the
   old third-step body and price. The candidate cost proof imports those leaf facts.
   Extract those facts before making the resource column depend on the new body;
   otherwise the candidate resource proof and its intended replacement form an
   import cycle. Add the vent's `cxTable` term to the Clifford ledger and propagate
   it through the parent resource formulas. Recheck all five resource axes.

2. `HoareLoop3LookupContract.lean` combines useful `StepLayout` geometry with an
   actual source pin saying the third statement is a `lookupPP` call. That pin
   becomes false: the repaired body has separate product and table statements,
   followed later by its readout, vent, and release. Extract the geometry and its
   guard proof from that obsolete call binding. Do not count the old lookup call
   theorem as coverage or consumption of the new body.

3. `HoareLoop3AdderReadout`, `HoareLoop3AddBackHandoff`, and the old middle/step
   modules mix arithmetic definitions with source positions and record bases.
   The repaired subtraction starts at `cb`; its readout starts at `cb + ell`;
   its release starts at `cb + 2*ell + 1`. The add-back base and total scratch end
   still agree with the old arithmetic expressions, as proved by
   `HoareLoop3A2Parameters.old_back_base`. That equality does not identify the
   earlier old and new record allocations. Keep the actual new lowerings.

4. `HoareLoop3StepWriters.common` and its membership lemmas remain useful writer
   algebra, but its `source_fields` theorem identifies the old basis-only row.
   Separate that algebra from the old assertion pin. The new row is supplied by
   `HoareLoop3A2Family`, `HoareLoop3A2PostFamily`, and their exact parsed shapes.
   Similarly, `HoareLoop3StepValue` needs the arithmetic result definition, not
   the old eight-statement step binding. Cut that import before installing the
   new step theorem, so the value lemma cannot import its own consumer.

5. `HoareLoop3OperandCall` currently extracts a cell step from the old `blockAt`.
   Its replacement is `HoareLoop3A2Consume.cells`, closed by
   `HoareLoop3A2ClosedCells.cells`, with a separately checked actual-call lowering.
   Update `HoareLoop3StepUse`, inner/outer invariants, and their dependency gates
   to follow this consumption path. Supply the new `top <= rslot` guard from the
   real caller layout and bind the context record base explicitly. Update the
   guard's admitted-layout witness as well. Do not preserve an old source row by
   hard-coding its former assertions as a replacement spec.

The existing coherent semantic row already uses the candidate's own definition
table. The closed cell consumer has verified use of its SourceRow premise and
both readings. The complete coherent parent still needs the source-authored,
parameter-dependent collection of wrap and swap-readout records documented in
`GidneyThirdLoopConditionalRecordSet_2026_09_17.md`, plus their actual reverse
consumers. The basis readout probability row must not be generalized to arbitrary
coherent inputs while retaining a false unconditional uniformity claim.

After installation, force source-aware regeneration with `scripts/build/build_hoare.py`,
run one aggregate build at a time, freeze and rehash the complete import closure,
run fresh source bindings and the implementation census, and update the validation
ledger, status, and gap map. Until then these checked candidate modules remain
outside the canonical census and do not advance the all-paper completion claim.

## Staged dependency extraction, continued 2026-09-17

The isolated migration stages are `tmp/a2-core-migration` and `tmp/a2-resource-cut`.
They preserve declaration names and existing theorem statements while separating
pure argument syntax, arithmetic, placement, writer algebra and state definitions
from old source-position pins. Canonical source files have not been replaced.

The resource dependency needs a second cut beyond extracting the modular-add
leaf prices: `HoareLoop3A2Cost` must depend on parsed circuit syntax rather than
the semantic lowering module. The table circuit constructors and third-step
argument environment therefore move to syntax-only modules. The former numerical
cost vector is copied as `l3StepCoreCost`; it is an arithmetic expression, not an
old assertion or a replacement specification. The candidate adds the explicit
vent's cost and keeps its parsed five resource obligations.

The first aggregate refactor check exposed an indirect import in
`HoareLoop3CopyState`: it needs the copy-pair source binding explicitly. This is
a refactor error, not a circuit or paper bug. Another dependency path runs from
the new forward row through shared fourth-loop facts and the reverse third loop
back to `HoareLoop3StepCall`. The reverse lowering uses shared copy geometry,
not the old forward-step theorem; its imports must name that geometry directly.

New drafts connect the actual parsed parent call to the closed conditional row,
prove preservation of outside cells through all eleven statements, and price
the actual substituted call in an arbitrary caller environment. These drafts
are not validation evidence until their normal module builds and dependency
gates pass. In particular, none advances the canonical implementation census.


## Isolated A2 migration check: call-cost-check1, 2026-09-17

Normal Lean 4.29.1 validation passed for HoareLoop3A2CallCost:
3728 jobs, 412 frozen source inputs, and three build metadata files.
All declared closure gates were found: 1457 clean,
8 dependency and 0 use gates. No frozen input or
metadata changed. The source archive and report are under
`tmp/a2-core-migration/call-cost-check1`. These counts cover all gates in the
import closure, not only gates selected for an earlier checkpoint.

All 1376 canonical aggregate inputs and three build metadata files rehashed
unchanged. This check concerns uninstalled migration work. It does not change
the canonical census or claim a new paper checkpoint. The earlier aggregate
refactor run failed on a missing direct copy-pair import and was stopped after
that failure was shown to block both new semantic targets; its log, input
manifest and failed validation are preserved in `aggregate-check1`.

Canonical A2 source/resource/caller installation, the coherent parent's indexed
conditional records, readout contract/outcome use, reverse phase consumption,
complete recursive coverage/use and final paper outcomes remain open.


## Parent integration drafts, 2026-09-18

The isolated staging set now contains 58 Lean paths. New drafts carry the
repaired conditional step through the complete inner-state handoff, inner
modular-product range, outer modular-power range, and the actual parsed parent
body. The parent draft binds its own parsed `gLoop3` row from the candidate.
Its claim remains the existing basis-support contract; this does not assert
the stronger coherent parent or dispose of the deferred masks needed there.

The new frame draft preserves outside cells directly. The inner handoff thus
uses the actual supported input and that frame without the old arithmetic
scratch-frame adapter. Fuel choices are explicit: step call G+45, inner range
G+46, outer iteration G+47, outer range G+48, and complete body G+52. These are
sufficient proof choices awaiting validation, not minimal-fuel claims.

Source-preserving import cuts separate initialization and swap/readout syntax
from the old forward-step proof. The outer argument environment moved unchanged
to `HoareLoop3OuterSyntax`; old users retain its original qualified name.
The static graph for the new parent draft contains 822 Lean modules and does
not import the old forward-step semantic modules. This graph check is not
Lean validation, recursive contract coverage, or an implementation census.
The staged new modules satisfy the 100-character line limit.

`parent-frame-check2` remains the only owned active build. Its 833 frozen inputs
have not been edited; the additional parent drafts are outside that frozen
closure. No new theorem in these drafts is recorded as checked yet. Canonical
source installation, the five-axis resource migration, aggregate validation,
fresh bindings and census, the indexed conditional parent specification, and
reverse phase consumption remain pending.


## Resource migration details still to apply

`HoareLoop3A2ResourceArguments` is a new unvalidated adapter matching the
resource ledger's thirteen-expression call interface. It reuses the checked
actual-call proof and evaluates every argument in the caller environment.
Its result is `l3StepCoreCost + { cliff := cxTableN(2*w3, ell+1, tOff) }`.
It imports no `Resource.Loop3`, so the future canonical ledger can consume it
without importing itself.

The resource step's old G+32 floor becomes the proved G+45 floor; the parent
call's old G+40 floor becomes G+53. The new semantic parent body uses G+52,
so its corresponding call also uses G+53. `Resource.OnePrime` currently
spends its extra 13 units on `gLoop3_elab_cost_gen`; those units can be moved
to the updated callee floor without increasing the enclosing floor, subject
to the actual rebuild. These are elaboration-fuel changes, not resource costs.

The canonical `cliffL3Step_app_value` must evaluate the new outer addition,
using its existing expression proof for the old summand and `cxTable_app_value`
for the vent. All five parsed resource keys must be rechecked. The existing
candidate-only `A2Resource.old_lookup` and split against the old canonical
formula become obsolete after installation; replace them with direct bindings
to the repaired canonical definitions. Do not add the vent twice to an already
repaired `l3StepCost`. Numeric witness prices and their explanations must also
be recomputed from the repaired parse.


## Parent integration check in progress, 2026-09-18

The frozen `parent-frame-check2` run finished with only two mechanical Frame
errors. The new parent call, intended modular contribution, conditional semantic
row and five-axis resource targets compiled. The run is recorded as failed,
with all 833 inputs and three metadata files unchanged; it is not a checkpoint.

The Frame repair supplies the actual constant-adder width and record base, and
reduces the vent-width abbreviation. A separate read-only Lean check accepts
all six clean and two dependency gates. The normal `parent-contract-check1`
run now checks the complete basis-support parent, semantic row, call resources
and thirteen-argument resource adapter, using 855 frozen inputs and 61 staged
paths. Its result is still pending. No canonical source or census has changed.

Uninstalled resource drafts in `tmp/a2-install/prepared` add the actual vent
cost and propagate the step call's proved fuel from 32 to 45 and the parent's
from 40 to 53. They are not yet validated; source-aware rebuilding and all
canonical bindings remain required. Complete coherent parent records, reverse
phase use, final outcomes and full recursive coverage/use remain open.


## Isolated A2 migration check: parent-contract-check3, 2026-09-18

Normal Lean 4.29.1 validation passed for HoareLoop3A2ParentContract, HoareLoop3A2Semantic, HoareLoop3A2CallResource, HoareLoop3A2ResourceArguments:
4253 jobs, 855 frozen source inputs, and three build metadata files.
All declared closure gates were found: 3645 clean,
412 dependency and 65 use gates. No frozen input or
metadata changed. The source archive and report are under
`tmp/a2-core-migration/parent-contract-check3`. These counts cover all gates in the
import closure, not only gates selected for an earlier checkpoint.

All 1376 canonical aggregate inputs and three build metadata files rehashed
unchanged. This check concerns uninstalled migration work. It does not change
the canonical census or claim a new paper checkpoint. The earlier aggregate
refactor run failed on a missing direct copy-pair import and was stopped after
that failure was shown to block both new semantic targets; its log, input
manifest and failed validation are preserved in `aggregate-check1`.

Canonical A2 source/resource/caller installation, the coherent parent's indexed
conditional records, readout contract/outcome use, reverse phase consumption,
complete recursive coverage/use and final paper outcomes remain open.


## Installation drafts prepared after parent validation, 2026-09-18

Six unvalidated installation drafts are hashed in
`tmp/a2-install/draft-manifest.json`. They are separate from the frozen aggregate
check and have not changed canonical files. The resource drafts charge the
restored vent exactly once, update the sufficient call fuels, and replace the
candidate-versus-old-formula adapter with direct canonical source bindings.
The third-step Clifford witness is proposed to move from 164 to 188 (and from
166 to 190 for modulus 7); these proposed numeric proof statements still need
the source-aware canonical build. The five resource keys are retained.

The guard drafts give the actual parent step context `top = recBase`, add the
same clause to its value environment, and prove `recBase <= slot(j,k)` at every
executed call. The anti-vacuity witness explicitly sets `top = 0`. This is the
step-only context: it does not solve the earlier swap-band origin obligation
for the future coherent parent. These drafts must be installed with the
source-authored `top <= rslot` guard and checked together; none is an assumed
layout or a weakened source requirement.

The next fresh census runner is `tmp/refresh_a2_refactor_census.py`, which uses
the verified aggregate source mapping and rehashes its archive, providers,
snapshot and metadata. Run it only after a successful aggregate report.


## Prospective complete migration inventory, 2026-09-18

The unvalidated installation inventory now contains 110 Lean paths, including
23 compatibility imports for modules whose old source-position proofs cannot
survive the repaired body. The replacement proofs and extracted pure declarations
are imported instead. No source spec is removed; old validated proof files remain
in the archived pre-repair closure. These preserve module paths, not obsolete
theorem signatures about a different body.

`tmp/a2-install/changes.json` and `before.json` freeze the drafts and current
canonical providers. The prospective source-aware checker also targets all
compatibility modules during its final aggregate run. It always refreshes source
bindings and copies the candidate source only after preflight succeeds. Nothing
in this inventory has been installed into the canonical paper source.

The strict row audit lists all 134 specs, but its exact total of fully recursively
closed rows is still unknown. The 133 implementation-presence and 81 consumption
counts are not closure certificates. Current complete paper proof count remains
zero. See `StrictHoareClosureAudit_2026_09_18.md` for the row-by-row review inventory.


## Isolated A2 migration check: aggregate-check2, 2026-09-18

Normal Lean 4.29.1 validation passed for Hoare, HoareLoop3A2Call, HoareLoop3A2Semantic, HoareLoop3A2Resource, HoareLoop3A2ParentCall, HoareLoop3A2ParentIntended, HoareLoop3A2Frame, HoareLoop3A2CallResource, HoareLoop3A2ResourceArguments, HoareLoop3A2ParentContract:
4877 jobs, 1468 frozen source inputs, and three build metadata files.
All declared closure gates were found: 6392 clean,
725 dependency and 138 use gates. No frozen input or
metadata changed. The source archive and report are under
`tmp/a2-core-migration/aggregate-check2`. These counts cover all gates in the
import closure, not only gates selected for an earlier checkpoint.

All 1376 canonical aggregate inputs and three build metadata files rehashed
unchanged. This check concerns uninstalled migration work. It does not change
the canonical census or claim a new paper checkpoint. The earlier aggregate
refactor run failed on a missing direct copy-pair import and was stopped after
that failure was shown to block both new semantic targets; its log, input
manifest and failed validation are preserved in `aggregate-check1`.

Canonical A2 source/resource/caller installation, the coherent parent's indexed
conditional records, readout contract/outcome use, reverse phase consumption,
complete recursive coverage/use and final paper outcomes remain open.


## Isolated A2 migration check: record-collection-check1, 2026-09-18

Normal Lean 4.29.1 validation passed for RecordCollection:
3829 jobs, 424 frozen source inputs, and three build metadata files.
All declared closure gates were found: 1482 clean,
7 dependency and 2 use gates. No frozen input or
metadata changed. The source archive and report are under
`tmp/a2-core-migration/record-collection-check1`. These counts cover all gates in the
import closure, not only gates selected for an earlier checkpoint.

All 1376 canonical aggregate inputs and three build metadata files rehashed
unchanged. This check concerns uninstalled migration work. It does not change
the canonical census or claim a new paper checkpoint. The earlier aggregate
refactor run failed on a missing direct copy-pair import and was stopped after
that failure was shown to block both new semantic targets; its log, input
manifest and failed validation are preserved in `aggregate-check1`.

Canonical A2 source/resource/caller installation, the coherent parent's indexed
conditional records, readout contract/outcome use, reverse phase consumption,
complete recursive coverage/use and final paper outcomes remain open.


## Fresh source-preserving refactor census, 2026-09-18

The verified aggregate-check2 passed 4877 jobs over 1468 frozen inputs, with
6392 clean, 725 dependency and 138 use gates. The one initially missing gate
was an imported name resolved by Lean at its exact logged source location;
both the initial scan and its correction are preserved. No proof source changed.

Fresh source parsing, binding inventory and implementation census passed:
GE2021: 34/34 implementation presence, 23/33 use observed; CainXu2026: 51/51 implementation presence, 36/50 use observed; Gidney2025: 48/49 implementation presence, 22/48 use observed.
The census imports Audit.Hoare and excludes the additional candidate targets.
Its providers, snapshot, archive and metadata rehashed unchanged. The original
1376 canonical inputs also remain unchanged; the refactor is not yet installed.
Evidence: `tmp/a2-refactor-census-validation.json` and its linked reports.

These remain presence/citation counts, not full recursive closure counts.
No new paper checkpoint is claimed; A2 installation and the previously listed
coherent-parent, callee-use and final-outcome obligations remain open.


## Readout algebra and active A2 source check, 2026-09-18

The draft mask equals the clean-label indicator, and its amplitude sum equals
the sum restricted to clean labels (three clean gates). The authored parity sum
equals the existing readout phase (two clean gates and one dependency gate).
Numeric insertion into clean, distinct bit positions equals the maintained
`bandOverW` assignment (two audited theorems, standard axioms only). These are
read-only draft checks; source-definition evaluation, the full conditional
source proof and consumer migration remain open. No source spec is claimed closed.

The first prospective A2 resource build failed only on its draft import order.
The original failed provider was recovered and rehashed under
`tmp/a2-install/resource-check1/failed-source`. After the header fix, the entire
resource module passed a direct Lean check in `tmp/a2-resource-direct2.log`.
The combined source-aware aggregate is running as session19445 under
`tmp/a2-install/aggregate-check1`, with 1467 frozen inputs and 110 staged paths.
Do not edit those providers while it runs. Canonical source installation has not
occurred. After success, record the check and run `refresh_a2_install_census.py`
with a unique prefix before applying any canonical migration.


## Full channel through source rows; guarded A2 retry, 2026-09-18

`ReadoutGraphChannel.family` reconstructs the complete channel from all selected
conditional source rows. `ReadoutGraphReindex.row_on_superposition` combines the
caller's amplitudes over equal retained labels, then consumes that row on the
caller's own finite family. The combined read-only check passed 63 clean,
19 dependency and four contract-use gates. Implementation/channel shortcuts are
excluded by the dependency gates. Canonical caller migration remains pending.

The first source-aware A2 aggregate reached its end with one failing module:
`HoareLoop3Geometry` still projected the former last guard as a single clause.
The source's appended `top <= rslot` guard made that value a conjunction.
Splitting its final pair fixes the proof; a direct Lean check passed all seven
geometry gates. This is a Lean migration error, not a paper or source-spec error.
The failed 1467-input closure is archived byte for byte. All frozen input and
metadata hashes were unchanged; the 896 absent gates belong to failed/skipped
dependencies and are not counted as accepted checks.

The corrected aggregate is running under `tmp/a2-install/aggregate-check3`.
It reuses the prior source refresh only after checking unchanged source bytes,
metadata and the exact 53-module binding inventory. The aborted check2 was a
preflight inventory matcher error: it also matched three later diagnostic names;
it changed no source binding and ran no build. The matcher now reads only the
declared initial inventory. No canonical source installation or new checkpoint
has occurred. Fresh census remains required after a successful aggregate.


## A2 parent-origin normalization repair, 2026-09-18

The repaired-source aggregate-check3 completed with one failing module:
`HoareLoop3Layout.step_requires` needed the existing definition
`values v j k "top" = v "recBase"` exposed to its final inequality proof.
The direct repair passed three clean gates and one dependency gate. It changes
no source premise, circuit or bound; it is a Lean migration normalization error.

All 1467 failed inputs and three build metadata hashes stayed unchanged. The
complete failed closure was archived before applying the checked repair to its
staged provider. Its 118 missing gates belong to failed or skipped dependencies,
not accepted proofs. Aggregate-check4 is running with the same checked 53-module
source-binding inventory. Canonical source installation remains pending.


## Repaired-source snapshot check: aggregate-check4, 2026-09-18

The canonical-path A2 draft passed source-aware Lean 4.29.1 validation for
Hoare, HoareLoop3AdderReadout, HoareLoop3AddBackHandoff, HoareLoop3Arithmetic, HoareLoop3ArithmeticFrame, HoareLoop3Contract, HoareLoop3CopyContract, HoareLoop3CopySequence, HoareLoop3CopyState, HoareLoop3InnerHandoff, HoareLoop3InnerInvariant, HoareLoop3LookupArithmetic, HoareLoop3LookupContract, HoareLoop3Middle, HoareLoop3OperandCall, HoareLoop3OuterInvariant, HoareLoop3State, HoareLoop3Step, HoareLoop3StepCall, HoareLoop3StepContract, HoareLoop3StepFrame, HoareLoop3StepUse, HoareLoop3StepWriters, HoareLoop3TableAgreement: 4877 jobs, 1467 frozen inputs,
6337 clean gates, 696 dependency gates and 138 use gates.
No gate, source hash or metadata hash was missing or changed. Evidence and the
source archive are in `tmp/a2-install/aggregate-check4`. The canonical shared source
remains unchanged, with all 1376 previous aggregate inputs rehashed.

This verifies the named targets against the repaired source in isolation. It is
not a new paper checkpoint or a count of recursively closed specs. Fresh census
and canonical installation are still required; the named targets above determine
the scope of this completed aggregate validation.
The coherent parent's indexed records, coherent readout contract use, reverse
correction consumption and final outcomes remain open.


## Fresh repaired-source A2 census, 2026-09-18

The isolated repaired-source aggregate and fresh parsing/binding/census checks
passed. Census: GE2021: 34/34 implementation presence, 23/33 use observed; CainXu2026: 51/51 implementation presence, 36/50 use observed; Gidney2025: 48/49 implementation presence, 22/48 use observed. Evidence: `tmp/a2-install-census-validation.json`.
All 1467 aggregate providers, archived sources and
snapshot sources rehashed unchanged; the 1376
prior canonical inputs remain unchanged before installation.

These are implementation-presence and observed-use counts. They do not certify
complete recursive closure of any counted row. The exact totally closed count
remains uncertified, and zero of the three full paper proofs are complete.
Canonical installation and the post-installation source refresh remain pending.


## Canonical A2 installation started, 2026-09-18

The validated repair is now copied into the shared tree: 111 checked paths,
including the canonical `.prog`, with all 39 replaced dirty paths archived
byte for byte under `tmp/a2-install/canonical-installation/before`. The fresh
repaired-source census passed and all frozen hashes remained unchanged.
The mandatory post-install source refresh is running in session19213; its log
is `tmp/a2-install/canonical-installation/source-refresh.log`. It is the sole
owned cache-mutating build. Do not start the normal readout-module build yet.

After successful completion, run `tmp/record_a2_canonical_installation.py` to
verify every expected gate and rehash the complete closure. Then the normal
readout build can run using `tmp/build_readout_graph_normal.py --round normal-check1`.
Its current default package is `tmp/readout-graph-modules4`: 25 modules including
the actual call-site bindings. The latter passed the combined read-only check10
with 106 clean, 34 dependency and eighteen use gates. None of these readout
modules or the coherent readout source candidate is installed canonically yet.


## Canonical A2 repair installed and freshly rebound, 2026-09-18

The checked A2 transcription repair is now installed with its source resource,
lowering, conditional step and basis-parent consumption proofs. The installer
preserved all 39 replaced dirty files and installed
111 checked source paths without touching `.qppm`.
The maintained source-refresh build then passed 4877 jobs with
6337 clean, 696 dependency and
138 use gates, zero missing gates and unchanged hashes for
all 1467 aggregate inputs and all three build metadata files.

The fresh implementation census ran immediately before installation against
these exact repaired-source inputs. Their complete identity was rechecked after
installation and refresh; this does not claim a second census run. Evidence:
`tmp/a2-install/canonical-installation/validation.json` and its linked census.

The coherent third-loop parent, canonical coherent readout migration, complete
recursive callee use and final paper outcomes remain open. The exact totally
closed spec count is still uncertified; zero of the three full paper proofs are
complete. This records an installed repair, not a new full-paper checkpoint.
