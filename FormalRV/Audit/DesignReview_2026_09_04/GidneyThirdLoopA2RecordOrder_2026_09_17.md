# A2 needs its local records in measurement order

The original A2 design moved product release after the lookup readout while retaining
the original record positions. A check of the exact whole-file candidate through the
actual `Exercise.Parser.parseChecked` refuses it: the first measurement owned by
`gLoop3Step` starts at `cb+2^(2*w3)-2*w3-1`, instead of the unit's own `cb`.
This is a design-plan error found before installation. The missing lookup-readout vent
itself remains the previously documented transcription omission, not a new paper bug.

Let `L = 2^(2*w3)-2*w3-1`. The accepted candidate assigns these local bands:

| Statement | First record | Width |
|---|---|---|
| `gidneyModAddSub` | `cb` | `ell` |
| `mxDescending` | `cb+ell` | `ell+1` |
| readout-controlled ANF Z gates | read `cb+ell+b` | no new records |
| `powerProductRelease` | `cb+2*ell+1` | `L` |
| `gidneyModAddBackRec` scratch | `cb+L+2*ell+1` | `ell` |
| persistent wrap reading | `rslot` | `1` |

The add-back base is the existing `cb+2^(2*w3)-2*w3+2*ell`.
The scratch endpoint remains `cb+2^(2*w3)-2*w3+3*ell`. Thus the next step,
outer swap-readout locations, persistent flags and caller extents do not need to move.
The local subtraction/readout/release handoffs and their proofs do need the new positions.
The Clifford resource formula still needs the additional ANF Z-gate count; parser
acceptance establishes neither this price nor semantic correctness.

Preflight evidence is in `tmp/loop3-a2-layout-probe/`:

- `baseline.txt`: canonical source copied unchanged; both program parsers and spec parser accept.
- `documented.txt`: original A2 recipe; grammar and specs accept, checked program parser refuses.
- `retimed.txt`: record order above; grammar, checked program parser and spec parser accept.
- `inputs.json`, `preflight.json`, `check2.log`: candidate hashes and complete checker output.

The candidate files retain the existing basis specification and resource expressions.
They are deliberately only a layout preflight, not a proposed completed source migration.
Canonical `Gidney2025.prog` is unchanged by this experiment; A2 remains unapplied.
Install A2 only together with its coherent conditional step row, actual source lowering,
child-row consumption and resource proof, followed by source-aware aggregate validation.


## Conditional step candidate preflight, 2026-09-17

`tmp/loop3-a2-conditional-draft/candidate.txt` combines the retimed A2 body with a
spectator-scoped `forall m < 2, forall alpha` step. Its output retains the exact half
weight and the wrap-dependent sign from the canonical conditional add-back row. The
candidate adds `cxTable(2*w3, ell+1, tOff)` to the Clifford expression. No table law is
needed for the direct ANF vent beyond the table expression already used by the lookup.

The candidate uses `given c[rslot-top, rslot+1-top) = m`. Since the gadget declares
`q: top`, it explicitly requires `top <= rslot` so the relative endpoint does not
underflow. This is a proposed placement guard for the new conditional assertion;
it is not an installed source repair or a newly identified paper defect. Callers must
derive it from their own authored guards during the migration.

The actual checked program parser and spec parser accept the candidate. Lean proves
its parsed requires at three concrete layouts (`w3=1,2,3`) and pins its condition AST.
The maintained `elabAt` and `Circ.cost?` agree with the expected added Z counts on
all nine combinations of those widths and zero/dense/alternating ANF tables. Each
sample is ground and stable at fuel 64 and 80; T, Toffoli, rotation and measurement
counts are unchanged in those samples. No replacement spec evaluator is used.

Evidence: `tmp/loop3-a2-conditional-draft/preflight.json`, `parse1.log` and
`guard-cost3.log`. This is parser/admission/sample-cost evidence only. The general
resource theorem, coherent channel, callee consumption, source binding and parent
migration remain open. The canonical `.prog` is unchanged and A2 remains unapplied.

The general extra-Z count already has a maintained proof:
`Resource/Qft.lean`, `ResourceProof.gLoop1_vent_cost`. It states the `cxTableN` cost
for arbitrary table and record expressions after the numeric width arguments are
instantiated. The A2 resource migration should bind its parsed vent to that form and
reuse this theorem. It still needs the complete step's source binding and ledger sum;
the existing first-loop theorem alone does not validate the A2 candidate.


## Parsed candidate vent lowering, 2026-09-17

`tmp/HoareLoop3A2VentLowering.lean` extracts the seventh statement from the actual
parsed A2 candidate and proves its lowering to the maintained vent command, with
`w1=2*w3`, `D=ell+1`, `j=0`, `dlogBase=helpBase`, and physical readout base `cb+ell`.
The proof handles each table-controlled Z cell, the inner product loop, and the
record-controlled outer loop. All five clean gates and the dependency gate passed
in a read-only Lean 4.29.1 check. Evidence:
`tmp/loop3-a2-conditional-draft/vent-lowering-validation.json`.

This is a binding to the candidate text, not to the canonical `.prog`. It does not
establish the full step channel, its conditional row, or the symbolic resource
ledger. A2 remains unapplied; the source-aware aggregate is still running.


## Checked A2 semantic handoffs, 2026-09-17

`HoareAnfReadoutVent.lean` proves the ANF vent on arbitrary finite coherent families
and its exact cancellation of the lookup X-readout phase, including the original
branch factor `(1/2)^D`. `HoareLoop3A2ArithmeticLabels.lean` proves the measured
subtraction/readout handoff to the conditional add-back input, retention of those
facts by the product-release label action, and conversion to the canonical cell
premises. These use existing lowered actions and allow spectator correlations.

Both modules passed read-only Lean 4.29.1 checks: eleven clean gates and three
dependency gates in total. The failed drafts are preserved; the final cancellation
proof explicitly derives `ppBase <= mxBase` before its arithmetic tactics.
Evidence: `tmp/a2-semantic-helpers-validation.json`.

The helpers are installed outside the running aggregate closure and await normal
builds and composition into the actual third-step row. They do not install A2,
prove the canonical third-step contract, or close recursive use.


## Checked composed cleanup and add-back consumption, 2026-09-17

`HoareAnfReadoutRelease.channel` now composes readout, ANF vent and product release
into their exact `(1/2)^(D+releaseWidth)` scratch-record mixture with no lookup phase
remaining. `HoareLoop3AddBackFamily.row_on_labels` consumes the canonical conditional
add-back row on arbitrary parent labels satisfying its cells, retaining spectator
correlations, the wrap phase and the half weight. `RecordMixtureConsume.row_on_sum`
consumes supplied conditional rows on each explicitly weighted mixture component,
preserving classical reconstruction and the selected marginal.

These three helpers passed read-only checks with four new clean gates, three
dependency gates and two use gates. The cleanup bootstrap also rechecked all six
ANF-vent lemmas under their unchanged namespaces. Evidence:
`tmp/a2-composition-helpers-validation.json`. They are installed outside the current
aggregate closure and await normal builds. The canonical third-step source row,
A2 installation and complete recursive use remain open.


## Conditional add-back after forgotten records, 2026-09-17

`HoareLoop3AddBackMarginal` proves structural avoidance for the actual placed
add-back command, then consumes the canonical conditional source row on a retained
coherent state or an explicitly weighted mixture. Earlier discarded records need
only have the promised marginal; no distribution or independence is assumed.
Full classical reconstruction comes from the actual final record measurement for
arbitrary incoming matrices. The branch retains its exact half weight and wrap phase.

A read-only Lean check passed four new clean gates, three dependency gates and two
contract-use gates; the bootstrap also rechecked the unchanged family adapter.
Evidence: `tmp/l3-addback-marginal-validation.json`. This eighth installed helper is
outside the running aggregate and awaits a normal build. The full third-step source
row and A2 installation remain open. No canonical source or frozen input changed.


## Live lookup and conditional arithmetic handoff, 2026-09-17

`HoareAnfLookupPrefix` consumes the actual power-product row before the inline ANF
table, proves its coherent channel from the lowered table body, and identifies the
loaded word and retained product tree. `HoareLoop3A2LoadedHandoff` proves that these
labels supply the measured subtraction/readout and conditional add-back inputs,
including the address and tree facts needed by the vent and product release.

The read-only check passed twelve new clean gates, four dependency gates and one
use gate, plus the five clean/two dependency gates of the unchanged arithmetic-label
helper. Evidence: `tmp/l3-loaded-handoff-validation.json`. A missing `noncomputable`
marker and a missing section-variable inclusion were mechanical draft errors; their
failed logs remain. The ten installed helpers are outside the active aggregate and
await normal builds. Neither A2 nor the full conditional third-step row is installed.


## Subtraction row in label-action form, 2026-09-17

`HoareModAddSubActionConsume.row_on_action` consumes the actual placed coherent
subtraction row and identifies its retained output with the existing `addAct`.
Its pointwise proof uses the read, target-sum, carry and outside-wire facts. It
does not invoke the lowered arithmetic channel or infer a scratch distribution.
Two clean gates, one dependency gate and one contract-use gate passed read-only.
Evidence: `tmp/mod-add-sub-action-validation.json`. The first draft's implicit
`testBit_bitWord` arguments inferred the wrong indices; the retry supplies them.

Eleven installed helpers now await normal builds outside the active aggregate.
They are not a canonical third-step source-row proof. A2 remains unapplied.


## Subtraction through corrected cleanup, 2026-09-17

`HoareAnfSubCleanup.subtraction_row_transport` consumes the actual subtraction row
through the following readout, ANF vent and product release, commuting past precisely
the earlier subtraction records. `cleanup_marginal` forgets the proved normalized
cleanup mixture and leaves the coherent core needed by the conditional add-back
consumer. Full earlier record distributions are not assumed. `branch_zero` identifies
the cleared core with the zero-readout label when its record band was fresh.

The exact-body check passed five new clean gates, two dependency gates and one use
gate, with the unchanged helper bodies also rechecked. Evidence:
`tmp/anf-sub-cleanup-validation.json`. The sole draft error was a rewrite through
an opaque command abbreviation; explicitly changing its type fixed it.
This twelfth installed helper awaits a normal build outside the aggregate. The
readout and release source rows still need consumption in this generic cleanup;
the full third-step source row and A2 installation remain open.


## Symbolic candidate vent cost, 2026-09-17

The actual seventh statement extracted from the parsed A2 candidate now has a
symbolic cost proof for arbitrary parameters and tables: exactly
`cxTableN(2*w3, ell+1, tOff, Tanf)` Clifford cost, with the other cost axes zero.
It reuses the maintained resource interpreter and proved first-loop vent price.
The two new clean gates and dependency gate passed; the exact lowering's five
clean gates and dependency gate were also rechecked. Evidence:
`tmp/loop3-a2-conditional-draft/vent-cost-validation.json`.

The first dependency check named a reflexive syntax equality eliminated from the
proof term. The corrected gate checks the retained elaboration equality and resource
theorem. Both attempts remain recorded. This is candidate-only evidence; the full
step's symbolic resource column and conditional source row are still open. A2 is
not installed, and no success bound changed.


## Product release with arbitrary spectators, 2026-09-17

`HoareProductSpectatorConsume` polarizes the canonical product-release row and
frames each resulting pair by independent ket/bra spectator operators through the
actual command. `HoareProductSpectatorAction.release_on_action` uses that result
for arbitrary finite coherent label families. Only the release's own record band
must be fresh; future spectators are preserved with all correlations. The bounded
spectator scope of the existing source row is sufficient through this proved frame
rule and is not silently interpreted as full-device scope.

The two helpers passed eight clean, four dependency and three contract-use gates,
and the four existing `BasisSpectator` gates were rechecked. The first action check
had one mechanical implicit-argument error at `List.nodup_range`; its failed file
and log remain. Evidence: `tmp/product-spectator-validation.json`.

These helpers remain outside the running aggregate and await normal builds. No
canonical source changed, A2 remains unapplied, and the full third-step row and
readout outcome obligations remain open.


## Cleanup consumes the product-release row, 2026-09-17

`HoareAnfCleanupConsume` first derives the corrected readout marginal by forgetting
the proved normalized branch sum. It then consumes the canonical product-release
row on the coherent core and transports this result through earlier readout records
using the actual command's locality. No full old-record distribution is inferred.
The clean proof gates and dependency gates explicitly exclude the raw release channel.

Two clean gates, two dependency gates and one contract-use gate passed read-only;
the bootstrap rechecked nineteen prior clean gates, six dependency gates and three
use gates. Evidence: `tmp/anf-cleanup-consume-validation.json`. The first draft needed
an explicit type change before rewriting through the parameter-environment wrapper;
its failure is preserved. This fifteenth helper is outside the current aggregate and
awaits a normal build. Readout source-row/outcome consumption, the complete third-step
source row and A2 installation remain open.


## Joint subtraction and release consumption, 2026-09-17

`HoareAnfArithmeticConsume.sub_cleanup_marginal` combines the measured subtraction,
lookup readout, ANF vent and product release into one retained-state transition.
Its contract-use gate verifies both `subrow` and `relrow`; its dependency gate
excludes the raw arithmetic and release channels. One clean, one dependency and
one use gate passed, along with the twenty-eight prior clean/eleven dependency/six
use gates in the exact-body bootstrap. Evidence:
`tmp/anf-arithmetic-consume-validation.json`.

The first draft incorrectly treated the release-width identity as a solved
subtraction, omitted a useful explicit separation inequality, and tried changing a
conjunction into its first component. These mechanical errors were corrected and
the failed evidence retained. This sixteenth helper awaits a normal build outside
the aggregate. Conditional add-back composition, readout source/outcome use, the
full third-step source row, A2 installation and final paper outcomes remain open.


## Physical graph-readout probabilities, 2026-09-17

`HoareXReadoutPhysicalWeights` proves exact branch weights for normalized coherent
families even when different family indices name the same physical basis label.
`HoareXReadoutGraphRetain` supplies the required physical-label criterion when the
measured word is a function of a disjoint retained address. The probability remains
exactly `1 / 2^W`; normalization comes from the existing `ValidState` definition.
Five new clean gates and five dependency gates passed, with four prior clean gates
and three dependency gates rechecked. Evidence: `tmp/xreadout-physical-validation.json`.

These are mathematical helpers, with no source-row binding or contract-use claim.
The legacy prepared outcome predicate over all unnormalized amplitudes is a separate
obligation; these lemmas do not prove that predicate. No normalization syntax, outcome
bound, canonical source or circuit changed. Both helpers await normal builds outside
the active aggregate. The full third-step source row and A2 installation remain open.


## Four-row middle composition and conditional uncopies, 2026-09-17

`HoareAnfMiddleConsume.middle` proves the live product preparation, inline table,
subtraction, readout, ANF vent, product release and conditional add-back on arbitrary
finite coherent families. Its proof consumes all four supplied source rows: product
preparation, subtraction, release and add-back. `HoareAnfLoadedCore` derives the input
handoff from the original clean bands. The selected branch keeps its exact half
weight and wrap phase. `HoareCascadeConditionalConsume.row_on_selected` carries such
a retained branch through a following cascade using its source row and the supplied
preceding marginal; no old scratch distribution is inferred.

The four helpers passed thirteen clean, four dependency and three contract-use gates.
The complete exact-body check also rechecked fifty-six earlier clean gates,
twenty-three dependency gates and twelve use gates. Evidence:
`tmp/anf-middle-consume-validation.json`. Mechanical draft errors involved a reserved
Lean name, parameter wrappers, an explicit positivity consequence and a gate namespace;
failed versions and logs are retained. No unchecked draft was installed.

These helpers await normal module builds outside the active aggregate. They are not
the canonical third-step row. Readout source/outcome consumption, complete parsed
wrapper binding, A2 source/resource migration, the conditional parent and reverse
phase agreement remain open. A2 is unapplied and no success bound changed.


## Whole A2 candidate lowering, 2026-09-17

The actual parsed eleven-statement candidate now lowers to the composed maintained
commands. Six elaboration equalities identify every candidate callee with its canonical
implementation. These are circuit equalities, not a source-presence census. The whole
body proof cites all eight statement-lowering lemmas. Twenty-one clean gates and two
dependency gates passed with unchanged source hashes. Evidence:
`tmp/loop3-a2-conditional-draft/whole-lowering-validation.json`.

The first draft needed one closing parenthesis and explicit reduction of the two
embedded commands. Fixed arities were necessary for the two arithmetic call equalities;
arbitrary argument lists blocked definitional evaluation. Failed checks remain recorded.
This evidence is for the text candidate only. The canonical third-step row, full resource
column, coherent source-family binding and readout source-row consumption remain open.
A2 remains unapplied; the canonical circuit and success bounds are unchanged.


## Coherent prefix copies and conditional uncopies, 2026-09-17

`HoareLoop3CoherentCopies` consumes the coherent cascade rows in both prefix copies,
proves the resulting address equals the source's packed XOR for arbitrary initial
address, and consumes both suffix rows on the selected retained marginal. The suffix
preserves the branch weight and record classicality; it assumes no discarded-scratch
distribution. Eleven new clean gates, two dependency gates and two use gates passed.
Evidence: `tmp/l3-coherent-copies-validation.json`.

Failed drafts required explicit reduction of Boolean parameter branches, complete
type changes on both sides of equalities, and avoiding the reserved token `avoids`.
All failed logs remain. This helper awaits a normal build outside the aggregate.
Its statements are not a complete third-step row: middle/source-family identification,
readout contract consumption and the canonical A2 migration remain open.


## Complete candidate body resource column, 2026-09-17

`HoareLoop3A2Cost.body_cost` proves the exact vector for the actual parsed eleven-statement
candidate. `HoareLoop3A2Resource.column` binds that vector to all five resource keys read
from the candidate's QParamSpec row. The vector is the previous third-step vector plus
`cxTableN(2*w3, ell+1, tOff, Tanf)` Clifford cost. Every other axis and every success bound
is unchanged. The proof uses the maintained cost traversal and proves agreement and
closure of the unchanged source definitions before transferring their value lemmas.
Forty-four clean and seven dependency gates passed. Evidence:
`tmp/loop3-a2-conditional-draft/resource-column-validation.json`.

Failed attempts are retained: the first check encountered an import temporarily absent
during the aggregate rebuild; subsequent drafts needed a terminal True proof and explicit
definition-environment congruence. Same-file reflected constants required explicit unfolding
rather than generated simp equations. These were proof/build issues, not paper bugs.
The missing ANF vent remains the documented transcription omission.

This closes the candidate BODY resource column only. The substituted call wrapper,
canonical source migration and changed parent resource consumers still need integration.
The coherent source-family binding and readout source-row consumption also remain open.
A2 is not installed and no complete-paper or census milestone is claimed.


## Retained-address restoration, 2026-09-17

`HoareLoop3RetainedAddress` proves pointwise preservation through the actual live
lookup, subtraction, cleared readout, product release and conditional add-back labels.
The final two cascades restore the original address whenever the middle preserves the
copied address and control windows. The proof includes arbitrary spectator labels.
Four new clean gates and two dependency gates passed; the bootstrap rechecked thirty-six
prior clean gates, ten dependency gates and five use gates. Evidence:
`tmp/l3-retained-address-validation.json`. The first check passed every proof but found
a missing `noncomputable` annotation on the retained-label abbreviation; it is preserved.
This helper awaits a normal build and does not establish the canonical third-step row.


## Parsed candidate input family, 2026-09-17

`HoareLoop3A2Family` binds the candidate's actual input assertion to its five
source-authored sums, including the full-dimension spectator word. The maintained
writer semantics gives its exact finite-family vector and density. Five clean
gates and one dependency gate passed with unchanged candidate and proof hashes.
Evidence: `tmp/loop3-a2-conditional-draft/family-validation.json`.

The first draft had a Band constructor name, line-broken field notation and an
incomplete fallback assertion; the failed check is preserved. These were proof
draft errors, not transcription or paper defects. Pointwise admission, the full
conditional source row, readout contract use and canonical A2 integration remain
open. This text-candidate result is not a paper checkpoint or normal module build.


## A2 helper closure validated, 2026-09-17

The 24 prepared helper modules passed their normal module build in
4185 jobs. Their exact closure contains 786 frozen
inputs; live, snapshot, archived sources and build metadata agree. All
93 owned clean gates, 38 dependency gates and
18 contract-use gates were found accepting. Evidence:
`tmp/addback-migration/a2-helpers-validation.json`; archive:
`tmp/a2-helpers-validated-closure`.

This validates helper modules outside the paper aggregate. It is not a new paper
checkpoint or a proof of the canonical third-step row. The previous source-aware
aggregate and its fresh census remain the recorded source checkpoint. The remaining
work includes binding the full corrected step, readout source/outcome consumption,
source and resource migration for A2, the conditional parent record representation,
reverse-loop phase agreement, complete recursive use and final paper outcomes.
No canonical source, success bound or `.qppm` changed in this helper validation.


## Candidate input admission, 2026-09-17

The parsed candidate's five-index spectator family now supplies all pointwise
preconditions of the coherent third-step channel: controls, the packed XOR address,
clean product and helper rails, flag, scratch records and persistent record.
`HoareLoop3A2Input`, `Contexts`, `Admission` and `WorkAdmission` use the maintained
writer interpretation and the existing source layout. Eighteen new clean gates
and four dependency gates passed; the combined input bundle has 23 clean and
five dependency gates. Source hashes agree with the frozen archive.
Evidence: `tmp/loop3-a2-conditional-draft/admission-validation.json`.

Failed drafts exposed list-association and zero-bit simplification mistakes in
the proof scripts. They are preserved and are not paper or transcription bugs.
This is a read-only candidate check, not a normal module build or paper checkpoint.
The conditional output binding, readout source/outcome use, canonical A2 migration,
parent record-set representation and final paper outcomes remain open.


## Candidate coherent channel and exact output envelope, 2026-09-17

`HoareLoop3A2Parameters` and `HoareLoop3A2Channel` now compose the eleven actual
candidate statements. The selected branch has its exact half weight and wrap
phase, and the proof consumes the cascade, product, subtraction, release and
conditional add-back row hypotheses. The channel bundle passed 31 clean, five
dependency and one contract-use gates; ten clean, three dependency and one use
gates are new. The readout itself still uses its raw semantic lemma.

`HoareLoop3A2PostFamily` identifies the actual parsed output's five sums, nested
amplitude and phase multipliers, and square-root half scalar. `HoareLoop3A2Phase`
evaluates that source phase using the maintained lookup and bit definitions.
The output bundle passed 15 clean and three dependency gates, including seven
new clean and two new dependency gates. Both bundles and the candidate text
have hash-matching frozen copies. Evidence is under
`tmp/loop3-a2-conditional-draft/coherentChannel-validation.json` and
`conditionalOutputEnvelope-validation.json` in the same directory.

Failed checks are retained. They exposed temporary import ordering, arithmetic
normalization before command comparison, wrapper rewrite matching and a missing
noncomputable annotation. These are proof/build issues, not paper defects.
The copied address and every retained output writer still need full identification,
as do readout contract/outcome use, canonical A2 source/resource integration and
the parent conditional record collection. This is candidate evidence outside the
aggregate, not a normal module build, paper checkpoint or complete-paper claim.
The older RecordChannelFrame normal-build flag now points to its existing verified
24-helper closure. No canonical circuit, success bound or `.qppm` changed.


## Candidate prepared input to actual composed channel, 2026-09-17

`HoareLoop3A2Prepared.prepared` applies the coherent command to the actual parsed
candidate input. All family admission premises come from its source writer and
layout, and the forgotten record list is exactly the local scratch interval.
The five callee-row hypotheses remain consumed. The first check passed all
56 clean, 11 dependency and two use gates in the combined bundle, with two new
clean, one new dependency and one new use gate. Hashes match its frozen sources.
Evidence: `tmp/loop3-a2-conditional-draft/prepared-validation.json`.

Its result is the exact selected channel family, not yet the parsed output writer.
Output identity and footprint, readout source/outcome use, source/resource migration
for A2 and the conditional parent record set remain open. This read-only candidate
check is not a normal build, source checkpoint or complete-paper result.


## Candidate condition and retained output facts, 2026-09-17

The actual candidate guard now supplies StepLayout and the non-underflow condition
for `given c[rslot-top,rslot+1-top)=m`. Its parsed conditional clause selects exactly
the physical persistent slot at the declared record base. Pointwise channel lemmas
also prove address restoration, spectator preservation outside the work regions,
the exact result and clean helper rails, the persistent bit, and every cleared ANF
product wire. Seventeen new clean and five new dependency gates passed across the
four frozen bundles `recordCondition`, `outputAddressFrame`, `outputWork` and
`outputProducts` under `tmp/loop3-a2-conditional-draft/*-validation.json`.

One frame draft had an extra tactic after its goal closed; one record proof needed
the explicit True-branch simplifier. Their failed checks remain. Neither issue is
a transcription or paper defect. The canonical aggregate's 1376 frozen inputs were
rehashed unchanged; this did not rerun or extend its build. The complete output
writer identity and footprint are still in progress, along with readout source/use,
A2 installation and resource callers, and the conditional parent record collection.
These candidate checks are not normal builds or a new paper checkpoint.


## Candidate output footprint and value bridges, 2026-09-17

The parsed conditional output now provably forgets exactly its local scratch
interval. Every other in-range wire is retained, including the deferred record.
The selected circuit output meets all declared data cells, and the exact frame
also preserves the two unused helper padding wires. The parsed result and phase
expressions evaluate to the same arithmetic result and wrap phase as the channel.
Twenty new clean and five new dependency gates passed across outputFootprint,
outputState, exactSpectatorFrame and sourceValueBridge. Frozen source copies and
reports are under tmp/loop3-a2-conditional-draft.

Failed footprint drafts exposed proof-shape issues, including complex-valued sum
binders; the frame draft needed an explicit arithmetic result argument. They are
retained, and neither is a source or paper defect. These exact-body checks remain
outside the normal aggregate. Its 1376 inputs were rehashed unchanged. The full
source-writer identity, readout source/use, A2 installation and resource callers,
and conditional parent record collection remain open. No new paper checkpoint.


## Source-writer action and exact input, 2026-09-17

The actual candidate input names every physical wire, so its state assertion
determines the complete prepared family. The output writer action is proved for
any assignment satisfying its declared common cells. The common writer contains
every helper rail, flag, address and product wire that the channel can modify.
Fifteen new clean and three dependency gates passed in writerAction, commonFrame
and inputExact; frozen reports are under tmp/loop3-a2-conditional-draft.

The first writer draft reversed writeBits arguments; two geometry drafts needed
an explicit definition unfolding and removal of a no-progress tactic. Preserved
failed checks are proof development errors, not paper or source defects. Full
physical output identity is still being checked. Canonical A2 installation and
readout contract consumption remain open. The aggregate was rehashed unchanged;
these helpers are neither normal-built nor a new paper checkpoint.


## Candidate conditional row closed over arithmetic callees, 2026-09-17

HoareLoop3A2Bound.parsed_rows binds the reflected conditional row to the actual
eleven-statement candidate body and proves its complete m/alpha binder prefix.
The five arithmetic callee rows are supplied by their closed source theorems;
from_children still demonstrably consumes all five. Full input/output writers,
exact half weight, wrap phase, and physical record selection are checked.
The combined exact-body bundle passed 132 clean, 38 dependency and three use gates
with unchanged inputs. Its report and frozen copies are boundCandidateRow-validation.json
and boundCandidateRow-validated-sources under tmp/loop3-a2-conditional-draft.
Nineteen newly joined clean gates, thirteen dependency gates and two use gates
cover the composition, output identity, concrete callees and parsed body binding.

A recording attempt for the earlier 120-gate bundle stopped on a 103-character
line before creating a ledger entry. The partial archive is explicitly marked
incomplete. The line was wrapped and rechecked in this complete bundle. Two callee
drafts needed the actual context rbase field and explicit record-base identities.
These failures are preserved proof/style errors, not source or paper defects.

The semantic theorem currently uses the canonical define table. Transfer to the
candidate table (whose Clifford ledger differs) is being checked separately. The
canonical aggregate was rehashed unchanged; no new normal build or paper checkpoint
is claimed. A2 remains uninstalled. Readout source/outcome consumption, canonical
source/resource/caller migration, the conditional parent record collection, reverse
phase agreement, recursive use and final paper outcomes remain open.


## Fresh canonical census after candidate row, 2026-09-17

The source-aware implementation census was rerun against the unchanged Audit.Hoare
closure. GE2021: 34/34 rows with implementations, 29 call-bound, 23/33 non-top rows
consumed. CainXu2026: 51/51, 35 call-bound, 36/50 consumed. Gidney2025: 48/49,
35 call-bound, 22/48 consumed; gApproxModexp still lacks an implementation theorem.
These counts do not establish coherent adequacy, closed assumptions, or final
outcome correctness. The uninstalled A2 candidate is excluded.

Fresh coverage, source bindings, census and analysis passed. All 1376 frozen
aggregate inputs and three build metadata files rehashed unchanged in the working
tree and validated snapshot. Evidence: tmp/a2-source-candidate-census-validation.json
and tmp/a2-source-candidate-impl-census-report.json. This was a read-only census,
not a new build or checkpoint; the complete three-paper goal remains open.


## Candidate row bound to its own definitions, 2026-09-17

HoareLoop3A2CandidateBound.parsed_rows now proves the complete conditional row
using the candidate's own parsed definition table and actual gadget body. The
definition-transfer proof checks the closed semantic dependency set, precondition,
input/output writers and physical record selector. It excludes only unrelated
resource definitions from that dependency set; those retain their separate
resource-column obligation. The full bundle passed 144 clean, 42 dependency and
three use gates with unchanged inputs, including twelve new clean and four new
dependency gates. Evidence is ownDefinitionsBoundRow-validation.json and its
frozen source archive under tmp/loop3-a2-conditional-draft.

The first two definition-transfer checks failed on reflected-source unfolding,
evaluator congruence and empty classical-conjunct simplification. They remain as
proof development records, not source or paper defects. The candidate row is now
closed over its five arithmetic callee proofs, but readout source/outcome use,
canonical A2 installation and resource/caller migration, the conditional parent
record set, reverse phase agreement and final outcomes remain open. The aggregate
closure was rehashed unchanged. This exact-body check is not a normal module
build or new canonical checkpoint, and does not complete the three-paper goal.


## Candidate physical semantic row, 2026-09-17

HoareLoop3A2Semantic.parsed_rows proves SourceSemanticAt under every authored
m/alpha binder, for the actual candidate body and its own parsed definitions.
It includes physical-state preservation through every product, table, arithmetic,
readout, vent, release and copy command. The parsed outcome clause remains none;
this is not a proof of the parent paper's positive success bound. The exact-body
bundle passed 157 clean, 46 dependency and three use gates with unchanged inputs,
including thirteen new clean and four new dependency gates.

The five-index family also has checked single-label input/output specializations,
needed for a parent to consume both conditional readings. That bundle passed
20 clean and four dependency gates, including seven new clean and two new
dependency gates. Reports and frozen sources are physicalSemanticRow-validation.json
and singleLabelFamily-validation.json under tmp/loop3-a2-conditional-draft.

Physical-proof drafts needed explicit positivity of powers, preservation of the
same record-sum expression, section hypotheses, and reduction before a numeric
decision. Preserved failed checks identify proof errors, not source or paper bugs.
The canonical aggregate remains unchanged and rehashed. No new normal build or
paper checkpoint is claimed. A2 installation and source/resource/caller migration,
readout contract/outcome consumption, the coherent parent's conditional record set,
reverse phase agreement, recursive use and final paper outcomes remain open.


## Conditional step consumed by the parent cell interface, 2026-09-17

HoareLoop3A2Consume.cells now derives the existing parent's complete retained-cell
transition from the candidate's SourceRow. It consumes both persistent readings,
uses the exact five-index delta input, and reconstructs the output from its
classical branches. The Kraus support argument covers arbitrary supported matrices
and correlations with spectator wires. The source weight and wrap phase are not
discarded from the conditional assertion. Concrete admissions follow directly
from the actual parsed input/output writers and their separated physical cells.

HoareLoop3A2ClosedCells.parsed_cells closes the supplied row with the previously
proved arithmetic callees and binds the transition to the candidate's actual
eleven-statement body. It leaves no child-correctness hypothesis. This is the
support interface required for migrating the existing basis parent, not the full
coherent parent contract or its reverse-phase cancellation theorem.

The exact-body checks, gate counts and frozen sources are parentCellAdmission,
parentConditionalConsumption, closedParentCells and selectedOutputSupport under
tmp/loop3-a2-conditional-draft. The last is an auxiliary scalar-support proof;
it is not counted as recursive contract consumption. Early failed checks concerned
namespace imports, notation, explicit context normalization, and a let-binder in
the admission proof. They are retained as proof-development errors, not paper
or transcription defects. Every recorded module line is at most 100 characters.

The canonical aggregate's 1376 inputs rehashed unchanged. No normal build or new
paper checkpoint is claimed. The new candidate step remains uninstalled. Actual
call-site substitution, canonical source/resource/caller migration, readout
contract/outcome consumption, the coherent parent's indexed record collection,
reverse phase agreement, recursive use and final paper outcomes remain open.


## Candidate call binding and consumed cell contract, 2026-09-17

HoareLoop3A2Call.parsed_call_cells binds the closed conditional-row consumer to
an actual gLoop3Step call with arbitrary evaluated arguments and caller bindings.
Each substituted leaf, table, and vent lowers through QParam's maintained call
rule, including parameter shadowing. The whole eleven-statement body lowers
at G+44 and the actual call at G+45. This proves the chosen sufficient fuel;
it makes no minimal-fuel claim.

The exact-body check passed 167 clean, 50 dependency, and six use gates, with
sixteen newly joined clean and four new dependency gates. Frozen evidence is
tmp/loop3-a2-conditional-draft/boundCallCells-validation.json and its source archive.
Two earlier leaf drafts needed the identity-map substitution equation and an
explicit expression constructor. Their failures are retained proof-development
errors. The final vent and combined call checks both passed.

All 1376 canonical aggregate inputs rehashed unchanged. A separate normal-module
build of the candidate semantic, resource, and call-consumption targets is running
in the validated isolated snapshot; it has not yet been recorded as passing.
The candidate remains outside the canonical census. A2 installation, resource
propagation and canonical caller migration, coherent parent record selection,
readout contract/outcome use, reverse phase agreement and final outcomes remain
open. The migration cuts are listed in
GidneyThirdLoopA2CanonicalMigration_2026_09_17.md. No new paper checkpoint is claimed.


## Candidate normal-module validation and fresh census, 2026-09-17

The A2 semantic row, actual call binding with closed parent-cell consumption,
and all five resource axes passed a normal Lean 4.29.1 build in the isolated
snapshot: 4229 jobs, 831 frozen inputs including 20 external source files, and
three build metadata files. All 215 declared clean, 63 dependency and six use
gates were found; no input or metadata hash changed. The complete closure is
archived under tmp/a2-candidate-normal2/validated-closure. This is candidate
validation, not installation into Audit.Hoare or a new paper checkpoint.

The first normal build exposed one missing import in HoareLoop3A2VentCost;
the separate semantic and call targets passed. The fix adds only its lowering
module import. The failed build and gate rejections are preserved under
tmp/a2-candidate-normal. No source obligation or proof statement was changed.

A fresh canonical implementation census passed: GE2021 34/34 implemented,
29 call-bound, 23/33 non-top rows consumed; CainXu2026 51/51, 35 call-bound,
36/50 consumed; Gidney2025 48/49, 35 call-bound, 22/48 consumed. The candidate
is excluded. gApproxModexp still lacks an implementation theorem. Census
counts do not establish coherent adequacy, closed assumptions, or final outcomes.
Evidence is tmp/a2-parent-consumed-census-validation.json and its census report.
All 1376 canonical aggregate inputs rehashed unchanged.

Canonical A2 installation, resource propagation and caller migration remain open.
The coherent parent still needs its indexed conditional record collection and
reverse phase consumption. Readout source-contract/outcome use, complete recursive
coverage and final paper outcomes are not claimed complete.
