# Conditional ensures: implementation obligations

The user authorized the conditional-ensures route for the third loop on 2026-09-16.
Implementation follows the fourth-loop proof. This note is a design checklist, not a language
change, a circuit repair, or a proof. The A2 lookup-readout vent remains unapplied.

The extension must use the existing `SpecBlock`, assertion parser, record projectors and
`c_eval`. It must not introduce a second program interpreter. A defaulted conditional field
can preserve existing source blocks. The new contract meaning must reduce to the existing
`BlockAt` when the conditional field is absent, with that reduction proved. The binding and
implementation census must distinguish conditional rows from ordinary Blocks: an ordinary
Block theorem alone cannot discharge a newly added conditional clause.

Both source readers must recognize the new clause. `Parser.parseSpecBlock` currently folds
continuation lines using a fixed list of clause heads, and checks assertion lines by calling
the canonical `QParamParser` assertion reader. Merely adding the clause to one reader risks
folding it into the preceding assertion or ignoring it. Add parser controls for a valid clause,
malformed conditions, duplicate conditions and use on the wrong assertion side. The source
binding must retain the condition rather than only accepting its text.

Use the canonical record placement, including `SpecBlock.qWidth`, when building the condition's
projector. The AST explicitly places `c[j]` at physical wire `qWidth + j` for declared units;
the theorem must follow the maintained placement rule for gadgets and programs instead of
assuming that every source record index is its physical wire index.

Two semantic details need explicit proofs before a conditional row is used:

* Coherent rows quantify arbitrary amplitudes, including zero and unnormalized vectors.
  A raw branch Born weight is therefore not always a fixed probability such as `1/2`.
  Specify and prove the relation between the branch's subnormalized density, its source
  weight, and any normalized probability claim. Keep the existing `outcomesHolds` real-valued
  comparison and all existing success bounds unchanged. Every additional normalization or
  branch-weight obligation must be expressible in the authored QParamSpec source.
* Equal projected diagonal branches alone do not exclude coherences between different record
  values. The conditional contract must also give the required classical block structure, or
  an equivalent exact reconstruction as a sum of projected branches. Prove reconstruction
  from a complete record partition, and include a control that rejects an off-diagonal record
  state with the same diagonal branches.

Then prove the consumer rules on the existing channel: branch decomposition, amplitude
rescaling, sequential consumption with retained records, and recombination after the reverse
step's correction. The forward record remains named in the reverse row's input. The equality
between the forward wrap flag and the reverse comparison must be a real obligation; the old
basis rows do not establish it.

Only after these framework facts are checked should the third-loop source row and A2 circuit
transcription repair be applied together with their resource, lowering and binding updates.
The `.qppm` implementation remains the other agent's responsibility. Refresh source readers,
freeze the aggregate closure, and run the implementation and contract-use census after the
new rows are integrated. No third-loop completion is claimed here.


## Record-partition algebra checked separately (2026-09-16)

The shared root-cache build has finished, and `validate_l4_loop_row.py` is now running
against the integrated 1284-input closure. No eleventh checkpoint is recorded yet.

While waiting, `QParamSpec/Hoare/RecordPartition.lean` was added outside that closure.
Its 14 clean checks pass using the unchanged dependency snapshot and ordinary Lean 4.29.1
without output artifacts (`tmp/record-partition-validation.json`). It uses the existing
band projectors and channel semantics. It proves completeness and orthogonality, branch
selection and scaling, the exact equality of a branch trace with the existing Born reading,
classical reconstruction, uniqueness from complete classical branches, and channel
composition over those branches. No input normalization is inserted. A branch coefficient
is its absolute Born weight only when the target has trace one.

A checked control exhibits two positive matrices of equal trace with identical diagonal
branches but different off-diagonal coherences. Thus a conditional row must require
classical reconstruction, not only equality of its projected branches.

This is framework algebra only: no new parser clause, AST field, source contract or third-loop
proof has been installed. The module still needs a normal module build and later aggregate
integration. The user-authorized conditional-ensures route remains next, including explicit
source branch weights for arbitrary amplitudes and the A2 repair. No `.qppm` file was touched.


## Finite-family adapter and placement audit (2026-09-16)

`RecordFamily.lean` passes alongside `RecordPartition`: 20 clean checks and one dependency
gate in the isolated combined check, recorded in `tmp/record-family-validation.json`. It
projects arbitrary finite coherent families without assuming injective labels and proves
classical reconstruction and selection for unequal branch weights. These helpers still need
normal builds; neither is a new source contract or a third-loop theorem.

The remaining placement bridge must distinguish gadget-call and whole-spec contexts explicitly.
`HoareReadoutContracts.RowCtx.record_base` currently supplies `c.recBase = 0` to the actual
gadget calls, whose lowering uses absolute record slots. `blockCtx` instead derives its base
from `SpecBlock.qWidth`. Before a conditional clause is used, prove which context its parsed
call binding supplies and that its projector selects the physical record actually written.
Do not silently overwrite the caller's record base, or treat these two contexts as equal.
This is an identified framework/binding obligation, not an established paper defect.

## Preserve the fixed-word outcome claim (2026-09-16)

The existing `mxDescending` source outcome is uniform under its fixed-word input assertion.
`HoareXReadoutOutcomes.mx_semantic` proves it on normalized states satisfying that assertion.
It must not be transplanted without its input condition onto an unrestricted coherent row.
For example, a single input `|+>` is taken to `|0>` by the gadget's initial H, so the record
is deterministic. The existing exact `chain_family` formula retains the interference that
causes this: a selected branch has weight `2^(-W)` times the trace of its phase-bearing
branch family, and that trace can depend on the selected word.

This is a restriction on the proposed source extension, not a defect in the current basis
outcome theorem or the paper's circuit. Preserve that fixed-word obligation explicitly while
adding coherent conditional branches. A source design must carry both claims and their
respective input conditions; it must not silently delete the old outcome or assert uniformity
for every amplitude family. The new record algebra already keeps branch weights and proves
the additional unit-trace premise needed to read a coefficient as a probability.

## Candidate source form for arbitrary amplitudes

Use a subnormalized branch equation as the implementation form of conditional ensures.
For a readout branch coefficient `2^(-W)`, its source ket can explicitly carry
`sqrt(1/2^W)` multiplying the phase-bearing family. The selected output density is then
compared directly with that ket's density, using the existing marginal assertion meaning.
Require classical reconstruction of the output on the selected record band as well.
This avoids division by a branch probability and covers zero and unnormalized amplitudes.

The source must state the scale; it is not inferred from the uniform basis outcome.
For a unit-trace target and a nonzero scale, prove equivalence to the usual normalized
conditional-state statement together with its Born-weight equation. Keep outcome checking
as a distinct obligation on the actual state, with the original input restrictions.
This is a proposed encoding, not an implemented parser rule or a proved parsed row.

An optional `given` field must default to absent. Its row judgment must reduce exactly to
the current `BlockAt` when absent, while an ordinary Block proof must not count as an
implementation of a present conditional clause. The complete spec judgment, binding census,
and both readers must consume the field. Merely storing it in the AST is insufficient.


## Actual readout branches checked (2026-09-16)

`HoareXReadoutBranches.lean` connects the existing `HoareXReadoutInstrument.chain_family`
to the checked record-partition algebra. It proves every branch family's recorded word,
exact projector selection, classical reconstruction of the actual channel output, and the
selected output `2^(-W)` times its phase-bearing branch density. The finite input family
can have arbitrary amplitudes and repeated labels; no unit-trace premise is inserted.

The three new modules pass together under ordinary Lean 4.29.1 with the immutable import
snapshot, without output artifacts: 26 clean checks and three dependency gates, zero errors
or warnings (`tmp/x-readout-branches-validation.json`). They remain outside `Audit.Hoare`;
normal module builds and future integration are still required. This is an actual instrument
adapter, not an implementation of a parsed conditional contract. No source clause, outcome
bound, circuit or `.qppm` changed.

The source extension must preserve the existing fixed-word uniform-outcome claim. Arbitrary
coherent inputs need not be uniform (`|+>` followed by the body's H is deterministic), so the
future source must retain both claims with their input conditions. The implementation note
also records the unresolved bridge between gadget-call record base zero and whole-spec
`qWidth` contexts. Do not silently identify them.

Windows tooling pitfall: every Python source read must name `encoding='utf-8'`. An omitted
encoding briefly garbled the new readout adapter during editing; it was repaired before this
passing check. No frozen aggregate file was touched. The isolated aggregate/census pipeline
continues independently (`tmp/l4loop-isolated-run.log`). No eleventh checkpoint is recorded yet.

## Normalization and placement helpers checked (2026-09-16)

`RecordPartition`, `RecordFamily` and the actual `HoareXReadoutBranches` adapter pass a
normal 3860-job build in the frozen source snapshot: 26 clean checks, three dependency
gates, zero missing gates (`tmp/conditional-preparation-validation.json`). They remain
outside `Audit.Hoare`. The shared parser changed concurrently, so this is snapshot evidence;
the current shared closure needs revalidation and no eleventh checkpoint is recorded yet.

`RecordNormalization` adds five checked facts: explicit square-root ket scaling gives the
stated density coefficient; at nonzero weight a subnormalized branch equation is equivalent
to its normalized state and Born weight when the target has trace one; and zero weight
means a zero branch without division. `RecordPlacement` adds five checked facts connecting
the parsed classical range to the existing projector using the actual context record base.
Absolute record slots require base zero explicitly. A positive whole-block record base
cannot be identified with that context. Both modules pass ordinary read-only Lean checking
and their dependency gates; see `tmp/record-normalization-validation.json` and
`tmp/record-placement-validation.json`. They are framework helpers, not source clauses.

The conditional route remains authorized. AST, parser, complete judgment, source row and
binding-census integration are still required. In particular, these placement lemmas do not
prove that every existing caller supplies the right context. The existing fixed-word outcome
claim must retain its input restriction when any unrestricted coherent readout row is added.
No circuit, success bound or `.qppm` was changed in this preparation.

### Integration order after the fourth-loop checkpoint

1. Add the default-absent condition to `SpecBlock` and parse it in the canonical spec reader.
   The program reader must validate the same clause and recognize its continuation boundary.
   Reject a condition before `ensures`, a quantum band, duplicate conditions and malformed
   equalities. Retain the authored band and value in the reflected source block.
2. Use `Band.wires` and the existing `bandProj` for the selected, subnormalized output.
   Require reconstruction across the complete record partition as well as the selected
   assertion. The source ket carries its scale explicitly. A bare writer continues to mean
   support; the branch-weight claim must not be inferred from such a support assertion.
3. Provide `RowAt`/binder adapters with a proved exact reduction to the current `BlockAt`
   when the condition is absent. Keep ordinary Block theorems distinct in the census.
   Check classical assertion conjuncts on the selected branch; their existing `cregHolds`
   meaning is support and already applies to subnormalized states.
4. Integrate the conditional checker into the complete judgment. Conjoining it with the old
   *unconditional* `specTriple` would leave true conditional rows impossible, so the prepared
   state column must select the appropriate postcondition too. Its absent-condition case
   must retain the old judgment. Outcome bounds continue to read the actual full output.
5. Prove parsed call placement and branch consumption before changing the third-loop source.
   Keep the fixed-word readout outcome obligation in source with its input condition; changing
   that row to arbitrary amplitudes while leaving its uniform bound is false. The conditional
   branch equation itself provides exact branch weights through its trace, but it does not
   justify deleting an existing outcome clause.

These are implementation requirements, not installed semantics. No extra language syntax
beyond the authorized conditional-ensures extension has been chosen or added.

## Eight conditional helpers checked together (2026-09-16, 19:26)

The eight modules below pass together under ordinary Lean 4.29.1 without output artifacts:
**44 clean checks, 10 dependency gates and three contract-use gates**, zero missing gates.
All eight source hashes and all 705 frozen project import hashes match before and after.
Evidence: `tmp/conditional-foundations-snapshot-validation.json` and
`tmp/conditional-foundations-snapshot-check.log`. This is an immutable-import helper check,
not the current-parser aggregate validation or an implementation of a parsed conditional row.

| Module | Checked responsibility |
| --- | --- |
| `RecordPartition` | Existing band projectors, classical reconstruction, branch trace, negative control |
| `RecordFamily` | Arbitrary finite amplitudes and repeated labels; unequal branch weights |
| `RecordNormalization` | Explicit square-root ket scale, nonzero normalization equivalence, zero branch |
| `RecordPlacement` | Parsed record bands use their actual context base; positive bases differ from zero |
| `RecordConsume` | Consume every supplied branch row and recombine through `c_eval` and `Triple.seq` |
| `RecordAssertion` | Exact conditional postcondition, classical reconstruction, selected state assertion |
| `HoareXReadoutBranches` | Actual X-readout channel has the required classical branches |
| `HoareXReadoutWeights` | Actual branch Born weight and explicitly scaled output ket |

`RecordAssertion.ConditionalPost` is the intended predicate for the new clause, using the
existing `Band.wires`, `bandProj` and `StateAssertionHolds`. It does not normalize a branch,
does not override record placement, and retains classical assertion conjuncts. It admits
exact assertions only; approximate conditional assertions need a separate meaning and must
be rejected by the initial parser extension. `RecordConsume` takes the callee rows as proof
arguments; all three contract-use gates pass. These are generic consumer rules, not evidence
that a paper parent has already applied a conditional source row.

The first three helpers previously passed a normal 3860-job build on the pre-refresh source
snapshot. The complete set of eight still needs normal builds against the current parser.
`tmp/validate_conditional_foundations.py` is prepared but has NOT run. Start it only after
the aggregate build passes, so there is one cache-mutating build at a time. It may run during
the ensuing read-only census because its new modules are outside the frozen aggregate closure.

Still required: `SpecBlock` field, both parser paths, absent-condition compatibility,
complete-spec judgment, binding/census classification and actual third-loop rows with A2.
An ordinary Block theorem must not count as implementing a present conditional clause.
The complete judgment must choose the conditional prepared postcondition instead of also
requiring the old unconditional pure-state postcondition. Outcomes still concern the actual
full output. Preserve the existing fixed-word uniform readout outcome in source with its input
condition; unrestricted coherent inputs do not justify that bound. `.qppm` is untouched.

The fourth-loop current-parser validation remains active in session 23494. Its frozen 1284
inputs match the live workspace at this check. The prior 4710-job success and fresh census
are archived under `tmp/l4loop-before-parser-refresh`; checkpoint eleven is still pending.

## Conditional row and complete-column adapters checked (2026-09-16)

The eleven helper modules now pass together: **63 clean checks, 16 dependency gates and
12 contract-use gates**, with zero missing gates and unchanged sources and all 705 immutable
project imports. Evidence: `tmp/conditional-column-foundations-snapshot-validation.json`.
This remains a read-only check against the frozen import cache, outside `Audit.Hoare`.
Normal builds against the refreshed parser have not run yet.

Three modules extend the earlier eight-module set:

- `RecordFrame` proves that selection commutes with forgetting disjoint records, transports
  selected marginals, and recombines supplied branch contracts. It assumes no exact discarded
  record distribution. Its contract-use gates check that the supplied rows are consumed.
- `RecordRows` gives optional-condition adapters for local, binder, prepared and physical
  semantic judgments. Five compatibility proofs show their absent cases are exactly the old
  judgments. Present conditions select the conditional postcondition. Outcomes use the full
  output, and prepared use requires an explicit admissible-input bridge.
- `RecordColumns` routes classical postcondition conjuncts through the selected branch too.
  The future complete judgment must not conjoin the old unconditional `specCregOf` when a
  condition is present: that would demand one record word across the entire mixture. Its
  absent case is exactly the old classical column; its present case checks the existing
  `cregHolds` on the selected output. The prepared conditional row implies this column.

These adapters take an explicit optional condition argument only. No `SpecBlock.given` field,
parser clause, census integration or actual parsed conditional row is installed yet. The
planned source wrappers must pass the reflected block's own condition, never an unrelated
Lean argument. The complete judgment must select both appropriate state and classical columns.
The preserved fixed-word outcome restriction, actual record-placement bridge and A2 repair
remain required. No `.prog`, `.qppm`, circuit or success bound changed in this preparation.

The main fourth-loop aggregate revalidation remains active after the earlier parser refresh.
The root `tmp/l4loop-row-inputs.json` is still the archived manifest until pipeline export;
use the active snapshot's manifest for mid-build live comparisons. Its parser hash is
`93baf63051b627498b4749d05cf3071c4317267e9c75592bb7f0aef26be6dfed`.
The live and active-snapshot parser bytes agree. No eleventh checkpoint is recorded yet.

## Conditional frontend drafted and checked, not installed (2026-09-16)

`tmp/prepare_conditional_parser_draft.py` prepares candidate copies of `QParamAst.lean`,
`QParamParser.lean` and `Parser.lean` in `tmp/conditional-parser-draft`. It does not write the
installed files. The candidate adds the default-absent `SpecBlock.given` field and one shared
`parseGiven` record-equation reader. Both spec readers recognize its logical-line boundary,
require it immediately after ensures, and reject duplicate ensures/conditions and approximate
conditional assertions. It retains the full authored classical band and expression. All newly
added frontend lines are at most 100 characters.

The read-only combined candidate passes 17 checks: absent/range/single/strided/wrapped forms;
refusals for wrong placement, duplicate clauses, quantum bands, malformed equations and
approximation; and retention of the parsed condition and declaration width. Evidence:
`tmp/conditional-parser-draft/validation.json` and `check.log`. Warnings come from the existing
copied parser code. The candidate is not installed and no parsed conditional paper row is proved.

A separate comparison uses the actual shared `SourceLoad.loadProg`, including GE2021's use
file, then runs both the baseline and candidate readers on all four frozen audit source files.
All eight exports match exactly: every existing SpecBlock field and each complete ProgFile.
All old conditions remain absent. Evidence: `tmp/conditional-parser-draft/compatibility-validation.json`.
These exports are parser compatibility evidence, NOT an implementation or consumption census.
The first harness attempt used an unavailable Expr formatter; the next omitted the shared
include loader. Both were corrected before this passing result; installed sources never moved.

Still required after checkpoint eleven: install the source field/readers together with source-
owned RowAt/Row/SemanticRowAt adapters, route both state and classical complete-spec columns,
update binding/census classification, check absent-case compatibility in normal modules, and
then author/prove actual conditional rows. Plain Block theorems must not implement a present
condition. Conditional RecordRows helpers currently take a separate argument; future source
wrappers must obtain it from the reflected SpecBlock itself. Record placement, fixed-word
outcomes and the unapplied third-loop A2 repair remain explicit obligations.

## Source-owned integration drafted, not installed (2026-09-16)

The candidate `SourceRows.lean` obtains the optional condition exclusively from `b.given`.
It contains local, binder, prepared and physical semantic wrappers, six absent-condition
compatibility lemmas, and the source-owned state/classical complete columns. The candidate
`ProgramSatisfiesItsSpec.lean` routes exactly those two columns through these wrappers and
retains lowering, resources and full-output outcomes. These candidates have NOT been compiled
together with the new AST, and the live framework remains unchanged while the current
fourth-loop aggregate is frozen. Drafts: `tmp/conditional-parser-draft/complete-judgment-draft.json`.

The drafted census exports each reflected row's condition status. The analyzer recognizes
source-owned heads and refuses to count ordinary Block/prepared/outcome heads as implementation
of a present or unknown condition. Seven positive/negative classification fixtures pass,
including missing-metadata refusal. This is classifier checking, not a fresh implementation
census. The Lean extractor and complete integration still need a normal build and actual census.
Drafts: `tmp/conditional-parser-draft/census-draft.json` and `census-classification-check.json`.

The existing `SpecBlock.varsOf` and `SpecBlock.rename` support the legacy quantum column;
they already omit other columns. They must not be reused as conditional-row congruence or
complete-source renaming results. None of the drafted source wrappers does so. Record placement
and preservation of the fixed-word readout outcome restriction remain explicit obligations.
No conditional paper row, A2 repair, `.prog` edit or `.qppm` edit has been installed.

The third-loop design note's one-hot explanation was also corrected: the actual product tree
stores all selected-bit monomials. A2's written Z sequence already computes the ANF parity.
This was a note error; it does not change the proposed gates or apply the pending repair.

## Normal helper build and phase-consumer integration (2026-09-17)

The 40-module helper batch passed its normal Lean 4.29.1 build: 4,150 jobs, 736 frozen
inputs, 199 clean checks, 59 dependency gates and 51 contract-use gates. No input changed
and no gate is missing. `RecordRows` needed an explicit `Verifier.ContractGate` import;
the earlier combined check had supplied that import from another source. This was a module
dependency defect, not a failed theorem or a paper bug. Evidence:
`tmp/conditional-foundations-validation.json` and its build log.

Checkpoint eleven has now been recorded against the successful 4,710-job aggregate, fresh
bindings/census and live rehash. The preferred arithmetic-and-phase consumer draft has then
been installed in the parsed fourth-step proof. Checkpoint eleven's complete sources and
evidence are archived at `tmp/l4coherent-checkpoint11`. The new aggregate pipeline is running
in session 73385; its log is `tmp/l4phase-integrated-run.log`. Do not run another cache build
in its snapshot. No new census or recursive-closure claim is made before that run finishes.

The product migration has a coordinated, uninstalled 11-file draft at
`tmp/product-source-draft/integration`, plus an acyclic 536-module import graph. Its combined
14-module check is read-only and runs against a separate immutable import prefix. It also
removes a second potential cycle: the family uses the existing generic label-congruence
lemma from constant-adder support instead of importing the first-loop channel. The candidate
check is still pending. No canonical `.prog`, parser or `.qppm` was edited this continuation.

## Conditional source judgment candidate checked (2026-09-17)

The uninstalled conditional-ensures frontend and source-owned judgments now pass together
with their complete AST-dependent closure: 45 modules, 469 frozen inputs, 371 immutable
imports, 541 clean checks, nine dependency gates and ten contract-use gates. Every expected
gate appeared and all hashes match. Evidence:
`tmp/conditional-parser-draft/source-integration-validation.json`.

The complete judgment takes the condition from the actual reflected `SpecBlock.given`,
selects both state and classical postconditions, and keeps outcome claims on the full physical
output. An absent condition retains the existing judgments. The candidate still needs normal
module builds, installation, fresh bindings and an actual implementation census. No parsed
conditional paper row or A2 repair is installed or proved by this candidate check.

The combined harness explicitly unfolds the freshly reflected DJ program before its existing
simplification proof; that statement is unchanged. The candidate also needed two redundant
rewrites removed after case splitting and a comment-format correction. These are proof and
harness defects, not evidence of paper bugs. The user-selected conditional-ensures route
remains in force, with actual record placement and fixed-word outcome restrictions still due.

## Fourth-step product caller preparation (2026-09-17)

Ten pure layout and release-label checks now pass against 705 immutable imports, with all
inputs unchanged. The proof fixes make the context update parse correctly, reduce literal
variable names, and explicitly supply the positive power-of-two bounds and the release
position. They repair draft proofs; they do not alter the source contract or circuit.
Evidence: `tmp/loop4-product-caller-draft/labels-validation.json`.

The complete eight-module caller candidate is queued for a read-only check against the
ongoing product migration's freshly rebuilt dependencies. The parsed step replacement is
still uninstalled. Guarded install, aggregate, fresh-census and recording scripts are ready:
`tmp/install_loop4_product_callers.py`, `tmp/validate_loop4_product_caller_integration.py`,
and `tmp/record_loop4_product_callers.py`. The installer requires both the full candidate
check and a recorded product-migration census. It archives the validated closure first.
These scripts being ready is not evidence that integration has passed.

The conditional parser compatibility check was repeated because the canonical product
source rows changed. All eight current-source exports match the existing readers, no old
row gains a condition, and all frozen imports and inputs match. Evidence:
`tmp/conditional-parser-draft/product-compatibility/compatibility-validation.json`.
The conditional framework remains an uninstalled checked candidate; its actual paper rows,
record placement, fixed-word outcome preservation and A2 still need integration and proof.
No new aggregate milestone, fresh census or complete recursive-use claim is made here.

## Readout weight preparation (2026-09-17)

`HoareXReadoutGraphWeights` proves that a coherent readout family has the fixed-word
weight factor when both its input and reset output labels are physically distinct.
The statement retains the input trace, so it covers zero and unnormalized amplitudes.
This is a sufficient condition, not a claim of uniformity for arbitrary coherent inputs.
The exact helper and its five existing foundations pass together: 35 clean
checks, 7 dependency gates, 453 frozen inputs and 442 immutable imports,
with all hashes unchanged. The first attempt used an ambiguous `star_mul` name; explicitly
selecting `StarMul.star_mul` fixes the proof without changing its statement. Evidence:
`tmp/readout-graph-weights/validation.json`. Its normal module build remains pending.

This does not settle the readout source design: the sufficient label conditions must follow
from an explicit source family, and the full prepared-state outcomes judgment does not
normalize arbitrary amplitudes. Even an injective coherent family with all amplitudes zero
cannot satisfy an absolute positive outcome claim. The current fixed-word source obligation
and its bound are unchanged. Actual conditional rows, record placement and A2 remain open.

The grammar now documents the authorized optional `given` clause, subnormalized branch
weights, classical reconstruction, source-owned judgments and unchanged full-output
outcomes. Its validation state is kept in the ledger. No `.prog`, `.qppm` or circuit changed
in this helper preparation; it establishes no new census edge or aggregate checkpoint.

## Persistent flag reconstruction checked (2026-09-17)

`RecordMeasurement` proves that a measurement with branches avoiding the measured wire
produces a classical record, and identifies each selected branch. `HoareModAddBackRecord`
applies it to the actual placed add-back command and its parsed call. This holds for every
incoming matrix, including zero or unnormalized inputs. The proof depends on the final
measurement and placement lowering; its gates exclude the add-back sequence proof and raw
constant-adder channel. It therefore supplies reconstruction without assuming an exact
distribution for the conditional adder's discarded records.

The exact four-module check passed 27 clean checks and
3 dependency gates over 500 frozen inputs and
491 immutable imports. No gate or hash is missing. Earlier checks exposed
only proof elaboration errors (dependent finite sums, Boolean simplification and unresolved
matrix placeholders); the statements were unchanged. Evidence: `tmp/addback-record/validation.json`.

These helpers are outside the aggregate and their normal module builds remain pending.
They establish no conditional source row, new census edge, A2 repair or aggregate checkpoint.
The conditional post-state still needs callee-row consumption and explicit record placement.
No `.prog`, `.qppm`, circuit or outcome bound changed.

## Relative record placement bridge checked (2026-09-17)

`RecordRelativePlacement` proves that source endpoints `a - c.recBase` and
`a + width - c.recBase` select the absolute band starting at `a`, under the explicit
premise `c.recBase ≤ a`. The result covers the wire list, selected branch and complete
conditional postcondition. It does not identify a whole-block context with a zero-base
gadget-call context or change the existing meaning of `c[...]`.

The isolated check passes 3 clean checks and 1 dependency
gate over 416 frozen inputs and 410 immutable imports,
with unchanged hashes and no missing gate. Evidence: `tmp/record-relative-placement/validation.json`.
This is one available explicit spelling for a future source clause. No paper row has been
changed or proved, and its own declaration-width evaluation and endpoint bounds still have
to instantiate this bridge. The normal module build and source integration remain pending.

## Coherent add-back tail consumer checked (2026-09-17)

`HoareModAddBackBranches` identifies the actual flag release with the one-bit readout
instrument and proves its selected marginal through disjoint scratch forgetting.
`HoareModAddBackCoherentTail.from_row` consumes the supplied `conditionalAddPNC` source
row through its existing coherent consumer, then applies that selected-release result.
The dependency gate excludes the raw constant-adder channel, its installed-row proof and
the old basis add-back sequence. Contract-use gates verify use of both supplied marginals
and the source-row hypothesis. No exact scratch-record distribution is assumed.

The four-module isolated check passes 12 clean checks,
4 dependency gates and 2 use gates over
517 frozen inputs and 508 immutable imports.
All hashes match and all gates are present. Evidence: `tmp/addback-coherent-tail/validation.json`.
Draft corrections repaired an imported namespace, constructor arguments, tactic layout and
the explicit readout-cell unfolding; theorem statements and outcome bounds were unchanged.

The result still takes source-family label and record-freshness premises. Copy-stage label
facts, the conditional source clause, its writer interpretation and actual row binding remain
to be supplied. These helpers are outside `Audit.Hoare`, with normal builds pending; they
add no implementation-census edge or aggregate checkpoint. The guarded six-module normal
build is prepared in `tmp/validate_conditional_instruments.py` and may run only after the
framework aggregate/census pipeline finishes. A2 and the actual third-loop rows remain open.

## Add-back channel and source-ket preparation (2026-09-17)

The copy-stage labels, full command branch composition and persistent-record poststate now
pass together against immutable imports from the validated fourth-step caller checkpoint:
26 clean checks, 7 dependency gates,
3 use gates, 524 frozen inputs and
512 immutable imports. All gates and hashes match. This is explicitly
historical-framework candidate evidence, not a current-framework normal build.

The first channel check detected the expected source changes during framework installation
and rejected that run; its imported constants remained frozen. The isolated rerun resolves
changed dependency sources to the exact validated archive. It also fixed two missing namespace
opens. The poststate proof needed a redundant final tactic removed after simplification had
already closed its goal. No statement was weakened and no proof shortcut was added.

`HoareModAddBackChannel.command_selected` consumes the supplied conditional-adder row.
`HoareModAddBackPoststate` checks the sign `(-1)^(m*wrap(bits,b))`, zero flag, retained
record and arithmetic result. The actual row's writer family, source condition and old basis
consumers are still open. A concrete proposed source clause and its remaining obligations
are in `GidneyAddBackConditionalRow_2026_09_17.md`; it is not installed.

Evidence: `tmp/addback-poststate/frozen-validation.json`. The nine-module normal build
`tmp/validate_conditional_instruments.py` is prepared and guarded on completion of the
current framework aggregate/census. It has not run. No new parsed row, census edge, A2 repair
or aggregate checkpoint is claimed. `.prog`, `.qppm`, circuits and success bounds are unchanged.

## Persistent add-back conditional bridge checked (2026-09-17)

The seven new family/writer/envelope/footprint/prepared/condition/conditional modules pass
together with their instrument prerequisites against the frozen historical framework:
69 clean checks, 19 dependency gates,
5 use gates, 535 frozen inputs and
512 immutable imports. All expected gates appeared and all hashes match.
Evidence: `tmp/addback-conditional/frozen-validation.json`.

The candidate source copy also passes ten checks using the installed frontend bodies:
input and output ASTs, square-root scale, condition, declaration width, binders, requirements,
outcomes, resource clause, all other spec rows and unchanged actual circuit declarations.
Evidence: `tmp/addback-conditional-candidate/validation.json`. This is a candidate `.txt`
copy; the canonical `.prog` remains unchanged.

`HoareModAddBackConditional.from_child` proves the local conditional triple and spends its
child-row hypothesis. `conditional` supplies the existing parsed conditional-adder row.
The input names every physical wire; the output forgets exactly the scratch band and retains
the persistent record. The assertion's record base is explicitly the actual parsed quantum
declaration width. The branch has density weight one half and its stated sign, without any
normalization premise or loss of spectator correlations.

This is NOT a canonical conditional source implementation or a new census edge. Normal
builds against the current framework are pending in the existing sequential helper queue,
now extended to sixteen target modules. The active aggregate's 1328 source
hashes match both root and snapshot; that rehash does not infer build completion.
The aggregate build, fresh bindings/census and its final recorder remain separately tracked.

The old basis consumers still require conversion by selected-branch support and classical
reconstruction, with the existing pair/polarization machinery for arbitrary input matrices.
See `GidneyAddBackBasisMigration_2026_09_17.md`. Canonical source installation, source-owned
row wrappers and consumer migration must be validated together. A2 is unapplied. Reverse
phase agreement, readout outcome normalization, recursive coverage and final outcomes remain
open. No new paper defect is inferred from mechanical proof elaboration fixes.
No `.prog`, `.qppm`, circuit or success bound changed in this continuation.

## Conditional add-back basis bridge checked (2026-09-17)

The four new delta/basis-label/basis/placed modules pass with all instrument prerequisites
against the frozen historical framework: 85 clean checks,
24 dependency gates and 7 use gates;
539 frozen source inputs and 512 immutable imports.
All gates appeared and all hashes match. Evidence: `tmp/addback-basis/frozen-validation.json`;
checked source archive: `tmp/addback-basis-validated-checkpoint`.

`HoareModAddBackBasis.cells_of_rows` consumes the conditional row for both readings at each
basis amplitude. It transports support from the scratch marginal, reconstructs the full
classical-record output, and invokes the existing Kraus support theorem for arbitrary
matrices, including off-diagonal and spectator correlations. `BasisPlaced.placed_of_rows`
matches the existing cell lists and consumes that row hypothesis. `BasisPlaced.placed`
supplies the actual conditional-adder source row through the checked conditional bridge.
The dependency gates exclude the old add-back sequence and source-block proofs.

The source condition, half weight and phase are retained without a normalization premise.
This is preparation for migration, not a canonical conditional source implementation or
a new census edge. No existing caller has been repointed. Normal checks are queued in the
existing single sequential pipeline, now with 20 helper targets; no second build was started.
The active aggregate's 1328 source hashes still match in root and snapshot.
That rehash does not infer aggregate build completion or a fresh implementation census.

The remaining canonical migration must split the row/data and proof imports to avoid a
cycle, replace the old basis writer/binder equalities in the third-loop handoff and arithmetic
wrappers, and bind the conditional row to the actual parsed command. Then refresh the source
modules, build the frozen aggregate, validate bindings, run the implementation census and
rehash both workspaces. See `GidneyAddBackBasisMigration_2026_09_17.md` for exact interfaces.
A2 remains unapplied; actual conditional third-loop rows, phase agreement, readout outcome
normalization, complete recursive coverage and final outcomes remain open. No `.prog`,
`.qppm`, circuit or success bound changed here. No additional aggregate checkpoint is claimed.
