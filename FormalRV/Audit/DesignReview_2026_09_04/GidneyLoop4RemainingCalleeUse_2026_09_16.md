# Fourth-step recursive use after the coherent row

The coherent step and parent-loop semantic proofs do not close recursive contract use.
This is a source/code review of the remaining work, not an implementation census or checkpoint.
The pending fresh census remains authoritative for counts and binding coverage.

`HoareLoop4StepChannel.copy_step` consumes the actual cascade Block through
`HoareCascadeConsume.row_on_superposition`; uncopy reuses it. The other channel statements still
use the lowered bodies' semantic lemmas. In particular:

| Calls | Current proof dependency | Remaining contract work |
| --- | --- | --- |
| First and second lookup | `HoareLookupCoherent.lookup_superposition` | Apply the coherent lookup row at the caller's finite family and propagate its retained marginal. |
| No-carry subtraction | `HoareAddNoCarryCoherent.addNoCarry_superposition` | Consume the actual placed arithmetic leaf row, preserving its input domain. |
| Masked add-back | `HoareConstAddCoherent.channel` | Use the existing finite-family row consumer in marginal composition; the row does not assert the channel's exact record distribution. |
| Comparison | `HoareCompareSweep.compare_family` | Consume the actual placed coherent comparator row, including its phase on amplitudes. |
| Two descending readouts | `HoareXReadoutInstrument.chain_family` | The current source row is basis-only. Its coherent result has a record-dependent phase and needs the authorized conditional-ensures extension. |
| Two power products | GE `HoarePowerProductCoh.whole_superposition` | The transplanted Gidney source row is still per-address/per-output-bit. Author a coherent spectator family and bind it to the same body. |
| Two product releases | GE `HoarePPReleaseCoh.release_superposition` | The source row still binds one address. Author and prove the coherent spectator row, then consume it. |
| Masked phase flips | Coherent pair-channel phase lemma | Consume the actual spectator-scoped row at each branch's phase-bearing amplitude. |

The current exact channel composition tracks distributions on all records. A callee Block that
only determines a retained marginal cannot replace that exact equality without an additional
argument. Recast the parent composition at the marginal needed by subsequent statements, prove
that those statements avoid the discarded records, and apply the row there. Do not attach an
unused Block citation to the old raw channel proof.

The conditional-ensures extension is therefore needed by the fourth-step readout callee rows as
well as by the third loop's deferred flag correction. These are language-expression gaps in
coherent contracts, not new claims that the already proved fourth-loop circuit is wrong. The
power-product rows require strengthening and proofs, with the existing basis consequences
recovered from them for old callers. No row is to be removed, and no success bound changes.

Batch source migrations after their semantic adapters are ready, refresh the affected source
readers, and revalidate the aggregate/census. This note changes no `.prog` or `.qppm` source.

## Lookup row consumer prepared (2026-09-16)

`HoareLookupConsume.lean` passes seven clean checks, two dependency gates and two contract-use
gates in the immutable-import, read-only Lean check. Evidence:
`tmp/lookup-consume-snapshot-validation.json`. Its fiber amplitudes handle repeated caller
labels, its canonical embedding admits arbitrary real-wire labels with fresh product and
record bands, and `row_on_superposition` obtains the retained output from the supplied
`Block gLookupPPReq`. Dependency gates exclude both the raw lookup superposition theorem
and the implementation Block theorem from the consumer's proof closure.

The consumer concludes only equality after forgetting a caller-supplied list containing the
lookup records. It does not invent their distribution. This is the adapter the first table
row above needs; the concrete fourth-step composition must still use it and prove that later
statements avoid any records forgotten early. The main parent has not been repointed yet.
This module is outside `Audit.Hoare`, still needs its normal build, and adds no census count
or checkpoint. The prepared normal-helper build now includes it alongside the eleven
conditional helpers, and must wait until the active aggregate cache build completes.

## Placed arithmetic row consumer checked (2026-09-16, 20:13)

`HoareModAddSubConsume.lean` now passes seven clean checks, two dependency gates and two
contract-use gates. Evidence: `tmp/modaddsub-consume-snapshot-validation.json`. The read-only
check includes the existing coherent leaf source because that module's artifact is absent
from the immutable import cache. Both sources match the checked combined driver and all 705
immutable project imports remain unchanged. No build-cache artifact was written.

The consumer obtains arbitrary finite caller states from the row's source family at fiber
amplitudes. It requires the actual clean carry and record bands, preserves placement and
numeric guards, and concludes equality only after forgetting a list containing the leaf
records. Its proof closure excludes the raw arithmetic channel, implementation Block and
placed-row proof. Both use gates confirm that it consumes the supplied placed callee clause.
This is a generic adapter; the fourth-step parent has not been repointed to it yet.

This supersedes the immediately preceding pending-test note. The new module is now included
in `tmp/validate_conditional_foundations.py` with eleven conditional helpers and the lookup
consumer. That one normal build is still NOT RUN and must wait until the main aggregate
cache build finishes. It will check 77 owned clean gates, 20 dependency gates and 16 contract-
use gates. None of these additions enters the frozen aggregate closure or records checkpoint 11.

## Fourth-step lookup caller adapter checked (2026-09-16)

`HoareLoop4LookupConsume.lean` now passes five clean checks, one dependency gate and one
contract-use gate against the immutable import snapshot. Its input and output are the actual
fourth-step labels `g1` and `g2`; fiber amplitudes preserve interference even when caller labels
repeat. It consumes the supplied parsed lookup Block and concludes the retained marginal,
without using the lookup implementation or raw channel theorem. No distribution on discarded
records is inferred. Evidence: `tmp/l4lookup-consume-snapshot-validation.json`.

The final fourth-step row has not yet been repointed. The separately checked continuation
adapter proves that its actual suffix avoids these records and transports the promised
marginal through the whole step's prefix. Both modules are outside the aggregate closure
and are included in the pending normal helper build. The refreshed aggregate remains in progress;
checkpoint eleven has not yet been recorded. No `.prog` or `.qppm` changed for this adapter.

## Lookup continuation checked (2026-09-16)

`HoareLoop4LookupContinue.lean` passes four clean checks, one dependency gate and one
contract-use gate. The actual suffix after the first lookup avoids every discarded lookup
record. Its transport theorem therefore substitutes only the retained marginal, and
`command_of_lookup_row` uses the supplied callee Block inside the actual full fourth-step
command. The proof closure excludes both the raw lookup channel and the old whole-command
evaluation proof. Evidence: `tmp/l4lookup-continue-snapshot-validation.json`.

This is an established composition boundary, not yet the final parsed step row. The remaining
continuation must consume its own callees. The pending normal helper build now contains fifteen
modules with 86 clean, 22 dependency and 18 contract-use gates. It must wait for the current
aggregate build; all these helpers remain outside its frozen closure.

## Three supplied callee rows composed (2026-09-16)

The fourth-step composition now consumes the first lookup, placed modular addition and
masked add-back rows to derive its final retained coherent state. `HoareLoop4SubConsume`,
`HoareLoop4PrefixRows`, `HoareLoop4AddBackConsume` and `HoareLoop4AddBackRows` pass together:
17 clean checks, six dependency gates and seven contract-use gates, with zero missing gates.
The whole-command theorem uses all three supplied row hypotheses. Its dependency gate excludes
the old whole-command marginal/evaluation and the raw first-lookup, subtraction and add-back
step lemmas. Evidence: `tmp/l4-three-consumers-snapshot-validation.json`.

These modules are outside the frozen aggregate. The source-row repointing is drafted at
`tmp/l4-three-callee-draft/HoareLoop4StepContract.lean` but is neither installed nor checked yet.
The pending normal helper build includes nineteen modules, 103 clean checks, 28 dependency
gates and 25 contract-use gates. It must wait for the current aggregate build to finish.
The conditional second lookup, comparator, readouts, products, releases and masked phases
remain recursive-use obligations. This is not complete recursive consumption or checkpoint 11.

## Second lookup and source-row integration checked (2026-09-16)

The second lookup adapter consumes the supplied parsed lookup row on the actual `g7` flag-one
branch and derives the retained `g8` marginal. Its spectator scope preserves the earlier
readout and flag records. Five clean checks, one dependency gate and one contract-use gate
pass; the raw lookup channel and implementation theorem are excluded from its proof closure.
Evidence: `tmp/l4second-lookup-snapshot-validation.json`. The conditional continuation has not
yet been repointed to this adapter.

The uninstalled `HoareLoop4StepContract` draft also passes its eight clean checks and five
dependency gates using the three-row composition (first lookup, modular addition, add-back).
Its actual source-binding wrapper is retained. All checked input and immutable import hashes
are unchanged. Evidence: `tmp/l4-three-callee-draft/validation.json`. Installation waits for
the active aggregate freeze to finish; neither result establishes complete recursive use.
The pending normal helper build now contains twenty modules, 108 clean checks, 29 dependency
gates and 26 contract-use gates. Checkpoint eleven is still pending the refreshed aggregate
and fresh implementation census. No `.prog` or `.qppm` changed for these checks.

## Comparison row consumers checked (2026-09-16)

`HoareCompareConsume` and `HoareLoop4CompareConsume` pass twelve clean checks, three dependency
gates and three contract-use gates. The generic adapter reindexes the coherent source family
at fiber amplitudes and transports its comparison phase; the concrete adapter supplies the
fourth step's actual `g8` labels, table value, accumulator, placement and clean records.
Both obtain the result from the supplied placed row, with the raw comparison channel and
placed implementation excluded from the consumer closure. Evidence:
`tmp/l4comparison-consumers-snapshot-validation.json`.

The normal helper build now contains twenty-two modules, 120 clean checks, 32 dependency
gates and 29 use gates. It is still pending the aggregate cache build. The conditional-arm
composition and whole-command composition with five supplied rows are being checked outside
the frozen aggregate; neither is installed in the parsed step. No checkpoint or fresh census
claim follows from these helper checks.

## Five supplied call rows composed (2026-09-16)

`HoareLoop4ConditionalRows` and `HoareLoop4FiveCalleeRows` pass eight clean checks, three
dependency gates and five contract-use gates. The conditional arm consumes the second lookup
and placed comparison clauses; the full command also consumes the first lookup, modular
addition and masked add-back clauses. The final use gate confirms all five supplied proofs
occur in the proof term. Its dependency gate excludes the old whole-command proof, old
conditional-arm proof and all five corresponding raw step lemmas. Record transport uses
only the callee marginal and the suffix's proved avoidance of discarded records.
Evidence: `tmp/l4-five-rows-snapshot-validation.json`; all fourteen checked source inputs and
705 immutable project imports are unchanged.

The parsed step integration is drafted separately under `tmp/l4-five-callee-draft` and is
being checked, not installed. The live aggregate still contains the earlier step proof.
The pending normal helper build now contains twenty-four modules, 128 clean checks,
35 dependency gates and 34 contract-use gates. It waits for the current aggregate cache build.
Readouts, power products, product releases and masked phase flips still need coherent source
row migration and/or actual consumption. These helper checks do not record checkpoint eleven,
replace the pending fresh census, or establish full recursive closure.

## Parsed five-call source-row draft checked (2026-09-16)

The uninstalled `tmp/l4-five-callee-draft/HoareLoop4StepContract.lean` passes all eight clean
checks and five dependency gates, with no changed inputs/imports or missing gates. Its
`channel_from_requires` obtains both lookup Blocks, the placed modular-addition clause,
masked-addition clause and comparison clause, then uses the five-call composition. The actual
source family and parsed lowering wrapper are unchanged. The gate excludes the old whole-step,
conditional-arm and five raw step lemmas. Both table laws still come from the parsed source.
Evidence: `tmp/l4-five-callee-draft/validation.json`.

`tmp/install_l4_five_callee_integration.py` is prepared but NOT RUN. It requires recorded
checkpoint eleven, a successful normal helper build, matching frozen inputs and this checked
draft. It archives all checkpoint-eleven sources/evidence, installs the draft, marks current
aggregate validation pending, and prepares a new aggregate/binding/census/rehash pipeline.
It runs no build itself. No live parsed-row implementation or `.prog` was changed here.

The fourth-loop design note's description of the product bands was also corrected: they
contain all selected-bit monomials, not a one-hot word. This is a note correction, consistent
with the existing ANF sum and proof, not an additional paper bug or circuit change.

## Masked-phase row consumers and vent fold checked (2026-09-16)

Four new modules pass together: GE `HoareMaskedPhaseFamily`/`HoareMaskedPhaseConsume`,
Gidney `HoareMaskedPhaseConsume` and `HoareLoop4PhaseConsume`. Their twenty clean checks,
six dependency gates and five contract-use gates have zero missing gates. The finite-family
embedding preserves spectator wires and repeated-label interference; GE's supplied source
Block determines the phase. The Gidney consumer transports its supplied parsed row through
the existing definition-agreement proof. The fourth-loop adapter proves the actual call's
guard, table offset and sign, and its conditional vent fold consumes every supplied row.
The consumer closures exclude raw masked-phase and vent channel proofs.
Evidence: `tmp/l4-phase-consumers-snapshot-validation.json`.

The initial concrete sign adapter failed the axiom check because its own elaboration left
a placeholder. A dependency trace located it directly in that new proof. Fully qualifying
the phase-exponent definition and using explicit `congrArg` fixed it; all final checks pass.
No imported proof was bypassed or weakened. These modules remain outside the aggregate, and
the full fourth-step tail has not yet been repointed to the supplied masked-phase rows.

The normal helper build is now QUEUED by the one-shot dependency runner
`tmp/run_conditional_helpers_after_aggregate.py`, currently waiting in session 99453.
Do not start `validate_conditional_foundations.py` separately: the runner starts it only
after the main aggregate's successful exit. It may overlap the read-only census, but never
the cache-mutating aggregate build. The helper batch now has twenty-eight modules,
148 clean checks, 41 dependency gates and 39 contract-use gates. Its normal build is not
yet verified. The active aggregate session remains 23494; checkpoint eleven is still pending.

## Fourth-step tail consumes both vent row families (2026-09-16)

`HoareLoop4TailRows` passes three clean checks, one dependency gate and three use gates.
Its two phase steps consume the corresponding masked-phase Blocks; its tail consumes both
families while retaining the three proved sign cancellations, releases and final uncopy.
The proof closure excludes the old raw tail, old phase steps and raw vent-fold/channel proofs.
The only initial failure was an incorrectly qualified source-row name, now repaired.
Evidence: `tmp/l4-tail-rows-snapshot-validation.json`; all five source inputs and the immutable
705-import snapshot are unchanged. This helper is outside the aggregate. Product and release
channels remain raw, and the installed parsed parent has not yet been repointed to this tail.
The whole-step consumer and its source-row draft are being prepared separately.

## Whole fourth step consumes both vent families and five arithmetic rows (2026-09-16)

`HoareLoop4TailRows`, `HoareLoop4ConditionalTailRows`, `HoareLoop4WholeTailRows` and
`HoareLoop4WholePhaseRows` pass together: nine clean checks, five dependency gates and nine
use gates, with zero missing gates. The conditional-arm and whole-step adapters transport
a supplied retained tail result through the actual command, preserving discarded-record
avoidance. The final theorem supplies that result from the newly checked vent-consuming tail.
Its use gate confirms all five arithmetic-row hypotheses and both masked-phase row families
occur in the proof. Its dependency gate excludes the old whole, conditional and tail proofs
and the corresponding raw lookup, arithmetic, comparison and vent step lemmas.

Evidence: `tmp/l4-whole-phase-rows-snapshot-validation.json`; all 21 source inputs and 705
immutable imports match. These helpers remain outside the aggregate. The further parsed-row
draft under `tmp/l4-phase-callee-draft` is being checked and is not installed. The ready
five-call draft is preserved. Readouts, product preparation and releases still use their
lowered channel proofs and remain recursive contract-use obligations. Checkpoint eleven and
the current parser-refreshed aggregate/census are still pending; this is not a milestone.

## Parsed arithmetic and masked-phase source-row draft checked (2026-09-16)

The uninstalled `tmp/l4-phase-callee-draft/HoareLoop4StepContract.lean` passes eight clean
checks and five dependency gates. Its masked-phase row provider passes an additional clean
check and dependency gate, transporting the proved GE contract to the actual Gidney source
row. The full-step draft obtains both phase-row families at their actual cube offsets and
consumes them together with both lookup rows, modular addition, masked addition and comparison.
The source spectator families, actual parsed lowering binding and both source table laws
are unchanged. The source wrapper's gate excludes the old whole-step, conditional and tail
proofs, raw arithmetic/lookup/comparison steps, and raw vent fold/channel. All 23 checked
source inputs and immutable imports match; zero missing gates. Evidence:
`tmp/l4-phase-callee-draft/validation.json`.

The preferred next installer is now `tmp/install_l4_phase_callee_integration.py`, prepared
but NOT RUN. It supersedes the five-call-only installer for the next integration, preserves
that earlier draft, and still requires recorded checkpoint eleven, the successful normal
helper build, and matching frozen source inputs. It archives checkpoint-eleven sources and
evidence before installing, then prepares a fresh aggregate/binding/census/rehash pipeline.
It runs no build itself. Do not run both installers. The normal helper batch is queued behind
the running aggregate: 33 modules, 158 clean checks, 47 dependency gates and 48 use gates.
No cache build is overlapped. Readouts, product preparation and releases remain explicit
recursive-use gaps. No live `.prog`, parser, circuit body, outcome or parsed-row implementation
changed during this preparation, and no eleventh checkpoint is recorded yet.

## Product and release writer families checked (2026-09-16)

`HoareProductFamily`, `HoareProductFamilyChannels` and `HoareProductReleaseFamily` pass
21 clean checks and five dependency gates with zero missing gates. The preparation channel
maps the arbitrary spectator/amplitude family from a zero product band to its full monomial
word. The release family explicitly names fresh records, preserves its corrected record
mixture, and forgets those records only at the marginal boundary. Width zero and arbitrary,
including zero, amplitudes remain supported. No normalization premise is added.

Evidence: `tmp/product-family-preparation-validation.json`; all three source files and 705
immutable imports match the read-only check. These modules are outside the aggregate and
are preparation lemmas, not new parsed source rows or recursive-use edges. They reuse the
existing assertion semantics and lowered channels. The `.prog` rows, source binding,
Block/locality wrappers, basis consequences and caller consumers still need migration.
See `GidneyProductCoherentMigration_2026_09_16.md`, which records the required spectator ranges
and the old cross-paper field-equality wrappers that cannot remain unchanged after migration.

The draft errors were proof engineering: constant-zero writers use a fold distinct from
`writeBits 0`, one equality was reversed, and an arithmetic tactic needed the existing
positivity of `2^k` made explicit. They required no assertion weakening or new axiom. These
are not paper bugs. The normal helper batch now queues 36 modules, 179 clean checks,
52 dependency gates and 48 use gates behind the live aggregate build in session 23494.
The queue runner remains session 99453; do not start a second helper build. No new source
row, parser edit, outcome change, census count or checkpoint is claimed.

## Product and release local row templates checked (2026-09-16)

The five product-family modules now pass 32 clean checks and eight dependency gates, with
zero missing gates. `HoareProductFamilyFootprint` proves the exact assertion footprints.
`HoareProductFamilyRows` lifts both prepared channel results to local `BlockAt` templates
using the maintained reset-frame rule. Preparation names the complete physical spectator
range. Release names its fresh records only on input and proves the command avoids every
unnamed input wire. Its output names no additional wires. The proofs preserve arbitrary
surrounding states and width-zero release, without a normalization assumption.

These templates take a `SpecBlock` and its pre/post field equalities as hypotheses. They do
not manufacture a specification or implement a new parsed row. The actual `.prog` upgrades,
field bindings, source guards/binders, basis consequences and caller consumption still
remain. Evidence: `tmp/product-local-rows-validation.json`; all five sources and 705 immutable
imports match. They remain outside the frozen aggregate. The normal helper queue now has
38 modules, 190 clean checks, 55 dependency gates and 48 use gates; its build is still
sequenced after the aggregate. No implementation-census count or checkpoint changes here.

The footprint fixes only reconcile the existing complex-valued sum ranges with natural
indices, Boolean association and numeric evaluation. They require no new source premise,
axiom or circuit change and are proof-engineering fixes rather than paper bugs.

## Product-row consumer templates and future-record retention checked (2026-09-16)

`HoareProductFamilyConsume` uses a supplied local row at each amplitude instantiation to
determine its output on arbitrary finite coherent families. Fiber amplitudes preserve
interference between repeated labels. The preparation conclusion is a full channel equality;
the release conclusion initially forgets every wire at or above the record base.

`HoareProductReleaseConsume` shrinks that release discard set to the actual record band.
It applies the existing `marginal_pair_retain_spectators` rule: later wires are initially
and finally zero in the represented family, and the actual command avoids them. The
structural avoidance proof uses the existing lowered release footprint. It does not use
the release channel implementation to infer the output. Contract-use gates check all three
consumer endpoints use their supplied row. Dependency gates exclude the raw preparation
and release channels and their prepared-row implementation theorems.

The six-module read-only check passes 37 clean checks, ten dependency gates and three use
gates, with zero missing gates. Evidence: `tmp/product-consumer-preparation-validation.json`;
all six source inputs and 705 immutable imports match. The separately checked local-row
implementation templates remain recorded in `tmp/product-local-rows-validation.json`.

These consumers still take source field equalities and instantiated `BlockAt` rows as
hypotheses. The actual `.prog` migration, guard/binder discharge, parsed-call binding and
fourth-loop instantiation remain open. No new parsed implementation or parent-consumption
census edge is claimed. The normal helper queue has 40 modules, 199 clean checks,
59 dependency gates and 51 use gates, sequenced after the current aggregate build.
No circuit, success bound, parser or canonical `.prog` bytes changed in this preparation.

## Complete candidate source rows checked, not installed (2026-09-16)

`tmp/product-source-draft/Gidney2025.txt` is a complete uninstalled candidate of the canonical
program. Only the two product spec blocks change. The maintained source loader and parsers
read this candidate directly; `qparmspec_def`, `qparmspec_defs` and `prog_env` produce the
obligations, definition environment and gadget environment used by `ProductSourceRows.lean`.
The coherent product and release Blocks discharge their own parsed amplitude binders and
guards, and both endpoint theorems bind the actual candidate gadget call. No separate table
or guard-law hypothesis is left in these candidate row endpoints.

The combined check passes 44 clean checks and ten dependency gates, with zero missing gates.
Six source modules, the candidate text and all 705 immutable imports match their frozen
hashes. Parsed equalities confirm both original guards, outcomes, resources and declared
widths are unchanged; the complete parsed definition and gadget environments also agree.
Evidence: `tmp/product-source-draft/validation.json`. This is a candidate proof, not an
installed canonical row, aggregate checkpoint or implementation-census claim.

Installation is not ready. The current product family imports the release source-row module
for numeric support. Before replacing that module with its coherent row, move the reusable
numeric writer/cell/width/lowering facts to a support module while retaining their namespace
and proof gates, then point the family at that support module. Replace the obsolete
`powerProduct_matches_ge2021`, `g25_powerProduct_row` and `powerProduct_transport` basis-field
wrappers together with their callers. Keep every actual parsed row implementation covered.

CainXu has two affected dependencies: its prepared product wrapper and its universal release
wrapper. `CainXu2026.HoarePowerProductRelease.parsed_block` currently transports the entire
older Gidney release row by field equality. It cannot remain unchanged after Gidney's coherent
migration. A separate uninstalled CainXu basis adapter is being checked from the numeric
lowered leaf, using CainXu's own parsed clause; it must not depend on the migrated Gidney row.
The canonical `.prog` files remain unchanged. Install all wrappers together, run source-aware
refresh, and revalidate the complete aggregate/bindings/census before claiming migration.

## CainXu release-row migration adapter checked (2026-09-16)

The uninstalled `tmp/product-source-draft/CainReleaseBasis.lean` proves CainXu's existing
canonical release row and its actual parsed call independently of Gidney's release state
row. It uses the already checked numeric lowered leaf, its writer facts, and agreement of
the reachable definitions. All eight clean checks and the dependency gate pass. That gate
excludes Gidney's release Block, prepared local-row implementation and source-bound guard
theorem. The candidate parses CainXu's own `CainXu2026.prog` clause directly.

Evidence: `tmp/product-source-draft/cain-release-validation.json`; the source draft, canonical
CainXu source and 705 immutable imports match. This preserves an existing basis contract
during Gidney migration; it does not establish complete coherent recursion for CainXu and
does not change a census count. The live wrapper remains unchanged until coordinated install.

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

## Coordinated product migration and source consumers checked (2026-09-17)

The complete candidate now passes a combined check of 16 modules: 84 clean
checks, 22 dependency gates and 7 contract-use
gates, with no missing gate and unchanged inputs and 523 frozen imports.
The 12-file migration includes both coherent Gidney source rows, numeric-support extraction,
obsolete basis-field transport removal and both affected CainXu wrappers. The existing
CainXu universal product proof and its independently proved release row remain attached to
their own unchanged source clauses. The candidate's import graph is acyclic (539 modules).

`HoareProductSuperpositionConsume` embeds arbitrary finite caller families, preserving repeated
label interference. `HoareProductSourceConsume` consumes the actual parsed candidate rows at
their amplitude binders and proves their own unchanged requires clauses from the layout.
Its dependency gates exclude the row implementation and raw channel theorems; both row
arguments pass contract-use checks. Release keeps the actual record band and requires the
explicit future-record cleanliness used by its checked marginal-retention rule.

Evidence: `tmp/product-source-draft/integration-validation.json`. This is a source-bound
candidate check, not a canonical migration or an aggregate/census milestone. Installation
must copy the coordinated replacements together, refresh all source readers and run the
aggregate, fresh bindings/census and final live rehash. The fourth-step parent still needs
instantiation of these product consumers and composition of their release marginals.
The conditional-ensures extension and A2 remain uninstalled. No success bound was weakened.

The first candidate check exposed a fresh-constant unfolding issue in the CainXu wrapper
and a private helper collision in the combined driver. Both were repaired before this pass.
These were proof/module engineering issues; they do not establish a paper bug.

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

## Product action adapters checked; caller specialization drafted (2026-09-17)

`HoareProductActionConsume` consumes the actual coherent source rows and presents their
specified outputs in the existing caller action notation. Four clean checks, two dependency
gates and two contract-use gates pass with 523 immutable imports and unchanged inputs.
The gates exclude raw product/release channel proofs and the source-row implementations.
Evidence: `tmp/product-source-draft/action-consume-validation.json`. This helper is outside
the aggregate; it does not yet establish a new parent-consumption census edge.

Four further modules draft the fourth-step specializations and tail composition. They have
not yet compiled. Their release consumer uses the specified marginal, then commutes record
forgetting through commands that avoid those records; it does not infer a full record mixture
from a marginal row. Future wires must be zero for the checked retention rule. The actual
prepared fourth-step family has spectator words bounded by `2^cb`, supplying exactly that
fact. The general old channel helper allows arbitrary future spectators, so the new source
wrapper must use the bounded prepared family and then its existing local frame. No future-zero
guard is to be added to the parsed source. This is a caller-proof scope issue, not a paper bug.

The canonical coherent product/release source migration is installed and its source-aware
aggregate pipeline is running in session 42051 (`tmp/product-integrated-run.log`). The prior
phase integration passed 4731 jobs and its fresh census and root/snapshot rehash; Gidney's
consumed count is 19/48. Product migration has no aggregate milestone until its new pipeline
passes. A guarded recorder is ready at `tmp/record_product_migration.py`.

The conditional-ensures candidate is being checked with the complete AST-dependent source
closure (45 modules), read-only and outside the installed framework. Its parser, source-owned
row judgments and full judgment remain uninstalled. The census classifier now rejects malformed
JSON records and missing row inventory, and its seven classification fixtures pass; this is
not an actual conditional implementation census. The user-selected route remains conditional
ensures. Repair A2 is still unapplied, `.qppm` is untouched and success bounds are unchanged.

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

## Both fourth-step product calls checked (2026-09-17)

The two-module product caller prefix passes nine clean checks, four dependency gates and
four contract-use gates over 695 frozen inputs and 688 immutable imports. Both actual
fourth-step product calls consume the supplied coherent source row. The low-half width
proof now uses a direct inequality from the layout instead of an unsuccessful `omega` call.
Evidence: `tmp/loop4-product-caller-draft/prefix/validation.json`. The separate exact
record-marginal adapter also passes, with 532 frozen inputs and 526 immutable imports:
`tmp/loop4-product-caller-draft/record-marginal/validation.json`. Its first isolated harness
omitted the meaning namespace; the corrected harness uses the source's actual namespace.
No source theorem was weakened. The previous ten-label check is historical at its recorded
whole-file hash; the changed code is the product consumer below that check's extracted part.

The release-call check is queued in session 79340; the full eight-module caller check is
queued in 14114. The main source-aware product aggregate remains active in session 42051.
The parsed step replacement remains uninstalled and no new parent-consumption census edge
is claimed before its complete check, aggregate and fresh census.

The authorized conditional framework has a checked seven-file installation plan and guarded
installer at `tmp/install_conditional_framework.py`. Its pending normal aggregate/census
pipeline is `tmp/run_conditional_framework.py`, prepared by
`tmp/prepare_conditional_framework_pipeline.py`. They have not run. The gate collector was
checked against all 541 clean, nine dependency and ten use markers from the combined proof;
it explicitly handles Lean mutual blocks. Install only after recording the fourth-step
caller integration. Actual conditional rows, record placement, fixed-word outcomes and A2
remain open. `.qppm`, circuit bodies and success bounds are unchanged.

**Current validated continuation of checkpoint eleven (2026-09-17):** the two
Gidney product rows now quantify arbitrary spectator amplitudes, and their actual parsed
calls have checked implementations. Both affected CainXu rows still have implementations
bound to their own unchanged source clauses. Guards, gadget bodies, resources and outcomes
are unchanged. The source-aware aggregate and extra source-consumer target passed
4741 jobs over 1315 frozen inputs (1311 aggregate),
with 84 clean checks, 22 dependency gates and
7 use gates in the migration modules; none is missing.
Fresh bindings/census and live/snapshot rehashes passed. Gidney has 49 rows,
48 with implementations, 34
call-bound and 19/48 consumed. Its only row without
an implementation theorem is `gApproxModexp`. These counts do not establish complete recursive
adequacy or final outcomes. The fourth-step product/release caller adapters remain outside
the aggregate; conditional third-loop rows, readouts and repair A2 remain open.
Evidence: `tmp/product-integrated-validation.json`, the fresh implementation census and
post-census rehash. No `.qppm` edit or success-bound weakening occurred.

## Fourth-step product/release caller candidate installed (2026-09-17)

All eight candidate modules pass against 726 immutable imports and 739 frozen inputs:
33 clean checks, 15 dependency gates and nine contract-use gates, with no missing gates
or changed hashes. The final release-call fixes use explicit proof holes to keep layout,
future-zero and locality proofs in the correct argument order. No statement was weakened.
Both actual product calls and both releases are consumed by the tail and parsed step proof.
The release marginals commute only through commands that avoid the forgotten records.
The prepared spectator family provides future-wire zeros without a new source requirement.

After the source migration's validated aggregate and census were recorded, this exact
candidate replaced the parsed step wrapper. The new normal aggregate and fresh census
are pending; no additional consumption count or recursive closure is claimed yet.
Evidence: `tmp/loop4-product-caller-draft/validation.json` and `install-manifest.json`.
The former validated product-migration closure is archived. The conditional framework
remains a checked candidate until the new caller aggregate is recorded.

**Current validated continuation of checkpoint eleven (2026-09-17):** the actual
parsed fourth-step proof now consumes the coherent product and release rows for both halves,
in addition to its arithmetic and masked-phase rows. The fourth-loop parent still consumes
the coherent step. Release rows compose through their marginals, and the parsed prepared
spectator family supplies the clean future wires without any new source guard.
The aggregate passed 4748 jobs over 1322 frozen inputs, with
33 clean checks, 15 dependency gates and
9 use gates in the eight integration modules; none is missing.
Fresh bindings/census and live/snapshot hashes passed. Gidney has 49 rows,
48 with implementation theorems,
34 call-bound and 21/48
consumed. The census confirms `gLoop4Step` consumes `powerProduct` and `powerProductRelease`.
Its only row without an implementation theorem is `gApproxModexp`; these presence counts
do not establish full semantic adequacy. Readout consumption, conditional third-loop rows,
repair A2 and final outcomes remain open. No source clause, circuit, success bound or `.qppm`
changed in this caller integration. Evidence: `tmp/l4product-callers-integrated-validation.json`,
the fresh census and post-census rehash.
