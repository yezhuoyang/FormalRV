# Coherent readout row with the existing function binders

Status: the uninstalled parsed source row, exact outcome and contract-consuming
channel bridge pass read-only Lean checks. Canonical caller migration and
normal-module/aggregate validation remain open; no canonical bound has changed.
Finish the staged A2 installation before changing this shared callee.
Do not run `tmp/repair_x_readout_source.py`.

The remaining `mxDescending` use edges need the branch phase as well as the
source's exact uniform probability. Uniform X readout is false for an arbitrary
coherent input. It holds for a graph state: the measured word is a function of
the retained computational-basis label. Existing graph-weight and graph-retention
helpers establish the relevant physical facts, including duplicate family labels.

The parser already supports multiple function binders through the file's `amps`
header: `PCtx.amps` determines whether an application becomes `SExpr.amp`.
An unbounded prefix binder quantifies a function `Nat -> Complex`. Such a function
can also occur inside the existing `bit` expression. A second source-declared
function `beta` can therefore describe the word associated with a retained label;
it need not be a new language constructor, table input or circuit argument.
The function is logical data in the row, instantiated explicitly by each caller.

Use source-authored numeric definitions, schematically:

```
putData(y) = sum k<W . bit(y,k) * 2^(base+stride*k)
putRecord(m) = sum k<W . bit(m,k) * 2^(cb+k)
clean(z) = product k<W . (1-bit(z,base+stride*k)) * (1-bit(z,cb+k))
phase(m,y) = (-1)^(sum k<W . bit(m,k)*bit(y,k))
```

All parameters and products must be written in the actual QParamSpec syntax.
The existing source geometry makes the two selected bands disjoint. For every
`z < 2^dim`, `clean(z)` is zero or one; a nonzero summand has zeros on both bands.
The source assertions can then name all physical wires with one writer:

```
forall mr < 2^W, alpha, beta:
  assumes sum z<2^dim . alpha(z)*clean(z) |z+putData(beta(z))>_q[0,dim)
  ensures sum z<2^dim . alpha(z)*clean(z)*phase(mr,beta(z))/sqrt(2^W)
                         |z+putRecord(mr)>_q[0,dim)
  given c[cb-top,cb+W-top) = mr
  outcomes Pr[c[cb-top,cb+W-top) = mr] = 1/2^W
```

Retain the original geometric guard and resource claims, and explicitly require
`top <= cb`. The caller must identify the assertion context's record origin with
`top`. This is an underflow/placement guard, not a probability assumption.
The clean mask is part of the assertions; no normalization or support premise
about `alpha` is added to `requires`. Physical validity of an actual input proves
the normalization needed for the outcome claim. `bit(beta(z),k)` uses the existing
numeric semantics, so no assumption that `beta` has complex-natural values is
needed for the abstract row. Actual callers may use natural-valued functions.

Proof obligations before installation:

1. Parse and pin these exact source expressions and every binder. Verify that no
   old source requirement or resource/outcome claim disappears.
2. Prove the mask and insertion arithmetic from the authored definitions. On
   clean labels, insertion preserves every spectator bit and is injective through
   the retained label. Establish all wire bounds from the parsed guard.
3. Bind the actual parsed readout body to its maintained instrument. Use its
   selected branch, classical reconstruction and graph-weight lemmas to prove
   `SourceRow` and `SourceSemanticAt`, including the unchanged equality bound.
4. Recover the former basis-word row by explicit function instances and grouping
   spectator amplitudes. Repair every current caller without assuming a stronger
   readout statement. This is necessary to preserve existing proofs.
5. At coherent call sites, derive the graph word as a function of the retained
   label, supply the actual fresh record band, and consume the new row. Replace
   the raw readout channel uses only after their source handoffs are proved.
6. Rebuild source bindings, freeze and rehash the aggregate, run the implementation
   census, and separately audit recursive call-site closure.

This proposed row generalizes the former basis input while preserving its exact
uniform bound. It does not cover arbitrary coherent data states such as an
unrecorded `|+>` with no distinguishing retained label. It also does not solve the
third-loop parent's indexed record selection or reverse phase consumption.


## Parsed graph-row draft and retained-label lemma, 2026-09-18

The uninstalled full-source candidate in `tmp/readout-graph-candidate/candidate.prog`
now parses. Ten Lean pins check its three binders, input, output, selected record,
unchanged exact `1/2^W` outcome, all seven resource keys, actual gadget body, and
preservation of the former guard with the explicit origin bound. The amplitude
products need an explicit `*` before the ket; the first two drafts failed parsing
and are preserved. Guard association is proved from separate exact syntax pins,
avoiding the generated-constant realization issue of `simp [row]`.

`tmp/HoareXReadoutRetainedLabelDraft.lean` proves that equality after a readout
preserves the complete retained label, that a word determined by this label
preserves label equality, and that physical graph inputs have the same exact
uniform probability. Its read-only check passed three clean and two dependency
gates. It still awaits a normal module build. These are helpers, not a proved
source row; no canonical source or success bound has changed.

Evidence and remaining obligations are in `tmp/readout-graph-candidate/draft.json`.
Insertion and mask semantics, the conditional source proof, recovery of the
former basis row, and all coherent caller handoffs remain open. Complete the
running A2 migration before installing any readout-source change.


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


## Numeric readout graph channel, 2026-09-18

The numeric graph-family proof now checks the complete selected branch and its
exact `1/2^W` probability under the maintained `ValidState` judgment. It uses
the existing readout channel, clean-label injectivity and the authored parity
phase. No amplitude normalization requirement was added. The labels and family
drafts passed eight new clean gates and three dependency gates; the combined
check also repeated five earlier clean gates and two insertion axiom audits.
The one failed family check was a missing lambda reduction before rewriting;
its log is preserved, and `readout-graph-family-check2.log` is the successful check.

These are read-only helper checks, not a source-row closure or paper checkpoint.
The next step is evaluating the three authored definitions and the full ket
assertions through `SExpr.evalF` and the maintained assertion semantics. The
arbitrary complex family `β` must retain its existing integer-floor bit meaning,
including negative values; converting it directly with `toN` would be wrong.
The candidate source, all callers, and normal module validation remain pending.


## Parsed readout assertions and selected density, 2026-09-18

The three source definitions now evaluate to the proved insertion, clean mask
and parity sign through the maintained `SExpr.evalF`. The finite word encoding
also handles negative or nonintegral complex values of the arbitrary `β` family.
Both complete parsed ket assertions agree with the channel families. The
selected output equals the source's subnormalized target, and its probability
is exactly `1/2^W` for a `ValidState` input. The combined read-only check passed
36 clean gates and 11 dependency gates, plus the source/axiom pins.
Evidence: `tmp/readout-graph-density-check2.log` and its checked combined source.

The first Hoare wrapper exposed a draft binding mistake: `mxDescending` declares
`q: base + stride*W`, not `q: top`. The new `top` expression is an explicitly
supplied assertion-record origin; it cannot silently be identified with that
declaration. The wrapper must prove its chosen origin matches its assertion
context, and the absolute gadget-call context must supply origin zero. The
declared width pin has been corrected. This was a draft-proof/design mistake,
not a change to the paper circuit or a newly established paper bug.

SourceRow/SourceSemanticAt wrappers and the actual gadget binding are still under
verification. Canonical source installation, former basis-row recovery and all
callee handoffs remain open. No paper checkpoint or fully closed row count is
claimed. The prospective A2 aggregate remains the sole cache-mutating build,
session19445; its 1467 inputs stay frozen. The checked-source installer is now
drafted at `tmp/install_checked_a2_sources.py`, but has not run and requires the
aggregate plus a fresh repaired-source census before it can change shared files.


## Parsed readout row and first consumer checked, 2026-09-18

The uninstalled graph-source candidate now has checked `SourceRow` and
`SourceSemanticAt` proofs for all three authored binders. The outcome remains
exactly `1/2^W`. `parsed_rows` binds them to `mxDescending` lowered from that
same parsed candidate; `absolute_parsed_rows` supplies record origin zero for
literal gadget calls. Arbitrary complex `β` retains the source bit semantics.

The separate `ReadoutGraphConsume.at_row` accepts an abstract source-row proof
and extracts its selected branch and classical reconstruction. Its use gate
checks that the row hypothesis is consumed, and its dependency gate excludes
both the implementation wrapper and the raw selected-channel theorem.
The successful combined read-only check is
`tmp/readout-graph-semantic-check3.log`: 55 clean, 16 dependency and one use gate,
plus the existing source and insertion axiom pins. No admission or new axiom
was accepted. Twelve ordinary modules are prepared but not yet built normally.

This is a proved candidate source row, not a canonical checkpoint or a count
of fully chained audited specs. Former basis recovery, actual parent handoffs,
normal module validation, source installation and fresh aggregate census are
still required. Complete the frozen A2 aggregate and migration before changing
the canonical readout row. The full-family consumer is the next proof step.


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


## Caller probabilities and mixed spectator recovery, 2026-09-18

The uninstalled readout draft now consumes its abstract parsed row on an actual
caller family, and consumes its outcome clause for the exact probability
`1/2^W`. Constant measured words recover the basis-family mixture. The maintained
Kraus support rule then recovers the former reset assertion for arbitrary
supported matrices, including correlated or mixed spectators. The legacy
`BlockAt` bridge consumes the new row rather than the former implementation.

The combined read-only check `tmp/readout-graph-caller-check9.log` passed
83 clean, 25 dependency and ten contract-use gates. No forbidden axiom or
implementation bypass was accepted. Nineteen ordinary modules are prepared at
`tmp/readout-graph-modules2`; their normal build and canonical migration remain
pending. These checks do not increment the count of fully closed audited specs.

Canonical installation requires a dependency refactor: the present readout
instrument imports the old source-bound contract module, and `SemanticProof`
pins the old binders and assertions. Numeric command/geometry dependencies must
be separated before installing the stronger row, then existing callers must
derive their cells or basis assertions from the new source row. Preserve the
old-row comparison as an explicitly archived baseline, not an alias for the
changed canonical spec. Fourth-loop readout handoffs are under direct checking.
The A2 aggregate still owns the only cache-mutating build.


## Both fourth-loop readouts consumed in the full composition, 2026-09-18

The draft now derives each fourth-step readout channel from the graph row on
its actual input family: `g3` for the first lookup and `g8` for the comparison
lookup. In both cases the retained address determines the measured word and
the caller supplies fresh physical records. The comparison's preceding phase
is retained in the caller amplitudes.

`Loop4ProductGraphRows.command_marginal_of_rows` consumes eleven supplied row
proofs: five arithmetic/lookup/comparison rows, both readout rows, both phase
row families, the product rows and the release rows. Its dependency gate
excludes seventeen raw channel/composition shortcuts, including both old
readout step lemmas. This is a conditional composition result, not an assertion
that every callee is already recursively closed.

The complete read-only check passed 97 clean, 31 dependency and eighteen use
gates in `tmp/readout-graph-loop4-check9.log`. Twenty-four normal modules are
prepared at `tmp/readout-graph-modules3`; normal validation, canonical readout
source migration and final source-row integration remain open. No fully closed
spec count or paper checkpoint is incremented by these candidate checks.


## Readout dependency split prepared, 2026-09-18

`tmp/readout-core-split` extracts the existing geometry, commands, lowering and
measurement proofs into `HoareReadoutCore`, preserving their declarations and
names. The instrument imports that core, while the source-bound X-readout row
stays above it. The extracted core passed eight clean gates and one dependency
gate in a direct read-only check. The two wrapper/import edits and the complete
normal-module graph still need validation; no canonical file changed.

This extraction removes the dependency obstacle to implementing the new row
through the existing instrument. Canonical source pins and old caller interfaces
still require migration; the extraction itself closes no semantic obligation.


## Fourth-step call bindings checked; normal source-row adapter queued, 2026-09-18

Both actual call contexts now satisfy the graph row's value/origin interface.
The state and exact outcome contracts hold under all authored binders at each
call. The two substituted call statements parsed from `gLoop4Step` lower to
those same commands, and the candidate/canonical readout gadget definitions
agree. `readout-graph-loop4-check10.log` passed 106 clean, 34 dependency and
eighteen use gates, including nine new binding declarations.

The next source-row adapter re-points the prepared fourth-step contract to this
composition. Its direct check11 failed at import, before proof elaboration,
because the ongoing source refresh was rebuilding `Resource.Bindings.olean`.
No source-row-adapter proof is counted as checked. It is queued as the 26th
module in `tmp/readout-graph-modules5`; the preceding 25 modules retain their
checked combined evidence. After A2 source refresh and recording, run
`tmp/build_readout_graph_normal.py --round normal-check1` (default package5).
Canonical readout migration and full recursive closure remain open.

## Concrete canonical readout migration boundary

The stronger conditional source row cannot keep the old `mx_blockAt` signature:
that signature asserts the old unconditioned basis postcondition directly as the
new spec's `BlockAt`. Recover the old caller guarantee as a derived cells theorem
from `ReadoutGraphSupport.reset_support`, while binding the actual new spec with
`SourceRow` and `SourceSemanticAt`. Do not alias the archived old row under the
canonical `gMxDescendingReq` name or merely change dependency-gate citations.

The source-preserving core extraction moves the existing declarations below
`mx_blockAt`'s import boundary. `HoareXReadoutInstrument` can import that core;
the new source-row implementation can then sit above the instrument without a
cycle. Before installing the new `.prog` row, migrate these interfaces together:

- `SemanticProof`: remove/move its old `mx_binders`, `mx_assumes`, `mx_ensures`,
  and `mx_requires_eq_mz` pins. Keep `gMxDescendingReq` bound to the actual source.
- `HoareReadoutGraphValues` and `HoareReadoutGraphSyntax`: bind the authored
  definitions and row to the canonical source, preserving their checked AST pins.
  Move `oldRow` to an explicit immutable old-source archive for comparison only.
- `HoareReadoutContracts`: provide the new row instances and derive basis/cells
  recovery by consuming them. The existing geometry, lowered command and frame
  theorems remain reusable. Readout contexts must provide `top = 0` at the literal
  absolute call; the declared gadget width is still `base + stride*W`.
- `HoareXReadoutOutcomes` and `HoareLoop1ReadoutContract`: use the new conditional
  state/outcome interfaces at all three binders. The old basis-only semantic
  signatures cannot be retained as if the source assertion had not changed.
- `HoareAdderReadoutChain` and its callers: recover the same supported-cell reset
  and retained arithmetic result through the new row. Update the old
  `mx_blockAt` dependency gates only after the proofs use that recovered theorem.

The first-loop call-binding theorem `readout_contract_at_iteration` currently
has no external theorem caller. Its existence therefore does not establish that
the coherent first-loop parent consumes the readout row. That handoff remains a
separate obligation, analogous to the two fourth-step graph consumers checked
here. Preserve this distinction in the recursive-use census and closure claims.


## Readout source and caller migration staged, 2026-09-18

The 27-module normal package at `tmp/readout-graph-modules6` adds a cells consumer
that takes the coherent source row as a proof premise, then recovers the old
arithmetic reset guarantee on mixed spectators. This module and the fourth-step
source-row adapter remain unchecked; the previous 25 modules retain their direct
combined-check evidence. Run its normal build after the A2 source refresh ends.

`tmp/readout-canonical-migration` stages 43 paths, including the stronger `.prog`
row, the dependency core extraction, all old reset callers, the all-binder
state/outcome interface and the fourth-step source-row consumption. The staged
import closure has no cycle. No staged change has been installed or Lean-checked.
The former row is explicitly parsed from a preserved historical `.prog`; the
live `gMxDescendingReq` remains bound to the new canonical source. It is never
aliased to that historical row. All seven resource expressions and the exact
readout probability are preserved.

The staged validator requires a successful normal readout build and completed
A2 refresh before running. It freezes the full import/source closure, refreshes
bindings, checks every gate and archives successful or failed closures before
any retry. Its log filter recognizes only the existing verifier's exact negative
self-test as an expected rejection; other errors or rejected proofs fail it.
The first-loop coherent parent handoff, third-loop coherent parent, complete
recursive use and final outcomes remain open. No closure count is incremented.


## Coherent readout normal modules validated, 2026-09-18

The 27 normal modules, including the fourth-step source-row
adapter and arithmetic cells recovery, passed the maintained source-aware build:
4215 jobs, 116 clean gates,
41 dependency gates and 19
contract-use gates. Zero gates are missing, all 817 frozen
inputs are unchanged, and every inherited A2 input remains unchanged.
Evidence: `tmp/readout-graph-modules7/normal-check2/validation.json` and its archived full closure.

The fourth-step source row now checks through the eleven-row composition in this
isolated candidate. The cells recovery consumes the stronger source row and
excludes the old reset implementation and raw reset support theorem. This does
not install the new canonical readout row or certify recursive closure.
The separately staged canonical migration still needs source-aware aggregate
validation and a fresh census before installation. No paper is counted complete.


## First-loop caller preflight and marginal composition draft, 2026-09-18

The read-only combined interface preflight passed nine clean gates and four dependency
gates. It includes the migrated conditional readout state, exact probability, actual gadget
binding, reset recovery and the first loop's all-binder call instance. Evidence:
`tmp/loop1-readout-binding-preflight2.log`.

The first preflight exposed a proof elaboration error in the iteration wrapper: `at_row`
was inferred at the values before binding `mr`. The checked correction explicitly supplies
the bound values and simplifies the unchanged command parameters. Statements, source clauses,
circuit bodies and probability bounds are unchanged. This is a proof integration repair,
not a paper or transcription bug. The frozen aggregate-check1 still contains the earlier
wrapper. Preserve its failed closure before applying `tmp/repair_readout_iteration_binding.py`
and retry with unchanged-source refresh inheritance.

The first-loop consumer draft now supplies copy, product, readout and release rows and
composes retained marginals through the maintained Hoare range rule. The release consumer
uses the existing full spectator theorem: only its own record band must be fresh. Arbitrary
future spectator correlations are retained. No uniform distribution is inferred from the
release row's `outcomes none` clause.

These new consumer proofs are NOT yet validated or installed. Earlier direct checks stopped
at dependencies being rebuilt or the old/new readout core collision, before elaborating the
draft. A combined read-only preflight is now checking the source modules together; the normal
module build and source-aware aggregate remain required afterward.

The first-loop adder still uses its raw coherent channel. Its authored `gidneyAddNoCarry`
contract remains a basis arithmetic row, so this work does not close that coherent use edge
or certify complete recursive consumption. Inline table and vent proofs also remain explicit
parts of the parent's implementation. No strict closure count or paper checkpoint increases.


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
