# Records required by the third-loop conditional parent

This refines the authorized conditional-ensures route. It does not change the circuit or
any source obligation, and it does not establish a paper defect.

The single `gLoop3Step` needs its persistent wrap record after the documented A2 repair.
The enclosing `gLoop3` also performs an X readout after each result/helper swap. Those
readings must remain available to the coherent parent proof. A conditional parent over
only the contiguous wrap-record band is not justified by the step proof alone.

The author's local source is
`Library/2505.15917/software/gidney2025-code/assets/gen/detailed_example_code.py`:
`loop3` saves `Q_helper.mx_rz()` after swapping, and `unloop3` pops this mask and applies
`qpu.cz(Q_helper, phase_mask_from_helper_during_compute)` before its corresponding swap.
The parsed `gLoop3` likewise calls `mxDescending` after `accYSwapG`; its consumer is the
`ventCorrectAt` call in `gUnloop3Round`. This is a paper-faithful deferred correction.

Write `L = 2^(2*w3) - 2*w3 - 1` and
`S = 2^(2*w3) - 2*w3 + 3*ell`. For outer trip `j`, the swap-readout band is

```
cb + L + (j-2)*(W3b*S + ell+1) + W3b*S
  ... + ell
```

The step wrap records occupy
`recBase + (j-2)*W3b + k`. The swap bands are separated by scratch records and are
separate from the wrap band. For reading `s_j`, the swap readout contributes
`(-1)^popcount(s_j AND oldResult_j)` to the amplitude. The coherent contract must carry
this sign until the actual reverse `ventCorrectAt` consumer cancels it, together with
the wrap signs retained by the new canonical add-back row. Forgetting these readings
without proving their phase cancellation would lose information needed by the QFT.

The current `given` clause selects one Band. Band has contiguous, strided and singleton
forms; the full set above is not in general one such band. Before installing the full
parent row, resolve its record selection explicitly. Two implementation possibilities
are an ordered list of source-authored conditions, or one enclosing interval with a
proved account of every additionally selected scratch reading. The latter cannot be
inferred from a callee row that has already forgotten those scratch records. No choice
has been implemented here. This is a remaining contract/composition design obligation
within the user's authorized conditional-ensures route, not a reason to uncompute the
paper's deferred flag locally.

The immediate step remains independent of this parent issue: finish its source-bound
coherent channel with A2, consuming the canonical conditional add-back row. Keep the
full parent and reverse-loop phase agreement explicitly open until all live masks
have a source representation and proved consumers. No success bound is weakened.

## Checked projector algebra, 2026-09-17

`FormalRV/QParamSpec/Hoare/RecordJointSelection.lean` now proves that the maintained
band projectors commute, selecting one source band preserves classical reconstruction
on another, and two classical bands admit a joint branch reconstruction. A read-only
Lean 4.29.1 check passed all six clean gates and its dependency gate. This module is
outside the running aggregate closure and has not yet received a normal module build.
Evidence: `tmp/record-joint-selection-validation.json`.

The language representation remains open. In particular, the number of swap bands
depends on `W3a`, so a fixed finite list of clauses alone is insufficient for the general
parent. A source-level indexed collection or equivalent band expression must retain
that parameter dependence. The checked algebra does not by itself install such syntax,
prove a parent row, or discharge any reverse-loop phase agreement.


## Checked conditional continuation, 2026-09-17

`FormalRV/QParamSpec/Hoare/RecordChannelFrame.lean` proves that the existing channel
commutes with source-band selection when it avoids those records, preserves their
classical reconstruction, and composes a conditional postcondition with a following
contract. The composition gate verifies use of both supplied contracts. This is the
adapter needed for the step's final address uncopies after conditional add-back.

A read-only Lean 4.29.1 check passed five clean gates, one dependency gate and one
contract-use gate. Evidence: `tmp/record-channel-frame-validation.json`. The module
is outside the active aggregate closure and awaits a normal build. This does not
prove a third-loop source row or install A2.

## Representation plan for the authorized route, 2026-09-18

An ordered, parameter-dependent collection can select exactly the live masks:
first the contiguous wrap band of length `(W3a-2)*W3b`, then, for each
`u < W3a-2`, the swap-readout band of length `ell+1` at
`cb + L + u*(W3b*S + ell+1) + W3b*S`. Its concatenated width is
`(W3a-2)*(W3b+ell+1)`. A single natural reading can encode the bits in that
explicit order. The source row can then state each wrap and swap sign using
the corresponding slice of the reading.

The language needs a source-authored indexed collection, with its binder scope
and ordered wire interpretation defined explicitly. The existing single-band
selection must retain its meaning. Before using such syntax in the parent,
prove the collection's wire bounds and absence of duplicates from the actual
parent guard, connect selection to the existing record projectors, and extend
classical reconstruction and conditional composition by finite induction.
The already checked two-band algebra supplies the induction step; it does not
by itself prove this generalization.

The full parent must also use a valid classical origin for the earlier swap
bands. The step-only call adapter places that origin at `recBase`, which is
after these bands and therefore cannot be reused unchanged. The parent source
must explicitly guard its relative endpoints against underflow, and its caller
must prove that guard for the actual assertion context. An origin at or before
`cb` would cover both kinds of retained records; this is a placement obligation,
not an assumption supplied by the step-only adapter.

This plan does not select an enclosing scratch interval, drop any saved mask,
assert uniformity for arbitrary coherent readout inputs, or change a success
bound. It remains unimplemented. The full parent row still needs its source
amplitude/phase formula and the corresponding reverse-loop consumers. First
complete the canonical migration of the independently checked repaired step.


## Finite record collections checked, 2026-09-18

`Hoare/RecordCollection.lean` proves that a finite collection of the maintained
record selections preserves classical records and commutes with a command that
avoids them. Its reconstruction theorem sums every reading of a parameter-sized
list of classical bands. A read-only Lean 4.29.1 check passed five clean and two
dependency gates; the check inlined the unchanged joint-selection helper.
Evidence: `tmp/record-collection-validation.json`. The new module is outside the
canonical aggregate and still needs a normal module build. All 1376 canonical
aggregate inputs and three metadata files rehashed unchanged.

This is supporting algebra, not a closed source spec. Indexed source syntax,
ordered wire bounds and uniqueness, the full coherent parent phase formula,
reverse-loop consumption and the final outcome claims remain open.

## Minimal indexed-band direction, 2026-09-18

A single ordered, mapped band can represent the required collection without adding
another conditional field to `SpecBlock`. This is a design direction, not installed
syntax or a proved parent. Extend `Band` with one constructor containing a space,
an index binder, a count expression and a wire expression. Its wires are the existing
space origin plus the wire expression evaluated under each index in `range(count)`.
The current `given : Option (Band × SExpr)` and existing single-band meanings can then
remain unchanged. The general record projector already consumes an ordered wire list.

For the actual third loop, let

```
A = W3a - 2
R = A*W3b
L = 2^(2*w3) - 2*w3 - 1
S = 2^(2*w3) - 2*w3 + 3*ell
T = W3b*S + ell + 1
N = R + A*(ell+1)
```

For `k < N`, the physical wire map is

```
if k < R then recBase + k
else cb + L + ((k-R)//(ell+1))*T + W3b*S + (k-R)%(ell+1)
```

Thus wrap reading `(u, j)` is bit `u*W3b+j` of the packed reading, while bit `b` of
swap mask `u` is bit `R+u*(ell+1)+b`. Only the two live kinds of record are selected;
scratch readings between the swap bands are excluded. In a classical-band expression
these physical positions must be made relative to the actual assertion's classical
origin, with a source-authored lower-bound guard preventing subtraction underflow.

Implementation must extend the existing band's parser, well-formedness checks, wire
interpretation, expression-call traversal and context/define-congruence proofs. The
constructor's index is locally bound. Every old source band must retain its existing
semantics. Prove the mapped list's bounds and injectivity from the parent's actual
guard, and connect the packed reading to `RecordCollection` before authoring the new
parent conditional phase formula. This uses the maintained interpreter and record
projectors, rather than introducing a second semantics for the circuit.

The source must still state every wrap and swap phase, and the reverse parent must
consume and cancel them. This proposal resolves the shape of the variable-sized
selection; it does not discharge any of those proof obligations or alter a bound.


## Checked arithmetic for the indexed selection, 2026-09-18

The spec-independent `Loop3SavedRecordLayout` draft proves the packed index formulas,
wire bounds, disjointness of the swap and wrap regions, injectivity, and absence of
duplicates in the selected list. Its parameters are the trip count, wrap count,
swap-band width, trip pitch, scratch origin, wrap origin and dimension. The swap
index is `origin + u*pitch + (pitch-width) + b`, which specializes to the map above
when `width = ell+1`, `pitch = W3b*S+ell+1` and `origin = cb+L`.

All six clean and one dependency gate pass in a read-only Lean 4.29.1 check. Evidence:
`tmp/loop3-saved-record-layout-checked/validation.json`. Its geometric hypotheses
still have to be derived from the actual parent source guard. The helper does not
install indexed syntax, bind a parent spec, prove the conditional phase formula,
or establish reverse-loop consumption. No closed-row count increases.

The earlier `RecordCollection` supporting algebra also has a normal module check:
`tmp/a2-core-migration/record-collection-check1/validation.json` (3829 jobs,
424 frozen inputs, zero missing gates). That historical check is not an aggregate
validation of the new mapped-band design.


## Exact list representation checked, 2026-09-18

`Loop3SavedRecordCollection` proves that the packed map enumerates exactly the wrap
band followed by each trip's final swap band, in the specified order. The bridge
also proves the list's length, absence of duplicates and wire bounds. Its read-only
Lean check passes four new clean and two new dependency gates, together with the
layout helper's six clean and one dependency gate. Evidence is preserved in
`tmp/loop3-saved-collection-checked/validation.json`.

The equality connects the proposed indexed band to the actual ordered collection;
it does not yet derive geometry from the parent's guard, implement indexed syntax,
bind a source spec or establish the phase formula and reverse consumption. Normal
module and aggregate checks remain pending. No strict closed-row count increases.


## Saved-record geometry from the source guard, 2026-09-18

The `Loop3SavedRecordSource` candidate now derives every physical geometry premise
from the existing parsed `gLoop3.requires`, through `layout_of_requires`. It proves
the selected list's length, uniqueness and wire bounds without extra premises. The
packed wrap position equals `slot v (u+2) k`; the swap position equals the readout
allocation `stepBase v (u+2) W3b + b`. No source clause or circuit changed.

The read-only check passes six new clean and three new dependency gates, plus the
ten clean and three dependency gates of its two supporting helpers. All 1499 frozen
aggregate inputs rehashed unchanged when recording the check. Exact evidence:
`tmp/loop3-saved-source-checked/validation.json`. Normal module checks are pending.

This closes the physical-geometry subtask in the indexed-band plan. It does not
yet implement that syntax or the relative classical-origin guard, prove the coherent
parent phase formula, or consume the reverse-loop contracts. No source row is newly
certified closed by these arithmetic lemmas, and no paper milestone is claimed.


## Indexed-band language candidate checked, 2026-09-18

The candidate adds `q[map k < n . e]` / `c[map k < n . e]` to the existing Band AST,
parser and wire interpretation. It retains the existing SpecBlock.given field and
record projector. Its context, definition-environment and capture-safe rename
transport proofs cover the new constructor. Eight clean gates pass in a read-only
check of the inlined affected core. The count and body use the existing evaluator;
the body alone binds the natural index. No replacement interpreter is introduced.

Parser checks accept the parameter-dependent third-loop selection and all three
actual audited source files, including GE2021's maintained `use` expansion. Raw
authored-row counts are recorded separately from the earlier reachable-row census;
neither is closure evidence. Negative checks reject quantum bands in `given`, classical ket writers
and an invalid index binder.

Exact inputs and logs are archived at `tmp/indexed-band-candidate/checked/validation.json`.
The six-file core candidate and grammar addition remain outside the canonical tree
and active aggregate. Normal module checks, installation and source refresh remain
pending. The parent phase assertion and reverse consumption are still open; no new
closed source row or completed-paper claim follows from this language check.


## Packed selection and reconstruction checked, 2026-09-18

The RecordPackedSelection candidate proves that selecting a packed reading equals
successively selecting its low and high band readings, using the existing
selectedRecord and band projectors. It also proves that classical reconstruction
for every band implies reconstruction for their concatenation, for any finite
collection. Thus the mapped band can retain the parameter-sized set of saved masks
without selecting intervening scratch records. No circuit semantics was replaced.

Eight clean and four dependency gates pass in a read-only Lean check. All 1510
active aggregate inputs rehashed unchanged. Exact evidence is preserved in
`tmp/record-packed-selection-checked/validation.json`. Normal module checks and the
actual third-loop conditional phase assertion/consumer remain pending. This proves
supporting algebra, not an additional source row or completed paper.


## Relative classical origin bridge checked, 2026-09-18

The saved-record origin candidate proves that every packed physical position is
at least cb, using the current source-derived layout. Under the explicit premise
origin <= cb, subtracting the origin and then adding it back recovers the exact
saved-record selection, including its uniqueness and bounds. Four new clean and
two dependency gates pass; all inherited geometry gates also pass. Evidence:
`tmp/loop3-saved-origin-checked/validation.json`.

The origin premise is not inferred from the old source row. The coherent parent's
requires still must state top <= cb, and its call adapter must identify the actual
classical origin with top and derive the guard at every call. No source clause or
closed-row count changed. Normal module checks and the parent phase proof remain open.


## Conditional row composition checked, 2026-09-18

RecordPackedSequence.conditional_sequence consumes both supplied Hoare rows at
their intermediate states and retains all old readings while collecting the next
record band. Its proof uses the maintained channel and record projector, including
classical reconstruction and the requirement that the next command avoids old records.
Four new clean, one dependency and one contract-use gate pass; inherited selection
gates also pass. Evidence: `tmp/record-packed-sequence-checked/validation.json`.
Normal module integration and the actual third-loop parent proof remain pending.
This supporting composition lemma closes no additional source row.


## Parent table determines the saved phase, 2026-09-18

HoareLoop3ParentPhase derives the actual step's lookup word and saved borrow sign
from the existing parsed gLoop3 table clause. The recorded bit is one precisely
when the incoming accumulator is below the modular-negative contribution. The
zero table entry is covered explicitly. No new table premise or success bound is
introduced. Four new clean and three dependency gates pass in a read-only check;
the exact phase/value bridge inputs and log are archived at
`tmp/loop3-parent-phase-checked/validation.json`.
Normal integration, the coherent parent invariant and reverse consumers remain
open. This arithmetic bridge is not counted as a closed source row.


## Coherent caller consumes the conditional step row, 2026-09-18

The checked CoherentUse/FiberUse adapters establish the same coherent input for
both saved readings, reindex any finite caller family into the actual source
family by summing amplitudes over equal indices, and obtain each selected output
from gLoop3Step's parsed conditional ensures. The authored half density weight
and per-index phase remain explicit. Contract-use gates confirm use of the
supplied source row; dependency gates exclude HoareLoop3A2Channel.channel from
the two consumer proofs. The assumption about the command is the supplied row,
not a separate semantic channel equation.

All eleven clean, five dependency and two contract-use gates pass. Exact evidence:
`tmp/loop3-coherent-fiber-checked/validation.json`. This supplies an adapter for
the coherent parent, whose concrete state handoffs and loop invariant are still
open. Normal integration and final reverse cancellation also remain pending;
no additional source row or paper is certified closed by this adapter alone.


## Parsed coherent step call and physical admission checked, 2026-09-18

CoherentParentCall.parsed_family now binds the coherent row consumer to the actual
gLoop3 inner call, its evaluated arguments and its requires derived from the parent.
PhysicalFamily proves that the caller's register and clean-record facts establish
the exact coherent assumes, including every spectator bit. The conditional ensures
retains both readings, each phase and the half weight. The row-taking adapters have
explicit contract-use checks and exclude the raw step channel theorem.

CallerOrigin also derives top <= the actual forward-loop cb from gOnePrime's
existing requires. Thus the planned parent origin guard needs no new hypothesis on
that caller. The new coherent parent must still author the guard and use this proof.

Eight new clean, five dependency and two contract-use gates pass, in addition to
the prior eleven/five/two. Exact evidence is preserved at
`tmp/loop3-parent-consumer-checked/validation.json`. Normal integration, the full
coherent loop invariant, authored parent phase and reverse cancellation remain open.
This is a checked call adapter, not an additional certified source row or paper.


## Coherent successor cells and record order checked, 2026-09-18

The actual third-step output writer now supplies the complete next inner-loop
cell invariant, including untouched controls and still-fresh records. This is
proved from its declared writer and spectator slices; the dependency gates
exclude the raw step channel theorem. Six clean and two dependency gates pass.

The executed order of wrap records and swap masks is interleaved. The planned
source band lists all wraps first. A checked permutation relates the two lists,
preserving their total width, bounds and uniqueness; five new clean and two
dependency gates pass. Equality of selections must also keep the corresponding
physical reading bits, rather than reuse the same numeric reading blindly.

Evidence: `tmp/loop3-coherent-handoff-checked/validation.json` and
`tmp/loop3-record-order-checked/validation.json`. All 1510 frozen aggregate inputs
and three build metadata files rehashed unchanged. Normal integration, the full
coherent parent row, phase accumulation and reverse cancellation remain open.
These supporting facts close no additional source row or paper.


## Physical reading reindexing and coherent arithmetic checked, 2026-09-18

Permuting a record band preserves its actual maintained selection when the
reading bit assigned to each physical wire is preserved. Four clean and two
dependency gates pass. A numeric reading cannot simply be reused after the
permutation; its bits must be reindexed along with the wires.

The coherent arithmetic handoff derives the actual output value and borrow
phase from the parsed parent's existing table clause, then establishes the
next inner-loop cell invariant. Three new clean and three dependency gates
pass, excluding the raw step channel theorem. No extra arithmetic premise is
introduced. The half density weight remains part of the conditional step row.

Evidence: `tmp/record-order-selection-checked/validation.json` and
`tmp/loop3-coherent-arithmetic-checked/validation.json`. All 1510 frozen aggregate inputs
and three build metadata files rehashed unchanged. Normal integration, the full
coherent parent row, phase accumulation and reverse cancellation remain open.
These supporting facts close no additional source row or paper.


## Parsed coherent inner call and successor admission checked, 2026-09-18

The actual parsed gLoop3 inner call now consumes gLoop3Step's conditional
coherent source row on any finite family satisfying the complete parent cell
invariant. Actual call arguments and child requires come from the parent;
its cells establish the child's exact assumes, including spectators.

The conditional post keeps the authored half density weight and the exact
borrow sign, and each output label satisfies the next inner-loop cell
invariant. Six new clean, three dependency and one contract-use gates pass;
the full read-only check passes 35 clean, 20 dependency and five use gates.
The row-taking phase adapter excludes the raw step channel theorem. Binding
the implemented child necessarily retains the child's checked implementation.

Evidence: `tmp/loop3-coherent-inner-checked/validation.json`.
All 1510 frozen aggregate inputs
and three build metadata files rehashed unchanged. Normal integration, the full
coherent parent row, phase accumulation and reverse cancellation remain open.
These supporting facts close no additional source row or paper.


## Conditional rows retain old scratch and branch weights, 2026-09-18

The maintained measurement semantics makes a measured wire classical on the
full state when its branches avoid that wire. Equality after discarding old
scratch alone would not imply full-state classicality, so the conditional
marginal rule keeps this obligation explicit.

The new rule consumes the callee row on its exact input and transports its
selected guarantees across old scratch that the command avoids. It uses the
existing forgetRest and record projectors. A separate scaling rule carries
the prior branch's density weight unchanged into every next branch; no
normalization is assumed. Nine clean, three dependency and two contract-use
gates pass. The use gates check consumption of both the callee row and the
full-state classicality proof.

Evidence: `tmp/record-marginal-frame-checked/validation.json`.
All 1510 frozen aggregate inputs
and three build metadata files rehashed unchanged. Normal integration, the full
coherent parent row, phase accumulation and reverse cancellation remain open.
These supporting facts close no additional source row or paper.


## Coherent inner range: mechanical check and pending binding, 2026-09-18

The new finite-family admission, saved-record geometry, exact half-weight
handoff, conditional iteration and full Hoare range induction were accepted
in the read-only check. The combined attempt failed only at the final parsed
binding's `.toBaseCom` syntax; 79 clean, 35 dependency and nine use gates passed.
That failed attempt is archived in `tmp/loop3-coherent-range1-failed` and is
not a successful proof-package validation. The binding syntax is corrected.

The next check includes the whole-range weighted marginal frame for earlier
outer scratch. It waits for the indexed-band and coherent-consumer installation,
then freezes and rehashes that complete new aggregate before and after checking.
This avoids reusing the obsolete scratch snapshot while the core AST is rebuilding.
The prepared serial integration records evidence and builds 14 normal modules
only if all 88 clean, 41 dependency and 11 use gates pass. No new source-row
closure is counted for these pending internal proofs.

The source-aware readout aggregate and full 152-row census have now completed.
At least three logical leaf rows are individually certified; the exact total
remains uncertified and zero whole-paper proofs are complete. The corrected
current status front matter and strict audit distinguish this from presence counts.
The coherent outer swap/readout chain, spectator-scoped swap source repair,
parent source formula, reverse phase cancellation and final outcomes remain open.


## Checked coherent-consumer package installed, 2026-09-18

The mapped-band language extension, record selection/composition helpers and
third-loop coherent step-call consumers passed the frozen normal aggregate and
a fresh census of all 152 authored specs, and are now installed. The grammar
documentation was updated. No .prog or .qppm source changed in this package.

Strict review now individually certifies at least five logical leaf rows:
GE2021 hadamards, cPrepConst, cxCascade and cPrepMasked; CainXu2026 hadamards.
Each has its full logical claim, actual parsed binding and physical validity
proved from its own requires through its universal Hoare row and call-free body.
The exact total remains uncertified; no paper proof is complete. The new coherent
third-loop adapters are integrated support, not a closed coherent parent invariant
or reverse cancellation proof. The parent must still author its phase and origin guard.

Evidence: `tmp/loop3-coherent-consumers-normal-package-retry2/canonical-installation/validation.json`,
`tmp/loop3-consumer-final-retry2-validation.json`, and
`tmp/five-leaf-strict-reviews-20260918/validation.json`.


## Actual coherent inner range and outer scratch frame checked, 2026-09-18

The actual parsed third-loop inner forRange now has a coherent Hoare proof.
Every iteration consumes the conditional gLoop3Step source row through its
parsed-call adapter, discharges its complete cell precondition, and keeps
the selected guarantees for all earlier saved records. Triple.range closes
every executed iteration. The final theorem binds the actual parsed statement.

The invariant retains the complete record band, all borrow signs and the
exact density factor (1/2)^k. Packed readings split into the old reading and
the next bit, and the arithmetic handoff admits every next family label.
Old scratch is transported using the maintained reset and projector semantics.

The whole inner range is also proved classical on its new record band for
every full input state. A weighted marginal rule then consumes the parsed
range row with earlier outer scratch retained. It does not infer full-state
classicality from equality of marginals, assume a channel equation, normalize
an arbitrary branch, or drop a caller weight.

The combined read-only check passes 88 clean, 41 dependency and 11 use gates.
There are 32 new clean, 13 dependency and three use checks beyond the earlier
recorded support. The previous mechanical failures and the failed binding
syntax are archived; no source premise was added to resolve them.

Evidence: `tmp/loop3-range-frame-retry2-checked/validation.json`.
The complete installed consumer aggregate's 1526 inputs and
3 metadata files are rehashed before and after the check.
Normal integration, coherent outer swap/readout composition, the authored
coherent parent formula, reverse cancellation and final outcomes remain open.
This proves an internal parsed range and frame, not an additional closed
authored source row or whole paper. No .prog, success bound or .qppm changes.


## Parsed coherent inner range installed, 2026-09-18

The complete inner-loop Hoare induction, its parsed-program binding and its
weighted frame for earlier outer scratch now pass the normal aggregate:
4949 jobs, 1540 frozen inputs and
3 build metadata files. All required gates pass and
the complete closure was rehashed. The checked package is installed with a
fresh census and reflected bindings for all 152 authored source specs.

Every actual inner iteration consumes gLoop3Step's conditional row, preserves
the earlier selected records and propagates the exact branch weight and sign.
Fourteen support modules were installed. This does not close another authored
row: the coherent outer swap/readout chain, source parent phase formula,
reverse cancellation and final outcomes remain open. At least 5
logical rows remain individually certified; the exact total is uncertified
and zero whole-paper proofs are complete. No .prog or .qppm source changed.

Evidence: `tmp/loop3-inner-handoff-normal-package-retry2/canonical-installation/validation.json`
and `tmp/loop3-inner-handoff-final-retry2-validation.json`.
