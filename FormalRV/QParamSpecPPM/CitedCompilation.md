# Reusable compilation certificates for audited programs

The intended consumers are Shor and the larger audited paper programs. Program-specific source
specifications remain inputs to compiler correctness. This route does not reprove algorithms.
No whole-program result for those consumers follows merely from importing these modules.

## Certificate boundaries

| Layer | Reusable object | What it establishes |
|---|---|---|
| Compiler | `CitedCompile.At` | Actual pending compilation and synthesis, retaining calls |
| Ancilla scoping | `CitedScopeSummary.Summary` | Exact scoping equation, final map, record width |
| Record allocation | `CitedAllocationSummary.Summary` | Exact allocator equation and final cursor |
| Loop layout | `CitedAllocationSummary.loopLayout` | Existing unconditional loop-layout contract |
| Quantum compilation | `CitedCallProducer.Checked` / `CitedCallPacket.Packet` | Derived channels, resource map and error |
| Backward preservation | `CitedBackwardPacket.Packet` | Earlier private intervals survive descending execution |
| Conditions | `CitedCallDraft.Draft` / `CitedBackwardDraft.Draft` | Generated spatial, capture, interval and allocation checks |
| Dispatch | `CitedCallFrontend.buildWithLayouts` / `CitedBackwardFrontend.build` | Selects typed callee and layout certificates |
| Specification | `CitedCompilerCorrectness` | Reuses the original exact or approximate source spec |

Keep syntax, allocation, quantum compilation, and specification evidence distinct. An allocation
summary is not a channel theorem. A channel theorem is not a proof of the parsed specification.

## One family per callee

Build a callee certificate as a family over arguments, placement, incoming allocation state,
dimension, and sufficient fuel. Its target index is the exact substituted declaration selected
from the resolved gadget environment. Calls reuse that family; they do not reduce its transitive
call tree to obtain a new proof at every call site.

`Bodies ctx` supplies quantum body drafts. `Layouts ctx` supplies syntax/layout certificates.
Both return typed results or refusal. They cannot substitute an unrelated body or target command.
The backward frontend's `Bodies` returns the stronger draft, including past preservation.
`CitedLoopDraft.catalog` is a finite exact-key adapter for already-built layout entries; a family
provider can instead implement `Layouts` directly for parameterized instances. The key includes
fuel, both allocation maps and cursors, offset, binder, bounds, and retained body syntax.

For recursive gadgets, prove a family using the actual decreasing parameter and adequate fuel.
A finite call derivation excludes circular assumptions. A constant fuel chosen for one witness
is not a proof for all parameter values.

## Compose summaries without inspecting expansions

Scope-summary constructors use child scoping and record-width equations. Allocation-summary
constructors use child allocator equations. A call clears private ancilla bindings exactly as
the existing scoper does; this does not make record bindings private. Branches reserve both
arms. The second arm starts with the incoming name maps and advanced cursors; the parent restores
the incoming record map and clears the ancilla map, exactly as the existing passes do.

Loops need both the counting summary and the summary at the symbolic iteration offset, plus
the corresponding allocation summary. The counting check is unconditional, including zero
trips. `loopLayout` packages these into the existing semantic contract by rewriting the proved
record width. The semantic consumer then cites that contract.

An expanded syntax witness still exists inside a summary because adequacy targets the existing
interpreter. It must remain behind named definitions and proofs. Structural constructors do not
invoke `inlineAt` or `allocCircAt` on the parent to discover the result.

This is not yet an end-to-end complexity theorem. Width expressions, declaration lookup,
substitution and generated conditions can themselves grow. Export width-evaluation and interval
lemmas with the family; do not replace the removed AST expansion with full reduction of a large
summary expression. Measure proof construction and kernel checking on real call hierarchies.

## Draft structure and failure

The frontend handles retained calls, literal sequence association, embeddings, parameter
branches, and both ascending loop associations. Loops consume a supplied layout entry and check
that the drafted child's final states match it. Their interval and offset conditions are still
generated and must be discharged.

The ordinary `build` uses an empty layout provider. `buildWithLayouts` makes that provider
explicit. Local fallback is guarded by call-freedom on both syntaxes; missing call/layout
certificates do not trigger transitive inlining.

Descending calls have a separate `DownLayout` with the actual binder-based allocation and a
`CitedBackwardPacket.Packet` carrying the existing backward preservation contract. Its
`forRangeDown` composes the reverse execution order and `Bounds.down` error recurrence. The
summary adapter is `CitedAllocationSummary.downLayout`; it retains the unconditional counting
check. `CitedBackwardFrontend.build` supplies the stronger automatic descending path separately
from the ordinary `buildWithLayouts` interface.

`Packet.of_scoped` lifts existing local backward producers. `Packet.of_exact_id` reuses the
existing preservation theorem for exact identity-resource leaves; `truncatedRz` reuses the
positive-error truncation packet. `Packet.forget` supplies the ordinary retained-call packet
for existing exact/approximate source-spec transport, and `Packet.correct` pins the actual
compiler, library and scoped interpreter. No approximation error is removed by forgetting the
additional preservation fields.

`CitedBackwardDraft.Draft` produces the stronger packet under its generated conditions.
Descending drafting checks the child's final allocation states and requires that the record
floor and data offset remain fixed under the loop binder. The condition-discharge tactic accepts
this draft type. The backward frontend handles truncation leaves, retained identity-map calls
and descending loops, with typed `Bodies` and layout catalogs. Its `CitedBackwardLocal` adapter
also reuses existing call-free backward production at zero data offset, generating the condition
that its retained guard list is empty. Both syntax guards precede the older producer. Other
placements and structural combinations containing calls need stronger registered families or
further adapters; ordinary forward drafts cannot silently fill those slots.

`CitedBackwardDraft.Generated.correct`, `.exact_source`, and `.approximate_source` connect
these drafts to the actual compiler and existing specification transport. The approximate
endpoint keeps the resource-map and source-witness amplification coefficient in its inputs.
It does not turn a source approximation into an exact target clause.

Retained classical guards still need their actual record/state invariants. Do not treat a
parameter branch as a quantum-controlled branch, or an ascending loop as a descending loop.

## Preserve the error contract

The selected parameter branch carries its selected error. Sequential and loop composition use
the existing error and amplification recurrence. A zero-error callee can still have a nontrivial
amplification bound. Therefore an additive printed `synthEps` sum requires a separate proof that
the composed bound fits it.

`TruncationBudget` binds a real positive local error array with the compiler's exponent shift.
It does not prove an enclosing program's additive budget. Prove tighter applicable channel
bounds or clean-state composition rules when needed. Do not assume amplification is one, drop
source error, or inflate the saved annotation merely to obtain acceptance.

## Finish at the saved artifact

### Concrete audit consumers

| Audit entry | Certificate families to connect | Required extension beyond this milestone |
|---|---|---|
| `Audit/GidneyEkera2021/GE2021.prog` and its `use`d shared file | `cosetPrepFromZero`, `gIdealIQFT`, `gIdealIQFTRead` | Full call hierarchy, source contract transport and total approximation bound |
| `Audit/Gidney2025/Gidney2025.prog` | `gPrimes`, `gApproxModexp`, measured arithmetic and readout families | Descending family registration and measured-guard preservation |
| `Audit/CainXu2026/CainXu2026.prog` | QCLA rounds, coset preparation, `cxIQFT` | QCLA family instances, mixed-structure drafting and total approximation bound |

These are integration points observed in the current source files, not a parsed coverage census
or a claim that all their source contracts are discharged. GE2021's entry uses a shared file;
pinning only the short entry would omit the program and most declarations. Keep the snapshot's
transitive external-input checks enabled.

For descending/measurement support, reuse `GuardedRegionBackward.Capsule` and its `foldDown`,
as consumed by `BackwardProductionDraft.forRangeDown`. It requires preservation of the private
floor and read dependencies across iterations, in addition to allocation and approximation.
The unguarded `CitedBackwardPacket` now carries past preservation and the common floor.
Measured guard dependencies require the further guarded extension; an ordinary forward
`Packet.region` does not supply either strengthening. The existing backward frontend's
expansion route must not become the fallback for a missing retained-call certificate.

### Completion gate

For each audited consumer:

1. Pin the actual source declarations, compiled library, retained target, and parsed clauses.
2. Register and consume the reusable callee and layout families throughout the call hierarchy.
3. Discharge generated conditions from the parsed precondition, including resource cleanliness.
4. Prove the composed approximation bound against the artifact's supplied error inputs.
5. Reuse the already-proved source quantum and outcome specifications through compiler transport.
6. Bind the complete, human-reviewable obligation in the `.qppm`, with resource and outcome
   columns accounted for. A written `verify` marker alone supplies no proof.

`CitedLayoutContracts` exercises the adapters with repeated allocating calls, zero-trip refusal,
the existing loop semantic consumer, branch-dependent positive errors, and catalog-driven loop
drafting. Its validation counts are framework evidence, not audited-program coverage.

`CitedDownContracts` adds descending exact and approximate compiler endpoints, a proved finite
sum of positive truncation errors, zero-trip refusal, and a separate nonzero-allocation check.
The latter verifies binder and final cursor positions for repeated allocating calls; it does
not assert a quantum specification for the preparation-only fixture.

`CitedDownDraftContracts` additionally exercises automatic descending call drafting, discharged
conditions, its actual compiler endpoint and error sum, and missing-body/layout refusals.
An allocating Hadamard callee exercises reuse of the older local backward producer and its
record interval, without introducing a new quantum gate proof.

### Proved unit bounds for local frame/quarter runs

The production frontend uses `ProductionDraft.boundedRun` to select unit amplification when
all post-merge primitive rotation depths are at most two. Source/backend acceptance and
resource-layout conditions still apply. `ResourceContraction` proves bounds for the actual
recorded measurement and quarter-resource channels; `ContractiveHRegion.of_exact` obtains
the target bound on clean inputs from exact lowering and proved source/junk bounds.
`CliffordRunPacket.produce` integrates these proofs without a client semantic premise.

Other primitive depths retain the original run bounds. Guarded and backward routes retain
their own proved summaries. Exactness alone is not sufficient to replace an amplification
factor with one, and arbitrary reset channels are not asserted to contract.

`ShorQftError.compiler_with_budget` demonstrates the integrated result on the actual full
inverse-QFT body, including H cells and swap reversal: its generated error fits the actual
printed synthesis expression with the explicit truncation array supplied. This closes that
callee's budget, not the full Shor or audited-program completion gates above.

### Actual controlled leaves and symbolic preparation loops

`ShorControlledContracts` checks compiler endpoints for all six call-free controlled Shor
declarations. The carry leaves additionally have backward certificates with actual preservation
of earlier private records. These instances still require registration at arbitrary caller
entry states and argument substitutions before the modular hierarchy can compose them.

For large generated loop conditions, reuse `ClosedProductionConditions.qppm_solve_closed`.
It separates kernel-checked syntax equalities from scalar arithmetic. The actual symbolic
preparation loops passed with this solver after eager full reduction timed out. Compact named
source/target declarations are pinned to the actual environment lookups; a readable declaration
is not a replacement for that equality proof. The ordinary discharge tactic also now handles
nested Boolean conjunctions in merged controlled runs.

All six leaf errors are zero under their explicit physical hypotheses. This neither proves
unit amplification for their non-Clifford channels nor discharges caller layout conditions.
The full budget and saved target-specification completion gates above still apply.

### Proof-directed loop assembly

`CitedLoopDraft.assembleChecked` accepts a layout, a child draft and proofs of both
final-cursor equalities. Its equality theorem connects the result to `CitedLoopDraft.assemble`,
so it retains exactly the existing assembler's checks and generated conditions. This supports
symbolic comparisons whose equality is proved but whose Boolean decision does not reduce.
Both loop associations use the same interface.

`ShorSwapLoopCompiler` applies it to the actual retained `!ctl!revRegSwap` parent call, with
symbolic register length and locations. The allocator/scoper witnesses concern the local
controlled-swap leaf; the parent loop composes them. The endpoint requires disjoint register
intervals, a separate control and explicit resource capacities, and proves zero local error.
It does not provide arbitrary parent entry-state families or whole-modular-program coverage.

### Mixing descending and forward certificates

`CitedCallDraft.ofBackward` consumes a proved backward draft and preserves its conditions,
allocation interval and full quantitative bounds. The checked producer's `backward` constructor
uses `CitedBackwardPacket.Packet.forget`: it drops only the extra past-preservation fields.
This permits forward sequence composition after a descending loop without reconstructing that
loop's semantics or discarding its error. `CitedInteropRegression` checks this with a positive
truncation-error sum followed by an actual X gate and the production compiler endpoint.

`CitedBackwardDraft.runAt` exposes the existing offset-aware compact-run theorem to retained
call clients. It generates the ordinary run conditions plus separation of preparation sites
from the record floor. Clients supply a call-free target and its actual scoping equation.
Source correctness, target allocation and preservation of earlier records are all derived.
`CitedBackwardLocal.build` uses this constructor for nonzero offsets when its backend and
scoped-output checks pass. The symbolic-entry regression checks an allocating H run with
arbitrary data/ancilla/record expressions, automatic shifted admission, an actual embedded
compiler endpoint and refusal of a mismatched target. General callee registration and enclosing
caller layouts remain necessary.

`ShorCarryFamilyDraft` applies `runAt` and the retained-call rule to the three actual controlled
carry leaves at arbitrary symbolic data/ancilla/record positions. Its conditions theorem works
in arbitrary caller environments and supplies all physical admission. It retains the five formal
argument expressions, fixed 16/128 fuels and empty incoming maps. General argument substitution,
other fuel choices and enclosing loop allocator witnesses are separate obligations; this local
family does not silently provide them. `ShorCallerContracts` validates this family together with
the four retained parent endpoints and the error-preserving composition regressions.

### Allocator witnesses at symbolic caller positions

`CitedAllocationSummary.run` packages the existing `ScopedRunAllocation.allocated` theorem
as a typed allocation summary for a compact local run. The source run, placement, preparation
site and record cursor may be symbolic. Backend support is the only premise for this syntactic
allocator equation; the witness carries the actual `allocCircAt` equality and an explicit exit
cursor. The proof extracts allocation from the existing theorem at an arbitrary environment
and dimension because the allocator equation does not depend on either.

This constructor does not discharge physical conditions, identify a retained callee's scoped
body, or establish quantum correctness. Those remain the caller's existing scope equality,
layout checks and draft conditions. It avoids having to evaluate a partial allocator's getter
at opaque caller expressions. No new target semantics or quantum assumption is introduced.

### Composing actual retained arithmetic parents

`ShorAdderTail` constructs the descending UMA chain at the actual ascending majority chain's
exit site and record expressions. It reuses the existing local scope summary, the shared
allocation witness, and backward loop/call constructors. The production local frontend checks
this concrete caller position without expanding either parent loop.

`ShorAdderCompiler` connects the two retained parent calls through `CitedCallDraft.ofBackward`
and `CitedCallDraft.seq`. The second stage's preservation of earlier private records comes from
the backward certificate; its admission includes the first stage's consumed capacity. The common
record boundary is proved arithmetically, retaining exact cursor expressions for type alignment.
This is the reusable composition pattern: child layout, admission, cursor alignment, interval
alignment, then the actual parent call rule and compiler correctness theorem.

The endpoint uses source/target fuels 20/130 to account for the enclosing sequence and call.
It invokes `CitedCompilerCorrectness.correct` directly, whose fuel is explicit, without changing
the local context's default. This does not assert a saved artifact's default-fuel verification.
Other caller arguments, entry positions and fuel choices still require their own transport or
construction. The full approximation budget and saved target-specification gates remain open.

### Carry loops with caller-supplied lengths and positions

`ShorCarryLoopFamily` constructs carry leaves at arbitrary preparation-site and record expressions
using `CitedBackwardDraft.runAt`, actual source/target lookup bodies, and a scoped-output equality.
It then assembles ascending MAJ or descending carry loops with an arbitrary trip-bound expression.
The starting site must pass the existing loop-binder hygiene check. Generated physical admission,
loop-invariance and record-preservation conditions remain mandatory; the constructor is not an
unconditional semantic contract. Data offset is zero, local cell arguments retain the existing
base/k/control/scratch syntax, and fuels/maps remain explicit and fixed.

This removes the need to rebuild a loop proof for each new length variable or private entry
position. Retained parent calls still require the actual argument-substituted source and target
bodies to match the assembled loop. No universal substitution/rotation-merging compatibility is
assumed, and no callee algorithm body is copied into a parent expansion.

`CitedCallDraft.callWithBodies` and its backward counterpart accept explicit source/target body
pins and reuse the existing call rule. `callWithEntryBodies` also accepts exact entry-scope and
record-cursor equalities. These adapters preserve the entire child certificate and generated
conditions. They let clients cache large equalities with `qppm_kernel_rfl` instead of asking
elaboration to repeatedly normalize caller projections. Merely pinning the bodies is insufficient
when reconstructed empty maps must also be compared to a large caller draft's projections.

For large consumers, keep completed stage definitions locally irreducible while assembling their
condition proofs. `ShorCondAddCompiler` first pins the exact conjunction with kernel reduction,
then marks its three stage definitions locally irreducible. This prevents elaboration from
re-expanding a generated predicate when importing an already-proved stage theorem. Record-boundary
checks remain explicit. This is a proof-performance interface, with no change to target semantics
or admission conditions; increasing the heartbeat budget alone did not solve this consumer.

`CitedDraftEntry.atEntry` reuses an existing draft across explicit equalities of its two input
states. It preserves the source and target syntax, fuels, conditions and all output summaries.
The conditional-subtraction consumer checks that complement-constant preparation has exactly
the same allocator exit as the earlier preparation, then reuses the complete adder stage.
This adapter does not change arguments or environments; those remain separate proof obligations.

For a caller requiring different recursion limits, `ShorCarryCapacity` reconstructs the existing
carry proof from a checked capacity description. The description supplies target-scoping syntax
equalities; source-depth, allocator and physical admission remain checked by the existing rules.
This allows the same symbolic loop construction at different limits without assuming a general
fuel-monotonicity theorem. The concrete comparison instance is intended for its early majority
call, two levels above the earlier carry-family instance.

The capacity description also preserves an arbitrary incoming record-name map. A controlled
carry copy followed by inverse-majority requires this: its exit map is nonempty. The comparator
passes that actual map to the existing allocator and loop rules, retaining their backward-record
preservation obligations. An empty-map instance cannot be used at that boundary by unchecked
conversion or by resetting the caller's state.

Pending-run compilation can give source `a; (b; c)` the target `(ta; tb); tc`: the run flushes
at the next call barrier. `CitedPacketDraft` accepts existing checked drafts through the producer's
proved packet extraction. `CitedSequenceGrouping.seqRightLeft` then proves that exact grouping,
with independent source/target recursion limits and the original right-associated error and
amplification formula. The compiler endpoint in `CitedPacketCompiler` uses the existing resolved
packet correctness theorem. No producer constructor or target semantics was changed.

Use the actual emitted run block when it follows retained calls. The pending compiler accumulates
neutral resource-index additions through those calls; a standalone run compilation can have
different syntax. The constant-comparison consumer extracts that block from the resolved parent
and submits it to the existing local frontend before composing it.


The masked-comparison instance keeps three roles explicit: the original `ctrl` loads the
complement through `prepMasked`, the destination `flag` receives the carry, and `__cw` is the
compiler-added control. Compilation admission is separate from the source algorithm's stronger
preconditions; reusing a compiler proof does not discard those preconditions.

`CitedPacketBranch.ite` exposes the already-proved packet conditional rule for packet-backed
drafts. Both branch admissions and their record boundary remain required. The executed branch
selects its complete quantitative bounds, including amplification. The existing branch scope
and record-map reset discipline is preserved. This adapter is intended for callers such as
`cAddModN`; it is not itself a proof of that caller.

For that next caller, root-zero formal-argument endpoints are insufficient. Its first `condAdd`
substitutes `ctrl` for formal `flag`; subsequent calls have nonzero allocator and record entries,
and caller-specific recursion limits. A reusable entry interface must also account for
`ScopedCallBoundary.targetBody` using the entry expression's free variables during
capture-avoiding substitution. Explicit body, entry and hygiene checks remain necessary.

### Masked preparation with caller-supplied entries

`ShorMaskedRunFamily`, `ShorMaskedLoopFamily` and `ShorMaskedCallFamily` package masked
preparation through the existing run, allocation, loop and retained-call rules. The loop
accepts a symbolic length and loaded value; the retained call uses the actual `bits` formal
argument. Both accept symbolic site and record entries, an incoming record-name map, and
checked recursion capacities. The original flag or caller's ctrl wiring is explicit.
These constructors retain every generated admission condition.

The target cell is extracted from the actual emitted preparation loop. Compiling its CCX
alone does not reproduce that loop's raw resource-index expressions. In particular, the
emitted syntax contains a `b * 25` term, while the checked scoped allocation uses a site
pitch of 21 and a record pitch of 63. Raw syntax is not an allocation contract.

The retained-call adapter proves the actual substituted source and target body equalities.
Its binder checks require that the loaded value and starting site do not contain the loop
variable `b`. The target boundary also needs explicit equalities for the identity map's
free variables and the parameter bindings; kernel reduction proves these equalities.
This handles capture avoidance without assuming substitution commutes with compilation.

An empty conditional branch represented by the run producer exposes a preparation-count
expression that the arithmetic solver leaves opaque. `ScopedRunAllocation.empty_preparations`
proves that exact empty-run expression is zero. Supplying this lemma to the existing
condition-discharge tactic resolves the count without changing admission or resource bounds.

The checked consumers are the existing controlled-comparison suffix and the actual first
conditional-addition child in controlled cAddModN. The former retains its original statement
and nonempty incoming map. The latter substitutes ctrl for formal flag and combines masked
preparation with the checked carry family at source/target fuels 28/138. Its actual caller-head
pins also check the parser's zero-test with an empty then branch and work in the else branch,
plus the target's extra grouping around the retained calls. This child endpoint does not
discharge the remaining modular-adder children or the whole saved target specification.

### Constant preparation and a flushed final run

`ShorConstant*Family` applies the same run/allocation/loop/call construction to constant
preparation. It takes symbolic loaded values and allocation entries, preserves the incoming
record map, and checks recursion capacities and binder hygiene. Its cell comes from the
actual emitted prepConst loop. Checked allocation has site pitch 3 and record pitch 9.
Generated physical admission remains mandatory for each caller instance.

`CitedPacketDraft.seqFourRightSuffix` handles source `a; (b; (c; (d; e)))` with target
`(ta; (tb; (tc; td))); te`, the shape produced when the final run is flushed outside four
retained calls. Source and target depths are independent. The rule constructs both syntax
certificates and reuses region composition with the original right-associated quantitative
bounds. It requires every child admission and all four shared record boundaries. This is
a checked five-stage constructor, not a general associativity or fuel-transport assumption.

`CitedPacketDraft.callWithEntryBodies` is the packet counterpart of the existing draft-entry
adapter. It accepts explicit equalities for the child scope, record cursor, source body and
target body. Output summaries are direct fields; only semantic production transports the
certificate through those equalities and invokes the existing call rule. The modular caller's
comparison needed this adapter: implicit matching of its entry exhausted 3,000,000 elaborator
heartbeats even though all five component proofs had passed. The explicit-entry assembly passed.
This removes that implicit conversion requirement; it does not assume arbitrary entry or fuel
transport, and the caller still proves all four equalities.

`CitedCallDraft.skip` reuses the production skip certificate at an explicit scope and record
cursor. It preserves both inputs, uses zero local error, and retains the existing physical
admission conditions. It supplies an empty branch without compiling an empty gate run.

### Complete guarded modular-adder consumer

ShorModular.compiler_correct now checks the complete retained controlled cAddModN call.
It composes the actual shifted condAdd, compareConst, condSub and ctrlCompare packets,
then the emitted final controlled copy and the isZero-cst empty/work branch. The subtraction
retains its nested condAdd call; source/target body pins check both levels explicitly.

The parent uses source/target depths 31/142 and discharges admission with explicit wire
separation, D + 956*bits + 63 <= R, R + 2868*bits + 189 <= M and M < dim. Its zero local
compiler error remains in the quantitative lowering relation. Independent boundary proofs
keep the final condition assembly within the existing proof budget. They do not weaken
admission or remove any part of the obligation.

This consumer is a root-zero formal-argument endpoint. Further callers require actual operand
expressions, entries, maps and shifted data offsets. The existing source literalization and
packet/embed rules are reusable inputs to that work; they do not supply an assumed general
target substitution rule. Full saved-program specifications and total error budgets remain
separate obligations. Long condition reductions also remain a performance follow-up.


### Packet-backed production providers

`CitedPacketFrontend` consumes the existing local production path and packet-backed body
providers. `CitedPacketStructure` supplies placement and forward-loop adapters using the
existing semantic packet rules. `CitedPacketStructureCompatibility` proves these adapters
agree with lifting native drafts, including conditions and complete quantitative bounds.
The frontend requires checked loop layouts and exact substituted callee-body certificates.

`CitedBodyCatalog` registers exact instances keyed by both fuels, site entry, record entry,
incoming record map, data offset and substituted source/target syntax. Its `rekey` keeps
metadata direct and transports only semantic evidence. `ofNative` lifts an existing native
provider; `orElse` composes checked providers. An empty catalog refuses retained calls.
A catalog entry is not an operand-substitution, fuel-monotonicity or placement theorem.

The concrete `ShorModularProvider.frontend_builds` consumer selects the previously proved
modular-adder packet without changing its conditions or bounds. `ShorMultiplicationSyntax`
pins the next actual loop arguments and proves that the formal-argument registration is
refused for that instance. Supplying a checked symbolic family for those arguments and live
allocation state remains the next obligation. The later shifted caller also contains two
control-copy runs and uses generated local control/scratch operands.

### Selecting explicitly pinned entries

`CitedPinnedCatalog.entry` registers a packet using explicit equalities from its child scope
and record cursor to the caller's required entry. Its key still includes both fuels, the
actual site and record expressions, incoming record map, offset and both body syntaxes.
The adapter uses `CitedPacketDraft.atEntry`; it preserves the conditions and complete bounds.

`CitedPinnedCatalog.supplied` proves the singleton lookup using the exact key equality.
`cite` and `build` prove selection of the original `callWithEntryBodies` certificate from
the checked source and target body equalities. These theorems keep the packet abstract.
Concrete providers can apply them without implicitly unfolding the entire predecessor to
identify its fields. They do not supply missing entry equalities or admission proofs.

The multiplication comparison uses this rule at the actual conditional-adder exit. Its
record-name result also illustrates why providers must retain the exact returned map:
the exposed flag-copy measurements add 42 bindings. The input list remains the tail, but
that does not imply unchanged name lookup if the new bindings shadow old names. Subsequent
calls take the returned map. A map-preservation theorem for a loop-only callee does not
justify assuming preservation for a callee containing exposed measurements.

### Forward primitive runs with unit amplification

`CitedContractiveForward.runAt` packages `PrimitiveRunPacket.produce` as a retained-call
packet draft. It takes the ordinary run placement, source, target, and an explicit scoping
equation. `conditions_unchanged` identifies its complete conditions with `ProductionDraft.run`;
the record cursor and allocation interval also come from that run. `bounds_exact` proves all
four bounds are `Bounds.exact`, using the proved primitive resource contraction theorem.

Use this constructor when an exposed forward run needs unit amplification. A native draft's
`error_zero` theorem alone cannot establish that property: conservative amplification can
still multiply a later approximate suffix's error. The new constructor is opt-in and does
not change frontend defaults. It proves neither the whole prefix's unit bounds nor the
saved program's budget until every selected child and its composition have been checked.

For a run following a large checked caller, expose its scalar admission tuple and rewrite
the incoming site/record evaluations with the caller's proved exit summaries. Clear those
used summary hypotheses before `qppm_prepare_closed`: it simplifies hypotheses as well as
the goal, so retaining the old expressions can repeat the large reduction. Keep the original
wire bounds, distinctness, backend check and allocation conditions. The actual multiplication
final-copy proof demonstrates this pattern without changing its statement or quantitative bounds.

### Retained callees inside loops

Keep unconditional syntax summaries alongside the admitted packet. A loop's counting pass
scopes its body at site zero even for zero runtime trips. A packet's `produced` field requires
its physical conditions and therefore cannot supply that unconditional counting fact.

Compose `CitedScopeSummary.Summary` and `CitedAllocationSummary.Summary` using their loop,
branch and sequence constructors. For a call, prove the exact substituted body pin, use
`ScopedCallBoundary.inline_id`, and reuse the child's allocation equation. Preserve direct
output fields so later constructors can consume the metadata without opening the proofs.
`ShorMaskedInstanceSummaries` and `ShorConstantInstanceSummaries` demonstrate this for calls
containing guarded loops. `ShorMultiplicationCarrySummaries` covers both carry directions.

Accept the actual site, record and offset expressions as parameters, together with explicit
binder-hygiene evidence. Prove agreement between the summary exits and packet exits:
`ShorMultiplicationMaskedEntry` and the carry summaries check exact scope and cursor equality.
Equal numerical evaluations at a named entry do not establish these syntax equalities or a
catalog-key match. Parent loop composition still needs the real counting footprint, record
pitch, iteration entry, admission conditions and complete quantitative bounds.

For body pins that depend on symbolic binder hygiene, use the existing
`CitedPacketDraft.callWithEntryBodies`. Its output fields are direct. The older
`CitedCallDraft.callWithEntryBodies` transports the child through body equalities; when those
equalities require a hypothesis, the transport can obstruct definitional reduction of the
returned metadata. This is a representation issue, not evidence that the semantics differ.
Convert local forward/backward drafts with `CitedPacketDraft.ofDraft` before assembling such
calls. `ShorMultiplicationChainEntry` and `ShorMultiplicationAdderSummaries` demonstrate exact
exit agreement without opening the transported proof. `ShorMultiplicationAdderEntryProvider`
then applies `CitedPinnedCatalog.build` at the same symbolic entry and full fuel pair.

`CitedRunSiteHygiene` proves that primitive allocation preserves the site cursor's scalar
free-variable list, first for one rotation and then for an entire run. Pin a concrete
scoper's exit to `ScopedRunAllocation.finalBase` and reuse this fact to preserve enclosing
loop-binder hygiene. It does not assert that ancilla names or measurement-record maps stay
unchanged. `ShorMultiplicationCopyEntry` demonstrates the distinction: its site introduces no
new scalar variables, but its record map grows by 42 bindings. The comparison passes that
exact returned map to inverse carry and final preparation, retaining unit bounds through the
existing contractive run constructor. Independent allocation summaries prove agreement with
the packet's exit map; they do not replace the map with its length or assume unchanged lookup.


## Joint certificates and the compiler endpoint

`CertifiedPacket.Certificate` carries a packet together with unconditional scoping and
allocation equations. Its scope and allocation exits are the packet's actual exits by
construction. `seq`, `ite`, `embed`, retained calls, and compiler sequence grouping compose
both kinds of evidence together. Do not build a separate parent layout tree alongside these
constructors. Attach a previously proved leaf using `ofSummaries` once, then compose it.

`CertifiedFrontend.compile` runs the actual pending compiler and synthesis pass and returns
`CertifiedCompiler.Generated` on success. Its `correct` theorem needs the generated admission
conditions, not a separately assembled whole-program `Checked` derivation. The `exact_source`
and `approximate_source` endpoints reuse the input specification proof and the existing
specification-interface checks. Approximate source transport retains source error, compiler
error, and the junk-channel amplification factor.

The frontend derives ascending and H-associated loop layouts from body certificates, including
counting, hygiene, and exact record-allocation entries. Refusal remains possible for unsupported
syntax or missing certificates, even at zero runtime iterations. `CertifiedFrontend.localBodies`
only accepts call-free declared bodies. Use `CertifiedRecursiveFrontend` for nested declarations,
optionally supplying typed certificates for expensive callee families at their actual arguments,
fuel, offsets, and entry maps. Compilation success alone does not establish physical admission
or a synthesis budget.

### Keep certificates opaque at the semantic endpoint

Prove concrete admission and metadata lemmas first. Then use
`attribute [local irreducible] generated` before applying semantic endpoints. Identify the saved
artifact with `Generated.raw_eq` and the actual compiler-output equation. This uses compiler
determinism instead of reducing a proof-producing computation inside elaborator unification.
The loop regression checks equality of old and new conditions and bounds before that boundary.

`ShorMulModularEntry` is the first joint-certificate migration: one five-child construction
feeds both the guarded semantic packet and its layout projections. It retains the original
caller conditions, exact bounds, and record-map behavior. This is not a whole-Shor theorem or
a claim that all earlier frontend and backward-proof modules have been migrated.

`CertifiedPacket.run` combines the existing primitive-run correctness and allocator theorems.
The three multiplication copy-gadget families project their packet and allocation summary from
that single certificate. `CertifiedCatalog` reuses `CitedBodyCatalog.Key`: lookup still checks
both substituted bodies, both fuel bounds, the offset, site, record cursor, and incoming map.
Its selection theorem operates on opaque callee certificates and returns the joint call result.

### Recursive callee construction

`CertifiedRecursiveFrontend.compile` starts with no callee certificates. It traverses declared
bodies using the same structural compiler rules, bounded by the supplied source fuel.
`compileWith` additionally accepts a typed certificate cache; a cache hit is reused before
traversing the body. The cache never substitutes a specification assumption for a body proof.

`CertifiedFrontend.buildWith` accepts a typed leaf producer. The recursive route uses
`CertifiedContractiveFrontend`: supported coherent primitive regions reuse `CertifiedPacket.run`
and its proved unit bounds. Approximate leaves keep their original error rule. Unsupported
shapes may fall back to the existing call-free producer, which remains sound but can have a
more conservative bound. This is a soundness interface, not a completeness claim for every
program accepted by the raw compiler.

`CertifiedRecursiveRegression` is the minimal nested-call example: construct `generated`,
discharge its conditions, establish metadata, then apply `generated.correct`. Its two positive
phase errors add. There is no separately supplied callee proof or whole-program `Checked`
derivation. To transfer an input specification, use `generated.exact_source` or
`generated.approximate_source` at the same opaque boundary. Physical admission and the declared
error-budget comparison remain explicit obligations.

### Reuse completed certificates at larger expansion limits

`CertifiedFuel.increase` lifts a joint certificate to larger source and target fuel values.
It preserves all admission conditions, bounds, output syntax, allocation, and scope exits.
`increaseGenerated` lifts the compiler endpoint as well, without rerunning compilation.
Target scoping success and retained-call execution are proved monotone in fuel. Source
elaboration additionally requires `groundAfter` at the original fuel; the existing
`SourceSequenceAssociation.fuel_eq` supplies that step. Call-freedom or agreement at two
adjacent fuel values is insufficient, as the counterexamples in `QParam/Elab.lean` show.

`CertifiedFuelCatalog.prepare` checks this groundness premise once per cache entry.
Its provider can then serve requests at larger fuel values using the monotonicity theorem.
All other key fields still match exactly: substituted source and target bodies, offset,
site, record cursor, and incoming record map. Smaller requested fuel values are refused.
This does not assume a theorem for specializing arbitrary gadget arguments.

`CertifiedFuelRegression` reuses the positive-error phase-call certificate at source fuel 9
and target fuel 8. Conditions and bounds come directly from the original certificate;
the semantic endpoint follows from `generated.correct`, with the original positive error.


`CertifiedContext.withDefaultFuel` changes only a context's default target-fuel setting;
it preserves the certificate's explicit source and target fuel indices. Its `bodies` adapter
transports an existing provider without changing admission or bounds. Changing the actual
execution fuel uses `CertifiedFuel.increase`, with its monotonicity and groundness premises.
`increaseGenerated` reuses this context adapter after increasing the explicit indices.

`ShorMulModularFamilyProvider` applies these interfaces to the existing modular-addition
family at each requested symbolic site, record cursor, map and offset. The source body must
match the proved multiplication instance; the provider checks exact substituted bodies and
binder hygiene. Requested body fuels must be at least 30/141. Its default-context adapter lets
the same provider participate in a compiler with a different root fuel setting. This is not
an argument-specialization theorem or a whole-Shor compilation result.

### One specification-transport implementation

`CitedPacketCompiler` owns the common `correct`, `exact_source`, and `approximate_source`
theorems over produced semantic packets. Checked-call, backward-call, and certified-generation
endpoints delegate to these theorems. The backward endpoint uses `Packet.forget`, whose proof
already establishes the forward consequence; it does not reconstruct backward preservation
from a forward bound. Public endpoint statements and quantitative premises remain unchanged.


### Production resource summaries and cleanup

The multiplication copy entries and guarded modular-addition entry use joint certificates.
`ShorMulModularEntry` obtains its scope and allocation summaries from `calledCertificate`;
the separate `ShorMulModularEntrySummaries` compatibility module has been deleted.

For quantitative resource formulas, cite the preceding callee's scalar summary. The modular
entry's scope proof connects its actual generated expression to `ScopedRunAllocation.finalBase`
with a kernel-checked equality, then uses `finalBase_eval` and the callee's `scope_exit`.
Its record exit and upper boundary use the callee's `record_exit`; its lower boundary is
definitional. This avoids unfolding the entire composed implementation for each scalar formula.
The five existing theorem statements are preserved. The post-cleanup aggregate validates all
1346 required exports and the actual snapshot inputs; see handoff section 45.


### A production loop using the shared compiler theorem

`ShorMultiplicationCertifiedLoop` constructs the actual `!ctl!modMulConst` body with
`CertifiedFrontend.build` and the modular-addition family provider. Its scope and allocation
summaries are certificate projections. The compiler endpoint reuses library resolution and
context transport; `compiler_correct` applies `Generated.correct` and pins the actual target.
Physical admission is still an explicit premise, and the generated error bound is retained.
The nine loop exports are included in the 1355-export aggregate recorded in handoff section 46.


### Evaluated entry values and cached loop resource formulas

`ProductionEntryTransport` proves primitive admission equivalence for equal evaluated placement
entries, with source, context, environment and fuel fixed. It also exposes run interval equality,
skip admission transport and literalization of entry values. Its Rz and controlled-Rz rules
preserve the complete quantitative bound together with admission. These rules do not prove
arbitrary composite-callee transport or agreement between different parameter environments.

`ShorMulFinalCopyEntryTransport` applies the shared rule to the actual multiplication CCX copy.
`ShorMultiplicationCertifiedLoop` now exposes zero compiler error, record start `R`, record end
`R + (2868 * bits + 189) * bits`, and an explicit capacity theorem. Consumers should cite those
scalar lemmas rather than re-reducing the generated frontend result. Full physical admission
remains separate, and approximate source-spec transfer continues to retain the source error.
The aggregate validates 1368 required exports; see handoff section 47 for scope and evidence.
