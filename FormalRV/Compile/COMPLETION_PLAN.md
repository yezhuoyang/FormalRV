# M5: finite resource-verification roadmap

Rebaselined 2026-09-19 after the request to stop open-ended proof work. This supersedes the
previous R1-R4 task order and older semantic milestones. The previous plan is preserved in
[the pre-roadmap archive](../../docs/history/compile/COMPLETION_HISTORY_2026_09_19_BEFORE_FINITE_ROADMAP.md).

## Exact finish line

Verify the output of the existing OCaml compiler with an independent Lean checker. Do not
implement another compiler in Lean or prove that every OCaml execution succeeds. OCaml and
its exported evidence are untrusted inputs; the verified workflow must fail closed.

**M5 closes when one public workflow certifies the original QPPM text, selected signed code,
actual QEC text and reported QEC resource expressions together, with D1-D5 below passing.**
Its accepted certificate must establish:

1. Every required QPPM operation has its corresponding QEC protocol, preserving operands,
   parameters, guards, loop multiplicity and gadget bindings. Only specified erasures are
   allowed. Assume QPPM algorithm correctness; do not reprove its quantum semantics.
2. Each emitted local protocol satisfies its established code/protocol contract: merge/split
   code and signs, explicit preparation, magic ports, extraction supports and records, and
   every required helper resource.
3. For every parameter/table environment satisfying the explicit domain assumptions, the
   reported expressions bound those resources. Allocation respects required disjointness and
   declared capacities, including packed data blocks, full encoded ancilla blocks, physical
   helpers, syndrome records and outcome records.

The intended theorem shape is schematic, not a theorem already present:

```
verify(sourceText, code, qecText, evidence) = accepted certificate
  => source/protocol correspondence
     and local code/protocol contracts
     and (for every admissible environment, QEC resource bounds hold)
```

This is translation validation, not a proof of arbitrary OCaml execution. Exhaustion/refusal
cannot yield a certificate. An edited QEC artifact must be rechecked. Do not advertise raw
unverified output as covered by this theorem.

**Instance and family modes are distinct.** Keep `NativeResourceAudit.certify` as the existing
automatic instance checker and test oracle. It does not replace the family theorem. Unsupported
symbolic obligations may be refused, but required production examples cannot be silently
weakened to instance-only checks. Public inputs must not include a desired inequality,
whole execution history, or handwritten per-example proof.

QEC bounds are conservative reservations, not optimal live-qubit minima or runtime claims.
Private decoder/factory workspace and service time require the separate downstream system
certificate. Keep its existing bridges and the 27 system regression inputs. Completing all
QEC-to-system scheduling/service proofs is a **separate release**, not an expanding M5 task.
Any reported physical peak/work/time must carry that separate evidence. This explicitly narrows
the previous mixed QEC/system finish line; those open system obligations are not declared solved.

## Finish the existing compiler boundaries

Do not replace `Rules1` wholesale. Extract code only to remove duplicated sizing, an invariant
bypass, or a proof premise on the path below. This refines [PASS_ARCHITECTURE.md](PASS_ARCHITECTURE.md).

| Order | Existing production owner | Contract consumed by the next stage |
| --- | --- | --- |
| 1. Source admission | `Qppm_admission`, `Qppm_hygiene` | Immutable source, capture-free bindings, source-bound effects; checked link to original text. |
| 2. Code and protocol planning | `Qppm_admission.select`, `Local_plan`, extraction/service interfaces | One selected signed code and protocol description containing instructions, port shapes and resource requirements. |
| 3. Symbolic summaries | `Call_summary`, `Recursive_contract`, bound/pitch machinery | Four separate widths, parameter domain, checked loop/call summary equations. |
| 4. Placement and emission | `Resource_frame`, relocation, `Rules1`, `Qec_print` | Consume those same summaries for bands, arguments and headers; no independent width calculations. |
| 5. Independent validation | `NativePlan*`, `NativeScopedArtifact`, `CheckQecPlan.ps1` | Bind the actual source/code/output to one certificate with named conclusions. |

For decoder/factory dimension bugs, the common solution is an opaque interface owning the
input/output shapes, widths and code identity. Arguments, allocation and declarations must
come from that interface. Independently validate its fields in Lean: opaque OCaml types alone
are not a correctness proof. Do not invent a universal schema without real shared consumers.

## Five deliverables, in dependency order

These are gates, not five equal amounts of work or five promised conversation turns. Each has
substantial reusable work. D1-D4 are closed; only D5 remains open.

### D1 - Original-source coverage

**Change:** complete the missing loop-binder normalization association in `SourceFormalRenaming`
and `NativeScopedArtifact`, following what `Qppm_hygiene` actually transforms. Produce one
coverage ledger from the real `Qppm_ast.ast` and `Rules1.lower_step`, not stale rule comments.

The fixed constructor inventory is `Nop`, `App`, `ForRange`, `ForRangeH`, `ForRangeDown`, `Ite`,
`Cond`, `Embed`, `Call`, `MeasP`, `Meas`, `PrepMagic`, `PpmRot`, `FrameP`, `FrameC`, `Gate`, `Rot`.
Each row names its emitted form or existing refusal, checker clause, theorem and test. Account
for allowed erasures and operand/record/port bindings, not just instruction counts.

**Done:** original sources needing formal and loop renaming pass the same artifact endpoint;
deleted operations, changed operands/bounds and captured binders are rejected. Every accepted
constructor has a ledger row. Reuse ControlScope, SourcePasses, Lookup and descending/guarded
examples. No source quantum-history proof is required.

**Closed 2026-09-19:** [the 17-constructor ledger](SOURCE_COVERAGE.md) records the actual
lowering/checker boundary. `SourceNormalization` composes checked formal and loop renaming
and is consumed by the public artifact workflow. Two actual exports cover formal/global/loop
shadowing and all three loop forms. Six resource-relevant normalization mutations reject;
the prior formal-only gate also demonstrably refuses the new valid fixture. The public driver
certifies the shadowing fixture with an explicit resource environment. This closes source
association and coverage; uniform whole-program resource composition belongs to D3.

### D2 - Local protocol and resource contracts

**Change:** connect actual `Local_plan`/extraction manifests to the existing proofs for exactly
these protocol families: measurement merge/split; T/Y+/CCZ preparation; retained symbolic
rotation; frames; syndrome extraction. Bind instructions and dimensions to the same signed
code. Reuse the existing factory/decoder shape interfaces at the QEC service boundary.

**Done:** the endpoint derives each local contract and demand from checked emitted syntax.
Mutations of merge code/sign, preparation basis, helper band, extraction support/record width
and magic species/output width reject. Reuse Surface, Steane, LP2 and signed/non-CSS examples.
Opaque rotation/service assumptions are explicit; their contracted demand is not omitted.

**Excluded:** fault-tolerance, noise suppression, decoder accuracy, magic fidelity, geometry,
new synthesis algorithms, and reproving established local surgery mathematics.

**Closed 2026-09-19:** `NativeLocalContracts` derives the five local protocol contracts from
the existing accepted artifact. The public workflow emits `local_contracts_checked` for both
exact and normalized sources. The audit found and fixed an OCaml merged-type/base-code name
collision; a shared naming function now serves planning and declaration emission, while Lean
rejects ambiguous declarations. Actual Collision, LP2, Steane and non-CSS artifacts pass,
along with preparation/type/sign/support/width mutations and existing extraction controls.
The [D2 record](LOCAL_PROTOCOL_CONTRACTS.md) gives the exact claims, tests and service boundary.

### D3 - Symbolic resource composition

**Change:** derive the resource claim directly from accepted native plans and summary checks.
Reuse `NativePlanReservations`, `NativePlanCalls`, `NativePlanRecursion`, `Resource_frame`
and existing bound/relocation lemmas. The structural cases are leaf, sequence, parameter
branch, runtime guard, ascending/head-first/descending loop, embedding, ordinary call and
admitted rank-decreasing recursion.

Check leaf demand, seams, branch reservations, loop pitches, simultaneous call substitution
and recursive summaries. Guards reserve capacity for either outcome without claiming that
branch-local ports are always prepared. Use exact finite `tablemax` semantics and explicit
table/domain assumptions. Parameter samples cannot establish symbolic bounds.

**Done:** one generic accepted-plan theorem derives four-space bounds and required nonoverlap,
with packed-data/full-encoded-block accounting, for every admissible environment. Actual nested
loop/call and recursive Lookup artifacts obtain it automatically. Wrong pitch, hidden-base
capture, underestimated recursive width and bad nonmonotone-table bounds reject. No supplied
child resource proof or execution history remains.

**Cut unnecessary work:** do not prove that the executable expander or certificate generator
succeeds for every valid plan. Sound accepted summaries suffice. The present
`NativeResourceConstruction.Segment` quantifies over all fuel, including zero; it cannot serve
as the universal retained-call interface. Freeze its feature expansion and reuse useful lemmas.
Fuel-independence proofs belong here only if an endpoint conclusion actually needs them.

**Resolved technical risk:** recursive summary composition and source/target bindings required
a finite graph of body contracts and checked recursive activity. The automatic constructor and
its closure evidence below discharge this interface; no additional recursion milestone remains.

**Earlier D3 checkpoint, 2026-09-19 (superseded by closure below):** the zero-rank reservation condition is now
checked on the emitted QEC body, in both `Recursive_contract.emitted_guarded` and
`QecRecursiveScope`. `NativePlanCalls.summaryCheck` consumes that check. The associated
theorem derives positive rank at every reached self-call, including nested loops and runtime
guards. `NativePlanCalls.summaryRoot` constructs the body association and proves that
ordinary/recursive summary widths equal the checked root's exit cursors for every environment;
`call_from_root` consumes that result and derives positivity from the reached call site.
The remaining child-body resource certificate is still an induction hypothesis, not yet
discharged by a generic file theorem. These results do **not** close D3.

Validation: the actual Lookup native-plan gate and existing recursion-admission audit pass.
`ResourceComposition.RecursiveScope` adds nine clean checks (five negative controls), including
mutated Lookup output. The existing `ResourceComposition.Calls.emitted_resources` proof now
uses `call_from_root` instead of supplying a separate summary-width equality. OCaml recursion
tests pass, and Lookup plus the recursive-loop fixture regenerate byte-identical QEC output.
The public `CheckQecPlan.ps1 -CheckResources` workflow passes on `RecursiveLoop.qppm` at
`n = 2` (syntax budget 200, call fuel 6), certifying all four allocation spaces and a QEC
reservation of 22 physical qubits. This last check is explicitly instance-scoped.

**Earlier D3 follow-up, 2026-09-19 (superseded by closure below):** `ResourceContract.sound` now supplies the
generic structural/call-graph induction, using the actual decoder's syntax budget. Its finite
body contracts leave calls abstract; closing the graph derives the expanded four-space
allocation derivation for every producer-returned expansion, at arbitrary syntax/call budgets.
The rule covers protocol leaves, preparation, frames/rotations, guards, ranges, calls and
unused reservations. `optional` handles the zero-or-one-trip parameter branches. There is no
recursion-depth completeness proof or callee expansion/resource certificate in the graph rule.

`NativeResourceContract` consumes native measurement and call admission for these contracts
and connects them to the existing whole-file resource checker. `Calls.emitted_resources`
now uses that graph rule: its helper allocation proof is derived from native measurement
admission, instead of passed to `call_from_root`. The actual saved recursive helper file has
the all-rank/all-budget regression `RecursiveContracts.resources`, with a whole-file checker
consequence and successful decoder instances at ranks 0, 1 and 3. **That regression's finite
graph contracts are still assembled explicitly. It is not the automatic native-plan family
certificate required to close this gate.** Existing rank-specific proofs are retained only
for their existing consumers, not extended for Lookup.

At that checkpoint, the remaining D3 work was exactly (both items are now completed below):

1. Finish automatic native call-graph construction and descending-loop placement. The call-free
   cases listed below now construct `ResourceContract.Body` automatically. Ordinary/recursive
   calls still need graph references from checked substitutions/summaries and branch activity
   from `QecRecursiveScope`. The file constructor must derive graph closure, not accept `Closed`
   or child resource proofs from its caller. `NativeResourceRegions.Region` currently supports
   arbitrary abstract call relations only because its regions contain no calls; it must not be
   advertised as the graph-aware constructor.
2. Run the finished constructor on actual nested-loop **with calls** and recursive Lookup
   artifacts, then pass the required hidden-call-base and underestimated-recursive-width
   mutations. Nested call-free placement, table-maximum/pitch mutations and automatic
   header/physical capacity composition now pass below. This remains the original D3 closure
   check, not an additional milestone.

Validation of this follow-up: the new graph/native interface and recursive regression pass
clean-axiom checks. Native recursion multiplicity/guard/frame tests pass, and exporting
`RecursionAdmission/Helper.qppm` again produces byte-identical `ResourceComposition/Recursive.qec`.
No OCaml implementation bug was found or fixed in this follow-up. The public workflow still
reports instance certificates; automatic family integration remains D4 after D3's constructor.

**Earlier D3 automatic region construction, 2026-09-19 (superseded by closure below):**
`NativeResourceRegions.generate` now walks native plans against the actual emitted instruction
spines, accumulating all four symbolic placement offsets. It constructs finite body contracts
for local protocols, preparation, rotations/frames, sequences, runtime guards, ascending and
head-first loops, embeddings, and both parameter-branch forms. At nested leaves it checks the
actual placed bands, avoiding a separate handwritten relocated-syntax proof for each example.
Capture checks include the accumulated placement, and branch checks prove at-most-one execution.

`NativeResourceRegions.file` also derives packed-data capacity, all four declared register
bounds and full physical-block storage from checked headers and the selected explicit code.
The resulting generic theorems cover every scalar/table environment and every decoder-returned
execution; no sampled values, desired inequalities or child allocation certificates are inputs.
Source/protocol correspondence still comes from D1/D2 artifact admission. This resource-only
constructor is not yet the combined public family endpoint.

`ResourceComposition.GeneratedRegions.file_capacities_generated` accepts five real saved
artifacts: Nested, Loop, Table, Guarded and ControlScope/Rotation. Eight negative controls reject
zero pitch, a final table entry substituted for a maximum, missing/duplicated bodies, a branch
executed twice, a captured loop base, an undersized header and a different physical code.
The generic resource/physical theorems and regression checks pass the clean-axiom verifier.
Redundant per-example proof wrappers were removed; all five use the same constructor/theorems.

Fresh OCaml exports of all five produce byte-identical saved QEC. Table's embedded source
evidence was stale after source-comment removal; regeneration repaired its failing freshness
check without changing QEC. OCaml guard-reservation tests (90 extents and four symbolic guards)
and recursive multiplicity/guard/frame regressions pass. No OCaml implementation bug was
found or fixed in this follow-up. Required calls/recursion/descending cases still fail closed.

**Closed 2026-09-19:** `NativeResourceGraph.certifyFile` constructs the finite body contracts,
ordinary/recursive call references and their graph closure from native plans and actual QEC
syntax. Scoped activity derives positive recursive ranks from enclosing scalar loops; runtime
guards cannot invent rank positivity. Descending loops preserve the descending source index
while advancing allocation by the ascending iteration counter. No caller-supplied graph
closure, child resource proof, rank hypothesis or desired inequality remains.

`FileCertificate.resources` derives the four declared allocation-space bounds and disjointness
for every scalar/table environment and every producer-returned execution, at arbitrary budgets.
`FileCertificate.physical_storage` combines packed data blocks, full encoded ancilla blocks and
physical helpers into a disjoint physical reservation. Exhausted/refused executions yield no
execution certificate; this does not assert universal expansion or compiler success. Source
and local-protocol association remain D1/D2, joined to this resource certificate in D4.

`ResourceComposition.GeneratedGraph` automatically certifies six actual files: the recursive
helper, nested calls, a descending callee reached through nested calls, both Lookup inputs
(including the original `Lookup/Lookup.qppm` native plans), and the arbitrary-table example.
All four required negative categories reject: wrong pitch, captured hidden call base,
underestimated recursive width and a final table entry substituted for a finite maximum.
The earlier five file-capacity cases and eight mutations remain checked through its imports.
The generic theorems and regression proofs pass `#verify_clean`, using only standard axioms.

Validation: `lake build FormalRV.Examples.ResourceComposition.GeneratedGraph` passes. Fresh
OCaml exports match the saved QEC for NestedCalls, DescendingCalls, Recursive, LookupInputs and
original Lookup; the two new native artifacts and original Lookup native data also match.
The OCaml recursive multiplicity/guard/frame tests and guard-reservation regressions pass.
The two new examples and this regression module were registered in `ReviewQecExamples.ps1` (now in `archive/broken_2026_10_03/scripts/`)
and the Lean entry point. No new OCaml implementation bug was found in this closure session.
The D3 regression imports native data directly; it does not redundantly replay the separate
Lookup text-certificate tests. The combined public source/code/text/resource gate remains D4.

### D4 - One verified workflow

**Change:** extend `scripts/drivers/CheckQecPlan.ps1` and existing artifact certificates; do not add
another driver. Join D1-D3 on identical source, code, QEC and plan objects. Keep `export_plan`
as an exporter: its output becomes certified only after the Lean gate succeeds.

**Done:** one command produces an explicit instance or family certificate and named resource
conclusions, or a named failure. Actual-file freshness and source/code/output/table identity
are checked. The family result uses D3, not a supplied desired inequality. No `sorry`, custom
axioms or unchecked evaluation are correctness evidence. Document the trust boundary.

**Closed 2026-09-19:** `NativeFamilyArtifact.Certificate` joins the existing exact, formal-renamed
or normalized artifact admission to D3's automatic allocation certificate, with identical
source, native plans and target objects. Its named conclusions expose original-source parsing
and association, target text, selected signed code, local contracts, four-space bounds and
physical storage. Its constructor derives the configuration from the target declarations;
callers supply no resource inequality or per-example proof.

`CheckQecPlan.ps1` now defaults to family certification. Explicit instance mode and the legacy
`-CheckResources` alias remain supported. `-Qec` validates an existing file without overwriting
it; a mismatch can reject early, but matching hashes never substitute for the kernel's text
identity proof. Independent driver-controlled file reads are consumed by the final certificate.
Instance values are refused in family mode instead of being silently ignored. The
[workflow guide](VERIFIED_WORKFLOW.md) records the exact claims and trust boundary.

The review also fixed a public-workflow path bug: .NET resolved relative paths against the
process's startup directory after a PowerShell location change. Source, QEC and output paths
now use the caller's current PowerShell location. The new regression checks all three from
inside `compiler`.

Validation: the generic endpoint build and all clean-axiom checks pass. The bounded public
workflow regression passes 16 checks: ten acceptances covering exact, formal-renamed,
loop-normalized, recursive, nested/descending-call, table, non-CSS, explicit-instance,
existing-QEC and relative-path cases; six refusals covering preparation/code/operand changes,
source/QEC mismatch, mixed mode options and output/input aliasing. A concurrent compiler edit
temporarily interrupted the first invocation before a refusal test could run; after its owner
repaired the exporter, the remaining cases passed. The report preserves that execution note.
Evidence is in `compiler/_scratch/d4-workflow/results.json`, per-case logs and
`compiler/_scratch/d4-endpoint.log`. `TestQecPlanWorkflow.ps1` reproduces the complete matrix and
is registered in the full example review. This closes integration, not the D5 release corpus.

### D5 - Release, prune and stop

**Change:** run the fixed manifest after integration: 36 positive QEC outputs and 15 existing
historical/refusal controls. Keep the 27 downstream system regression inputs, distinguishing
regression success from a new universal system-correctness claim.

**Done:** required positives regenerate and certify in their declared scope; required negatives
reject; the public theorem and clean-axiom checks pass. One reproducible report lists the
supported forms, parameter assumptions and certificate modes. Freshness alone is insufficient.
Do not relabel a required positive as unsupported to pass.

Inspect import reachability from the endpoint and retained tests. Delete superseded proof
implementations and their proof-only demonstrations as authorized by the user; update their
registrations and the README. Preserve useful compiler-bug counterexamples and retained APIs.
The [first pruning pass](../../docs/history/compile/PROOF_PRUNING_2026_09_19.md) deleted 71 modules and 7,291 lines from
the alternate retained-call compiler branch. This cleanup does not close the release gate.

**Stop:** mark resource-scoped M5 closed. New semantic research, language features, optimal
scheduling and general QEC-to-system refinement are separately named work.

## Stop doing these now

- Extend record/port histories or whole-file quantum replay without a D1-D4 consumer.
- Prove universal completeness of a second Lean compiler or resource generator.
- Add a handwritten all-parameter proof for each new example.
- Generalize fuel/context/continuation interfaces beyond the resource theorem's needs.
- Refactor broadly or delete files merely because their names look old.
- Repeat the full slow corpus after unrelated local lemmas.

Some of these proofs have mathematical value; that does not make them necessary for this
project. The user explicitly authorized deleting unnecessary proofs. Check dependencies and
remove the obsolete implementation and proof-only consumers, rather than preserving them
solely because they once had a public name or a blanket build registration.

## Progress and enforcement

The **96% estimate is withdrawn**. Historical evidence includes 36/36 QEC freshness, native
regression passes and clean local/selected composition proofs. These do not measure remaining
endpoint work. See [the evidence audit](../../docs/history/compile/PROGRESS_AUDIT_2026_09_19.md).

`Closure gates: [####-] 4/5 closed (80% of gates; not an estimate of remaining effort)`

Each work session names one D-item, the exact missing interface/theorem/test, and its result.
Every new lemma needs a named endpoint consumer; otherwise defer it. Each discovered compiler
bug gets a minimal OCaml regression and relevant negative certificate check. Close a gate only
with executable evidence; theorem/file counts do not increase a completion percentage.

If two consecutive sessions produce only auxiliary lemmas without fixing a failing input or
removing an endpoint premise, stop that proof approach and report the concrete design obstacle.
Refactor the production/interface boundary or revise the claim explicitly. This is a review
trigger, not a claim that an unknown proof takes two sessions. New milestone gates require a
counterexample to a fixed claim and an explicit scope-change explanation.

**Next: D5 only.** Run the fixed release matrix through the declared certificate modes,
preserve the downstream system regression boundary, prune superseded proofs and publish the
reproducible report. Then stop: the resource-scoped M5 finish line is unchanged.


D5 execution record: [D5_RELEASE.md](D5_RELEASE.md) gives the fixed commands, control-to-checker
mapping, current results and performance findings. The 36 QEC freshness and six refusal checks
pass, as do all nine historical-control checks and clean public endpoint checks. Five additional
unused proof wrappers were removed. The complete family and 27-system-input matrices remain
open; compact metadata sharing reduces the actual Cuccaro proof export by about 65% without
changing QEC output, and its kernel equality/regression checks pass. 17/36 family positives
are confirmed, including the exact DJ proof after fixing the driver stack limit. A narrow
release-horizon optimization passes 18,750 old/new clock comparisons and the targeted
scheduling controls. The remaining work is still the same release matrix; no gate percentage
changed and no new proof milestone was added. The release exposed a combined-check memory
limit and large-file freshness comparison cost; the exporter now checks the existing passes
separately and avoids redundant text normalization. The regenerated fixture checks pass;
the large DJ freshness reproduction and public family workflow now pass with an aligned
line reader, which also rejects an altered preparation. The remaining large release cases
are still being checked. A tested retained-call scheduler fix from the parallel user task
is included in the current 27-input downstream rerun.
