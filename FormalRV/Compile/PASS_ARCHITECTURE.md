# Resource-first QPPM → QEC passes

This document covers the R1 back end (`compiler/lib/rules1.ml`) and the flat Lean validators in
this directory. The verified `.qppm` -> `.qec` pass chain (`compiler/lib/lower_*.ml`) is
described in [Passes/README.md](Passes/README.md) and
[QPPM_TO_QEC_PASSES.md](../../docs/design/QPPM_TO_QEC_PASSES.md).

The [finite M5 roadmap](COMPLETION_PLAN.md) controls scope and acceptance as of 2026-09-19.
This document describes existing boundaries and their history, not a mandate to refactor
every stage before finishing. Extract a production boundary only when it removes duplicated
resource calculations, an invariant bypass, or a named endpoint premise. Independent output
validation is the verification strategy; universal compiler/generator acceptance is excluded.

The public family/instance certificate command and its trust boundary are documented in
[VERIFIED_WORKFLOW.md](VERIFIED_WORKFLOW.md).

The public compiler should consume the result of one pass at a time. A pass establishes a
specific invariant about its exact immutable input/output; a later pass may rely on it.
Printing a valid local surgery is not a substitute for establishing that it implements every
required source operation. These boundaries organize the existing resource-first deliverables;
they are not additional proof-only milestones.

## Dependency order

| Pass | Work and output guarantee | Existing code and implementation status |
| --- | --- | --- |
| 1. Source interfaces | Unique global parameters, gadget names and formal names; reserved identifiers excluded. Register kinds already reside in the source AST. | `Qppm_admission.check_names` now returns opaque `named`. This is interface admission, not a claim that all symbolic indices are in bounds. |
| 2. Scope normalization | Reject implicit caller-local capture; separate mutable gadget formals from global dimensions; rename shadowed loop binders; check resulting scope. Retain parametric bodies and calls. | `Qppm_admission.normalize : named -> scoped` owns `Qppm_call_scope`, `Qppm_hygiene`, `Qppm_scope`. `SourceFormalRenaming` checks whole formal-renamed bodies and proves numeric preservation; `NativeScopedArtifact` composes this pass with actual-file and resource admission. General loop renaming remains separate. |
| 3. Dependency and state effects | Discover callee dependencies and recursive components; conservatively describe overwritten records/prepared ports. Track definite producers and branch-sensitive availability separately from reserved capacity. | Source-bound effect analysis is extracted as `analyze : scoped -> analyzed`; the effect table is computed from the stored normalized source. `Qppm_effects` already has a sound Lean reference analysis. Dependency ordering and detailed producer resolution still live partly in R1. |
| 4. Local protocol planning | Using the checked code and resolved logical operands, select surgery/preparation/rotation templates. Every required local instruction and its resource manifest is explicit; logical port identities remain symbolic. | `Local_plan.measurement_protocol` now derives measurement requirements before allocation; `place_measurement` consumes that opaque plan and its four-space resource projection. `NativePlanMeasurements` validates the actual emitted measurement plan; `NativeLocalContracts` derives its local contract. A complete structured plan including preparation/rotation and control flow remains open. Source/use-def analysis must precede resolving a prepared operand; code admission must precede deriving code widths. |
| 5. Resource summaries | Compose local manifests through sequence, branches, loops and calls. Produce separate symbolic widths for physical/logical ancillas and each record register, with interval/domain obligations. Solve supported recursive recurrences in dependency order. | `Call_summary` now owns each callee's checked signature and four widths; its opaque invocation supplies bindings, emitted arguments and cursor advancement. Summary derivation still uses R1's allocation/probing. Existing `Resource_frame`, `Recursive_contract`, `Resource_expr`, `tablemax` and pitch checks remain in use. |
| 6. Symbolic allocation | Give each reserved resource a band, relocate logical ports and record identities, prove containment and required nonoverlap. Keep branch-active ports separate from reserved bands. | Existing resource-frame and relocation code/certificates. Refactor to consume immutable summaries, avoiding re-lowering a body to discover its size. |
| 7. QEC emission and independent validation | Serialize the allocated plan, derive declarations from its same code/resource data, check coverage and artifact consistency. No new allocation or protocol choice during printing. | `export_plan` now requires independent source parsing, complete rendered-QEC agreement and saved-file freshness in `NativePlanArtifact.Certificate`. `CheckQecPlan.ps1` runs the proof directly. Whole-program resource composition and certification of all production paths remain open. |

Code admission is a parallel input to pass 4: algebraic code validity and the supported logical
layout must be established before code-dependent protocol/resource calculations. It need not
block pure source naming. For recursive gadgets, termination/recurrence-shape analysis precedes
summary construction; parent/child reserved widths must be solved before allocation. Physical
time scheduling and machine/service capacity admission remain downstream QEC→system passes.

No pass proves an arbitrary symbolic inequality merely by failing to disprove it. Unknown
index order, synthesis-table bounds and other parameter requirements remain explicit obligations
until independently checked or stated as theorem premises. Unsupported cases are refused.

## Admission types in R1

`compiler/lib/qppm_admission.ml/.mli` exposes distinct opaque `named`, `scoped` and `analyzed`
types. The only way to obtain analysis is through the ordered constructors. The analyzed value
contains both the normalized source and the effect table derived from it. Returning immutable
projections does not let a caller replace its source while retaining old analysis.

`Rules1.compile` is now the composition of admission/normalization/analysis and
`Rules1.compile_analyzed`. The latter does not repeat source-name/scope checks or infer effects.
The code check still precedes creating a lowering context. Existing low-level R1 functions
remain test/internal entry points; they are not advertised as the admitted whole-file pipeline.
The standalone gadget-environment entry also uses the shared interface checker, so it cannot
bypass duplicate-formal refusal. It does not establish the full normalized-source contract.
No intermediate pass expands loops or inlines gadget calls.

This separation exposed a real bug: the former public parser/compiler accepted `choose(x, x)`
and emitted both formals, including when called with different actual values. Resource formulas
then have no unambiguous formal-position interpretation. Source admission now rejects duplicate
formals and global parameters before any lowering-plan callback. Frozen actual old source/QEC
files are in `Examples/SourcePasses/Before`; they are not regenerated.

## Lean contracts and limits

`SourcePasses.lean` uses the existing `QppmFile` and `PPMGadget` types. It proves:

- the interface checker is equivalent to the stated uniqueness invariant;
- accepted source admission preserves the source;
- each admitted formal name identifies a unique argument position;
- an analysis certificate indexed by the exact source supplies the existing sound effect
  invariant at every finite call depth, without rerunning inference in later proofs.

The effect proof reuses `EffectInference.checked_sound` and `infer_checked`; it does not duplicate
the recursive proof. Its preservation theorem still assumes the existing source derivation,
as the reference semantics requires. Neither this theorem nor the new OCaml opaque types prove
arbitrary OCaml execution, scope-normalization equivalence, or whole-compiler correctness.

The source-pass audit (`archive/broken_2026_10_03/Examples/SourcePasses/Audit.lean`, retired
because it no longer builds) independently read actual source files, rejected the frozen
duplicate, admitted the two regenerated parametric Examples, and checked the actual OCaml tables
exported in `FormalRV/Examples/SourcePasses/Current/Effects.lean` against those parsed sources. The accepted table becomes a
source-indexed analysis certificate; it is not replaced by Lean's independently inferred table.
Native regressions exercise the public and staged pipelines and check that their
complete results agree, that analysis is reusable, and that different sources get different
effect tables. Existing scope/effect/surgery tests remain the regression gate.

Validation logs: `compiler/_scratch/source-passes-native.log`, `source-passes-lean.log`, and
`source-passes-artifact-lean.log`. Six selected native suites passed. The generic pass-contract
module and actual-source audit pass Lean's clean-axiom checks. The new review-script gate
regenerates two QPPM/QEC pairs and the actual effect tables; it excludes frozen negatives.
`source-passes-entry-native.log` records both entry-point regressions and exact regeneration
of all five artifacts after the final entry-point update.

Comparison with the older release Examples found identical source files. The direct R1 exports
omit the CLI's appended census comment/block; `GadgetLoop.qec` also reflects the existing
data-capacity header correction (`base + 2*n` instead of literal `2`). The older release files
were not overwritten by this refactor. Fresh pass evidence is kept in `SourcePasses/Current`.

## Rule for subsequent extraction

Every new boundary must remove an actual dependency or duplicated calculation from the next
stage. Give its output an opaque constructor and a source-indexed Lean invariant, and move the
production consumer to that output. Preserve the original source/protocol identity through
transformations; if a transformation changes an invariant, prove preservation or revalidate the
affected invariant before consumption. A record of unchecked booleans is not a pass certificate.

The measurement leaf now has an allocation-independent resource manifest; see the
[measurement checkpoint](../../docs/history/compile/MEASUREMENT_MANIFEST_CHECKPOINT.md). Extend that boundary to structured
plans, then separate summary composition from allocation. Reuse the existing local certificates and
stop adding history lemmas that do not discharge one of these actual production boundaries.

Before any protocol sizing, `Qppm_admission.select` now binds the full signed code to the
admitted source in an opaque `selected` value. Both R1 entry points consume this pass. Code
names/dimensions alone are insufficient: replacing a logical sign changes the operation.
The independent selected-file certificate checks the same association; see the
[code-selection checkpoint](../../docs/history/compile/CODE_SELECTION_CHECKPOINT.md). Headerless library callers retain
their explicit code choice; standalone export resolves its documented default.

The final R1 artifact and the public R2 input now share `Qec_global_capacity.validate`.
Source scope admission alone cannot establish this invariant: compiler-generated family extents
and maintenance loops introduce implicit reads of global register dimensions. The new pass checks
those actual dimensions against every scalar call/loop binding before R1 returns the file or R2
inserts maintenance. Its Lean counterpart derives preservation for arbitrary parameter values,
and `capacity_files_checked` makes it part of the saved-artifact gate. See the
[global-capacity checkpoint](../../docs/history/compile/GLOBAL_CAPACITY_CHECKPOINT.md) for the missing-36-measurements
counterexample, supported identity bindings and conservative refusal boundary.

`Qec_data_capacity.admit` now resolves an opaque data-register interface from the completed
declarations. It checks redundant header agreement and supplies the same block count to R2's
maintenance and physical totals. A typed declaration supplies an omitted duplicate header;
unknown untyped library widths remain explicit and are excluded by `data_files_checked`.
See the [data-capacity checkpoint](../../docs/history/compile/DATA_CAPACITY_CHECKPOINT.md). This separates declaration
consistency from the preceding call-binding preservation check, so neither pass has to guess
which of two inconsistent dimensions the following compiler stage will use.

The [call-summary checkpoint](../../docs/history/compile/CALL_SUMMARY_CHECKPOINT.md) isolates the retained-call consumer
first. It removes mixed user/generated formals and separately editable resource-width fields,
fixes three actual interface collisions, and preserves the established exported plan format.
Recursive sizing probes are not yet eliminated; this checkpoint must not be reported as that
larger separation being complete.

R2's preallocation record scan now includes retained calls through the opaque
`Qec_call_records` interface. Scalar/family argument admission is reused before substituting
the declaration's record window; the loop-bound pass closes the resulting endpoint before
scratch allocation. Calls are preserved. This fixes an actual cross-call record collision;
see [the call-window checkpoint](../../docs/history/compile/CALL_RECORD_WINDOW_CHECKPOINT.md) for the separate
declaration/body proof obligation and the checked native-header connection.

The whole-file resource admission boundary now consumes the completed emitted artifact and an
explicit parameter environment. `NativeResourceAudit` composes the existing independent target
expander with the existing reservation producer, then checks the four final capacities. Its
opaque evidence is the existing typed reservation derivation, not unchecked summary booleans.
The combined artifact certificate keeps source/code/plan admission and global allocation on
identical file objects. This closes automatic instance certification; deriving universal
acceptance from the symbolic native plan is still separate. See the
[allocation checkpoint](../../docs/history/compile/WHOLE_PROGRAM_ALLOCATION_CHECKPOINT.md).

`NativePlanWindows` now turns the existing accepted leaf checks into four-space windows for
arbitrary environments and call frames. `NativePlanLoopWindows` composes them using the
existing symbolic pitch checker and scheduler. `NativeResourceAudit.complete` links a composed
derivation to actual checker acceptance. The saved variable-workspace loop has a complete
emitted-file certificate for every parameter value; generic native-plan induction remains
open. No additional OCaml pass or parallel resource semantics was introduced for these proofs.

Call summaries now enforce placement independence at their opaque constructor: widths may
depend on source parameters and tables, but not hidden scalar bases installed on entry. The
mandatory Lean call check independently verifies the condition, then proves that caller-side
substitution and callee-side width evaluation coincide. The ordinary-call window rule and
actual emitted helper-call Example use that theorem. See the
[updated call-summary checkpoint](../../docs/history/compile/CALL_SUMMARY_CHECKPOINT.md); full native-plan induction
and recursive reachability composition are still separate obligations.

The final R1 artifact now crosses the existing `Qec_scalar_scope` boundary before it is
returned, matching R2's scalar admission. The mandatory Lean native coverage gate independently
checks the same whole-file scope, parameter-list identity and reserved source namespace.
This closes an undeclared-service-input defect and an accepted mutation that captured a branch
parameter and changed five requested magic states to zero. The existing scope invariant supplies
loop-entry preservation of resource expressions; no second scope pass or resource model was
added. See [the control-scope checkpoint](../../docs/history/compile/CONTROL_SCOPE_CHECKPOINT.md).
