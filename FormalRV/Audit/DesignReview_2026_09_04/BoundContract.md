# Strict QParamSpecPPM body binding (2026-09-06)

## Defects addressed by the new entry point

- `QppmFile.prog` defaults to `nop` for a library. Reading this field alone cannot establish
  that any program was present. `BoundContract.parse` checks the existing layout for exactly
  one explicit program header when program selection is requested.
- The file parser overwrites earlier program bodies when two program blocks appear. The new
  reader rejects duplicate programs before reflection.
- Gadget and spec lists permit duplicate names. Calls would therefore depend on lookup order.
  The new reader requires unique gadget names throughout the file and exactly one selected spec.
  It also rejects duplicate unselected rows and orphan rows without a gadget or explicit program,
  so other written obligations cannot remain ambiguously owned inside an admitted file.
- `spec program:` is the row of the nameless program. Allowing a gadget named `program` would
  give the same row two possible owners. The new entry point reserves this name explicitly.
- `QppmFile.resource?` records the last spec's resource line. Selecting an earlier gadget spec
  while using this global field can silently attach a different unit's resource claim.
  The new reader extracts the resource text from the same selected row as its semantic clauses.
- The file parser's simple resource `filterMap` can discard malformed entries. The new lexical
  reader rejects malformed entries, empty fields, unmatched delimiters, and duplicate resource
  columns, then delegates field names, completeness, and all expressions to `ResourceColumn`.
- Existing separate constants for a body, spec, definitions, and checks can be paired manually.
  The new commands produce one privately constructed `Contract`, retaining body parameters,
  parsed file, spec, definitions, all eight checks, outcome error, and resource column.
- `SpecParse.semanticLines` removed only physical resource header lines, leaving wrapped
  resource fields behind to be interpreted as continuations of quantum/outcome assertions.
  It now uses the existing `logicalLines` helper before stripping that complete column.
  The positive fixture wraps both resource columns and an explicit regression checks that
  neither continuation leaks into the quantum row.
- `SpecParse.blockOf` leaves `SpecBlock.qWidth` absent even for a program with an explicit
  `program[q: ..., c: ...]` header. The generic compiler context checker checks variables and
  arrays but does not constrain `Ctx.rbase`. Together these omissions permit a separately
  chosen context to interpret `c[j]` against the wrong physical register. The new program
  binding retains the existing `parseQWidth` result and requires the
  program context's record base to match the parsed header. Gadget contexts remain call-site
  parameters because the current `.qppm` gadget header has no declared `q:` width.
- `scripts/lean_checks/CheckQppmSpecParse.lean:161–177` still duplicates `cutWithin`, `normOps`, and
  `semanticLines`, including the obsolete physical-line filter and no compilation-directive
  handling. This contradicts the shared reader's claim that the checker imports one owner.
  The checker should delegate to the shared API; this task records the debt without editing
  the root-owned emitter/checker scripts.

## Proof interface and remaining scope

`CompilationVerified` requires its witness target, target spec, definitions, and raw gadget
environment to equal this contract's projections. Its `sound` theorem forwards the existing
checked compiler theorem with those pins. `OutcomeObligation` uses the existing approximate
outcome interpreter on the denotation of the same body. `with_outcomes` combines those two
proofs for the same actual execution.

`ResourceObligation` pins an actual successful scoped call expansion before using the existing
`ResourceColumn.Correct`. That existing meaning currently specializes to exact instructions,
requiring `synthEps = 0`; the interface does not claim to solve approximate resource accounting.
The embedding client still supplies and pins `dataEnd` to its placement.

`CorrectUnder` now provides the corresponding guarded resource interface. It uses the existing
`SpecBlock.pre` and `ApproximateObligation.ContextFor`, so an authored scalar total may be
constrained by an existing SExpr sum in the selected `requires`. It and the unchanged global
`Correct` share the same `CorrectAt` count/layout equations. `ResourceObligationUnder` fixes
the block and definitions to the selected contract; the execution bound requires that actual
parsed precondition and reuses compilation's parameter-context check. The exact-instruction
limitation remains explicit; this does not invent a policy for unresolved synthesis requests.

`AuthoredResourceTotals.qppm` is a separate nonuniform-loop regression: successive inner loops
perform one and two measurements, while `measTotal` is defined in the source by a finite sum.
Its proof targets the actual `ResourceUsage.reserved` computation and scoped body. It does not
use an independent hand-written count evaluator or claim quantum compiler correctness.

The commands parse data and manufacture no semantic proofs. The parser and reflection remain
the same explicit trust boundary as `FromQppm` and `SpecParse`. Existing weaker readers remain
available for compatibility; their clients have not been silently declared migrated. The new
fixture tests binding only, and is not represented as a complete compiler-correctness proof.

## Validation

The focused fixture is `Audit/CompilationApproximation_2026_09_05/BoundContract.qppm`. Its Lean
regression reads both the gadget and the nameless program from that exact file, checks their
distinct bodies and resource columns, and exercises positive and negative parser cases.

The program-width version of `BoundContract` passed a direct check with both clean gates in
`bound-contract-check.log`. `ResourceColumn` passed all six old/new clean gates in
`resource-under-check.log`. The final versions of the two owners and both regression modules
passed a combined direct check, exit 0, with all 21 clean gates in
`bound-contract-combined-check.log`. This includes the source-authored summed resource total,
its actual scoped-body resource obligation, and a nonempty parsed precondition. The combined
check used a temporary concatenation of the exact module bodies with shared imports; it did
not create or replace build artifacts. Both owners and both regression modules subsequently
passed their separate ordinary module builds in `binding-allocator-leaf-build.log`, including
the additional orphan/duplicate-unselected-row negative controls.

## Authored resource expressions and pending synthesis (2026-09-06)

The legacy resource column admitted only `GExpr` count/layout fields. This prevented a generic
gadget from writing its actual parameter-dependent sum: one global scalar total cannot serve
different calls with different arguments. `AuthoredResourceColumn` now parses those fields with
the existing `SExpr` parser and evaluates them through the same `DefEnv`, `Ctx`, and fuel as the
selected specification. The legacy column and commands retain their APIs.

`qppm_authored_gadget_contract_def` and `qppm_authored_program_contract_def` use the same strict
same-file selection implementation. The contract data is generic only in its resource column;
body, parameters, specification, definitions, checks, and outcomes still come from one selection.
Every integer field must be proved equal to an actual natural count or allocation width. Complex
or fractional values are not accepted by merely flooring them. The synthesis error expression
must match the selected quantum postcondition's error expression.

The policy-resolved resource endpoint additionally requires successful resolution of the actual
selected body and gadget environment by the same policy as the compilation witness. It then
requires successful scoped allocation and the existing reserved-count/layout equalities. Merely
parsing a pending synthesis profile provides none of these proofs.

`ResourceExpressions` derives syntax for finite sums and parameterized count functions. A loop
from `lo` to `hi` becomes the nonnegative difference of two prefix sums. Both bounds remain
outside the summation binder, including when a lower bound mentions an outer variable with the
same name. The clean `interval_value` theorem proves this expression equals the actual sequence
of natural loop indices. Natural subtraction and remainder at zero are preserved explicitly.

The emitter has an explicit `--pending` mode for unresolved synthesis/layout obligations. Its
default mode still refuses unresolved synthesis and unsuccessful scoped allocation. Pending
ancilla, record, and gadget data-end reservations are declared parameters, not claimed execution
counts. Measurement/frame/magic counts are separate authored functions. Recursive resource
functions use the existing specification evaluator's fuel; their adequacy is an outstanding
certificate requirement, not an assumed fixed-point or a guessed memo pass count. The existing
error-input admission also refuses function-valued budgets until definition/fuel coverage is
proved. This work does not bypass that admission.

The new authored column and generic binding plus both legacy fixtures passed a combined direct
check with 20 clean gates (`authored-bound-contract-check.log`, exit 0), then their ordinary
module build (`authored-contract-build.log`, 3827 jobs). The additional policy-resolved endpoint
passed a separate direct check with all six binding gates
(`resolved-authored-contract-check.log`, exit 0). `ResourceExpressions` passed its clean gate
and ordinary build. These checks establish the stated interfaces; no GE physical resource or
success theorem is inferred from them.

## Shared file binding and placement correction (2026-09-06)

Repeated selected-row parsing reparsed the entire definition environment several times per
gadget. `SpecParse.PreparedFile` now carries one parsed environment/context into the unchanged
strict row parser. `parseAuthoredBundle` checks every actual gadget and the explicit program
against that shared preparation. `qppm_authored_contracts_def` reflects the file and definitions
once, with separate bound rows. Its getter requires evidence that the exact named selection
exists; missing selections have no default body. `Bundle.get_selection`, `get_defs`, and
`get_mem` provide reusable bridges without unfolding a large file in every proof.

The canonical GE file now contains all 33 reachable gadget contracts, its program contract, and
all nine required resource fields. The emitter's complete cached validation and readable-name
generation passed in 73.6 seconds (`resource-emitter-GE-cached-check.log`, exit 0); the equivalent
uncached pass took about fifteen minutes. Only `mulInPlaceConst` and `holdCtrl` were omitted,
after transitive closure checking. Generated names use a collision-checked `ppm0_` prefix rather
than long strings of underscores. Subsequent authored coherent rows belong to the canonical
`.qppm` file. Default re-emission refuses to replace differing contracts; replacing them requires
the explicit `--replace-contracts` mode. No such replacement is permitted by this workflow after
the authored-row handoff.

The previous strict resource endpoint still took `dataEnd` as a free placement argument. Its
count proof could therefore pass at `dataEnd=2` for a program declaring one quantum and two
classical wires, even though the compiler's parity resource then overlapped the declared data
region. `DataEndBound` now pins program placement to the actual parsed `qWidth+cWidth`.
For gadgets, legitimate caller placement must contain the quantum assertion wires, classical
assertion bands, and outcome readout footprint, interpreted under the actual source binders.
It reuses `Assertion.wires`, `Band.wires`, and `Meaning.eventWidth`; it does not add an instruction
interpreter. Instruction geometry and successful compiler allocation remain separate obligations.
All guarded resource endpoints, including the policy-resolved endpoint, retain this placement
requirement. The two authored total/expression fixtures now use `dataEnd=3`, embedding4, and
dimension at least4. Their counts remain three measurements; no loop body was changed.

`QppmBindings.lean` is the single canonical GE owner. It exposes all named contracts and shared
definitions. Its `all_body_bindings` theorem pins the selection, body, and formal parameters of
every bound row to the actual parsed declarations. Binding and body equality are data facts,
not semantic correctness certificates.

The actual default physical emitter was also tested after authored-row handoff. It refused
`gModExpIdealLoaded` because scoped allocation still requires specialization or a proved
reservation, returned exit1, and left the artifact's SHA256 unchanged
(`resource-emitter-physical-refusal.log`). Pending synthesis/layout expressions therefore remain
visible proof obligations; they have not been promoted to admitted physical resource figures.

The final placement/interface ordinary build passed all 3831 jobs in
`canonical-qppm-placement-build.log`: ten generic binding gates, eleven binding regression
gates, seven authored-resource fixture gates, and five central GE binding gates. The central
`selected_body_declared` bridge derives a checked getter's actual declaration membership from
the shared body map. The final emitter source also passed its direct check after removal of the
dead `ensures unspecified` fallback (`resource-emitter-final-source-check.log`, exit 0).
Temporary concatenated checking files were deleted after ordinary module validation; their
diagnostic transcripts remain in this review directory.

## Paused logical/physical dimension repair (2026-09-06)

The user redirected this task to Audit `.prog` semantic correctness. Compiler and `.qppm`
work is paused and handed off, with no claim that its latest saved changes build together.

The full-register source contract exposed an admission gap: using the physical embedding size
as the source `dim` makes a full spectator band overlap every compiler resource. The saved
`CheckedCompilation.Witness.logicalWidth` repair gives the source context a bounded logical
width while retaining the actual physical dimension in every channel and certificate. Its
standalone check passed four clean gates (`logical-width-checked-core.log`, exit 0), but it has
not been rebuilt ordinarily.

The saved `BoundContract` changes add full source-width coverage and
`AuthoredResourceVerifiedAt`, an explicitly concrete-context resource endpoint. It checks the
actual parsed precondition, the exact authored count column, successful same-policy expansion,
source/data footprints, physical allocation placement, and embedding fit. The universal
`CorrectUnder` endpoints remain present. These latest binding changes are **not yet checked**
against rebuilt imports and must not be described as admitted.

`HoareCopyWindowContract.lean` passed twelve clean gates, including the exact canonical parsed
coherent row, geometry derived from its requires clause, a satisfiable precondition, and the
same row padded from logical width into larger physical dimension
(`copy-window-padded-contract.log`, exit 0). This establishes the source copy semantics; it
does not manufacture the remaining physical compilation certificate.

The retained `LogicalWidthFixtureEmit.lean` probe renders the existing production CX body and
checks its actual counters: six measurements, eight frame instructions, no T states, three
ancillas, and nine fresh records. The proposed logical-width-two / physical-width-fifteen
admission regression was **not implemented** before the scope correction. Probe validation is
recorded in `logical-width-fixture-render.log` (exit 0).
