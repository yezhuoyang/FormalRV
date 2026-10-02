# Full-program compilation continuation

The 2026-09-24 checkpoint adds conservative loop record preservation and repairs
a verified-normalization rendering slowdown. See the
[current executable receipt](../../FormalRV/Audit/Resource/Reports/LOOP_RECORD_PRESERVATION_CONTINUATION.json).
All three fresh QPPM generations repeat, but still differ from stored snapshots;
full-paper resource admissions remain **0/3**. Earlier results below retain
their original scope and compiler versions.

The 2026-09-20 continuation uses current authored programs to generate fresh
QPPM review inputs, then uses `prepare_qec` and `qec_sys`. Canonical paper
snapshots are unchanged because other audits bind to their bytes. Review
artifacts and diagnostic snapshots are under
`compiler/_scratch/three_paper_pipeline`. They are not paper certificates.

## External code declarations

`prepare_qec input.qppm --code LP24 --distance 24 --codes-from catalog.qec
-o output.qec` imports only the existing catalog's code declarations. The
source program is unchanged. Conflicting declarations with the same name are
rejected; identical declarations are shared. The generated QEC includes the
selected concrete code. Source, catalog and layout bytes are checked again
before replacing the output.

The full Cain–Xu arithmetic source lowers with the concrete LP24 declaration.
This all-LP24 comparison does not implement the paper's heterogeneous
architecture, bridge, packed factory or fault-tolerance protocol. In particular,
the selected 11,033-qubit space-efficient profile uses Gidney2025 arithmetic,
whereas the current authored Cain–Xu program uses the time-efficient arithmetic
structure. Do not promote this comparison into a paper root or call its
resource use a reproduction of that profile.

## Conditional source records

`prepare_qec` accepts the opt-in setting
`--zero-on-skip OWNER:PRODUCER`. Its semantic obligation is that C records
produced by the selected guarded call have value zero if that call is skipped.
It is not a default initialization rule and does not apply to M records.

The compiler retains the original producer's immutable outcome selector. A
later conditional consumer is wrapped in that saved guard, so it never reads
an absent SSA result. New QEC syntax is unnecessary: this uses existing nested
guards. Nested optional producers, loop-bound records and records escaping a
callee retain their refusal behavior. This path is excluded from native plan
export; existing D5 certificates do not certify the rewrite.

For `gLoop4Step:mxDescending`, the source zero-band precondition and the
existing `g11_mx2`/`g7_rec` proofs supply the source fact. The compiler rewrite
has executable control-flow tests, not a new formal proof. Tests exhaust both
producer-flag and measured-bit outcomes, deliberately fail on an absent record
read, check source flag overwrites, and exercise eight refusal controls. Both
ordinary and overwritten-flag cases also pass public QPPM-to-QEC-to-SysProg
compilation and native VM resource admission with a distance-three test code.

The next Gidney blocker is an incoming record at `gUnloop3Step`'s `cb+rOff`.
The authored precondition places it above the complete local scratch band;
`HoareUnloop3StepCells.layout_of_requires` and `flag_dance` already establish
the separation. It is an arbitrary incoming bit, not another zero-initialized
scratch record. Supporting its transport through the retained gadget interface
still needs compiler work. Suppressing the alias refusal or applying the
zero-on-skip contract to this bit would be incorrect.

**Removed (owner decision, 2026-09-27): no call is inlined.** The
`prepare_qec --inline-gadget NAME` pass described below no longer exists. A
gadget's read of a record no writer in its own unit accounts for, such as
`gUnloop3Step`'s `cb+rOff`, reads the source record register instead
(`compiler/README.md`), with no new source syntax. So does a read that may alias a
newer write, which was the earlier stop at `gLoop1` (owner decision, 2026-09-27):
R1 now compiles Gidney2025 to `.qec`, with 15 register stores and 12 register reads
in 8 gadgets. The system layer has not yet been run on it. The paragraphs below record what the
removed pass did.

The optional `prepare_qec --inline-gadget NAME` source pass provided a
simpler path for consumer calls whose producer is visible in the caller.
It expands only selected calls, retains symbolic loops and remaining calls,
and applies simultaneous scalar substitution with fresh loop/sum binders.
No record-input ABI or QParamQEC primitive is introduced. The source and
canonical generated snapshots stay unchanged; expansion happens in the OCaml
compiler. A source read of `c[50]` after a caller measurement now resolves to
that measurement's actual QEC parity band, not the raw address 50. Nested
wrappers, overwrites and loop consumers pass the public QPPM/QEC/SysProg
pipeline and independent native/literal resource admission outside Audit.

This does not solve the full Gidney case. Expanding its nine selected consumers
exposes `cb + (incoming - cb)` to the caller, but that expression may still
alias `cb + scratch` without the source separation precondition. For example,
at `w3=1`, `ell=2`, `rOff=8`, the two `gUnloop3Step` source indices coincide;
the authored precondition instead requires `rOff >= 17` at those values.
The compiler does not read that precondition as a proved arithmetic fact.
Expansion alone therefore still refuses; no QEC paper artifact or resource result
is substituted. The following optional selection path makes further progress.

`prepare_qec --select-record-writers` resolves a frame correction by checking
the newest possible writer first. Exact natural-number equality, scalar branch
presence and single-loop membership choose the corresponding QEC parity band.
Older candidates are considered only when all newer candidates are absent at
that source index. Each arm retains its own record depth. Existing zero-or-one-trip
loops express these choices without a new QParamQEC primitive or an assumption
about source preconditions. An injective affine footprint is checked over the
actual producer range; this includes `trip-1` when the loop starts at one.

The selection must finish at an established producer, and its candidate count
is capped at 32. Runtime-guarded writes, previous-iteration state, overlapping
loop-write ordering retain their barriers. Parameter
conditions on exported records are instantiated and capture-protected together
with their source indices and target bands. Existing native-plan certificate
export rejects this optional mode; the default path is unchanged.

The earlier distance-25 Gidney retry reached a nested-loop export in the lookup
record footprint, beyond the original scalar-alias refusal. Its index includes
`(2^j-1)*2^(2*w3-j)-j+(k-1)`, with a `k` range depending on `j`.
The optional path now preserves outer producer binders and expands only their
record metadata, in newest-iteration-first order. It accepts a single export per
source register and concrete outer ranges of at most 32 iterations, with at most
32 resulting exports and 256 metadata visits. Multiple body positions require
joint iteration-before-body ordering and still refuse. Quantum loops remain
symbolic. Capture-safe call substitution transports all the producer bounds.

Explicit `--specialize NAME=DECIMAL_NATURAL` settings bind declared globals before
lowering. A VM witness alone is not a source specialization. A matching witness
entry is removed along with the fixed parameter; conflicting witnesses, unknown
or duplicate names, negative values and table bindings refuse. Header bounds,
loop/sum binders and formal shadowing are handled by the same hygienic source
pass. Within the closed program, a formal receiving one identical constant at
every call site is removed together with all its actual arguments. This repeats
through retained wrappers. Different call-site values keep their formal.
Generated interfaces therefore belong to this specialized program, not to an
externally callable library.

The new Gidney attempt fixes `w1=6`, `w3=3`, `w4=5`, `f=33`, `ell=21`, `m=1280`
from the paper's [RSA-2048 Table 5](https://arxiv.org/html/2505.15917v1).
These six bindings are a partial parameter slice, not a complete execution
witness or a full-scale resource result. With selected consumer expansion and
the existing explicit `gLoop4Step:mxDescending` zero-on-skip assumption, lowering
gets beyond the nested lookup and reaches a possible loop-carried overwrite.
The source states a separation between `recBase` and scratch records, but this
arithmetic precondition is not transported as a proved compiler fact. It remains
a refusal; no record is replaced by zero and no full Gidney QEC is claimed.

The native VM's existing bounded exact partition fallback also handles varying
inner-loop lower/upper bounds when the enclosing range has at most 32 iterations.
Each retry restores the partial analysis and retains ownership, range, service
and capacity checks. Larger unsupported shapes still refuse. Independent literal
VM comparisons include empty ranges and wrong releases; empty repeated bodies
may retain a conservative scheduled horizon without a literal operation.

Expansion rejects selected call cycles, unknown names, wrong arities, runtime
record-valued actuals (whose evaluation time substitution could change), and
more than 200,000 visited source nodes. It also refuses to remove either name
in a zero-on-skip contract. Seventy-three independent source traces check
branch outcomes, argument swaps, nested calls, shifts and binder capture.
These are finite executable checks, not new source-refinement proofs.

`Nat_inequality` also adds conservative natural-index separation. It cancels
monus only when non-underflow is proved, otherwise keeps it opaque; uses exact
integer coefficients; and returns failure when its finite search budget is
exhausted. Executable tests check 7,315 accepted inequalities at 36 assignments
each, including underflow and nonlinear expressions. This is not a verified
decision procedure.

## Lifetime calculation

The GE2021 full compilation exposed repeated analysis of shared clocks during
allocation release. A conditional block can start before the first direct
operation in a scope. Using that later operation's timestamp as the common
origin forced an expensive fallback. The revised calculation retains a direct
operation/call as the nonempty-scope witness, then attempts exact rebasing at
the first recursive timestamp. Binder capture or failed decomposition keeps
the original completion calculation.

Normalization now has an optional, locally owned cache for immutable shared
expressions; owners are restored on exceptions. Conservative structural clock
dominance recognizes monotone sums/products and the exact natural maximum
`a+(b-a)`. That optional search has a shared 512-visit limit per comparison;
exhaustion keeps the exact maximum. Identical release endpoints are included
only once. General completion keeps its forward sequence traversal because
serial guarded-clock simplification depends on that order.

R2 lowering and recursive resource probes also use the scoped physical folding
and shared normalization caches. In the fresh full GE run, `cuccaroMAJ`
lowering took 5.015 CPU seconds, its release pass 20.110 seconds, and its horizon
55.796 seconds; the earlier corresponding measurements were roughly 35, 116–130
and 344 seconds. These timings are diagnostics, not resource estimates.

Only R2 completion requests `Gexpr.bound_over ~preserve_invariants:true`.
Expressions independent of the loop binder then retain their exact value and
sharing, including divisions and remainders in inherited clocks. This can
tighten a conservative bound; it is not a byte-preserving claim. The default R1
interval behavior is unchanged. An independent total-natural evaluator checks
128,896 interval cases, including empty ranges, subtraction, zero denominators
and arrays. Native resource runs remain required for emitted schedules.

The saved full-size nested scope completes in 7.344 CPU seconds after this
change; the earlier fallback remained unfinished during a multi-minute replay.
Twenty thousand seven hundred thirty-six literal completion comparisons and
the existing 18,750 release-horizon comparisons pass. These are executable
checks. Whole-program release-horizon scaling and full resource admission
remain separate obligations.

Opt-in profiling uses `FORMALRV_PROFILE=1` and these output paths:

- `FORMALRV_RELEASE_SCOPE_SNAPSHOT`: scope, machine and resolved call spans.
- `FORMALRV_RELEASE_HORIZON_SNAPSHOT`: machine, original horizon and schedule.
- `FORMALRV_CLOCK_MAX_SNAPSHOT`: current pair of clock expressions.
- `FORMALRV_R2_PROBE_SNAPSHOT`: recursive lowering context, QEC body and call tables.
- `FORMALRV_SYSTEM_SCOPE_INPUT`: complete generated system AST before a scope check.
- `FORMALRV_PREPARATION_MISMATCH`: a failed complete preparation-comparison pair.

Snapshots are trusted local OCaml Marshal data, never compiler inputs or
certificates. Replay with `test/release_scope_scaling.exe SNAPSHOT`, or append
`horizon` or `probe` for the corresponding snapshot. Keep them in scratch; do not check them into
paper folders.

The system compiler now diagnoses a missing magic-factory contract before
expanding physical encoders. It does not invent factory width, workspace or
latency. The LP24 extraction machine has no such contract because extraction
does not produce magic states; using that machine for the full arithmetic
therefore requires additional explicit input.

The public CLI also checks the generated extraction-helper contracts before
physical lowering. It derives single-code or mapped-family helper names from
the QEC declarations; the final generated-gadget contract check remains in
place. Five missing-helper controls preserve a previous output and fail before
R2 starts, and a complete mixed-code input compiles. Two existing conditional
record cases also pass through the public commands and native resource VM.
The full GE2021 attempt that first completed physical lowering, preparation
outlining and both scope checks then refused the missing helper contracts after
728.617 seconds. The candidate specification now supplies explicit helper
ceilings. Those ceilings are admission inputs, not measured resource totals.

The rerun completed full physical lowering, outlining and both scope checks,
then timed out in SysProg rendering after 1,201.534 seconds. No full SysProg
was emitted, so the full VM was not run. The subsequent renderer caches required
scalar/table names per immutable expression and applies each use's lexical
scope separately. Full-AST name discovery takes 27.390 CPU seconds in the saved
replay. It preserves first-appearance order and does not add inferred parameters.
A separate bounded printer cache preserves exact precedence and spelling;
800 comparisons with the original printer and 500 cache-turnover controls pass.
These changes do not remove the remaining instruction-text expansion in
`unaryQROMSegCoh`: its full rendering replay times out, while its bounds, span
and export transformation complete separately. The schedule contains 8,314
operations/calls and raw clock ASTs with up to 566,287 expanded nodes. This is
a compiler-size diagnostic, not a runtime or physical-qubit count.

`qec_gadget_probe --render-snapshot SNAPSHOT` replays rendering without emitting
an artifact. `--render-part SNAPSHOT GADGET PART` isolates `totals`, `span`,
`export`, `lines` or raw clock `shape`. Both consume only trusted local snapshots
and are diagnostics, not replacements for the public compilation path.

## Recursive compilation and VM execution

The full GE2021 run exposed an address-dependent recursive clock. Its child
coefficient is two, but maintenance selectors depend on the changing address
and recursion rank. The new structural upper-bound solver bounds those finite
selectors uniformly. Unbounded changing non-rank parameters, table values without
a bound, and nonlinear child costs still refuse. No finite set of probes is
treated as a universal identity.

Recursive frame reservations also needed three corrections in `rules2.ml`:
the depth-zero branch reserves no child frame; self-call syndrome argument
positions are installed before lowering; and recursive syndrome reservations
cover the full record frame, including the source-declared window. Rank-dependent
frame costs use a monotone upper envelope multiplied by a recursion-tree node
bound. These reservations can be larger than an exact layout. They preserve
disjoint virtual identities and do not represent simultaneous physical residency.
Singleton branches in a recursive gadget may retain allocations until the known
parent scope end. Other repeated loops retain their own lifetime calculation.
The runtime recurrence includes the emitted release horizon.
Its endpoint form bounds each release separately, then combines the constant
terms and child coefficients componentwise. It avoids constructing one large
maximum of inherited clocks. Exact endpoint arithmetic and finite bound checks
remain necessary; this is a conservative upper bound, not an identity claim.

These changes affect SysProg generation only. They do not change the QEC grammar,
AST, or R1 call-summary format. The earlier opt-in source-record lowering remains
a separate R1 change. None of this extends the existing Lean certificates.

The native and literal VMs now execute retained self recursion when one fixed
scalar argument strictly decreases along the entire active call chain. The native
evaluator requires a concrete native-range natural rank. Switching decreasing
coordinates, mutual recursion, and more than 256 active calls refuse; ordinary
instruction/summary limits remain in effect. Native loop admission first evaluates
constant selectors exactly, before using an optional-region interval bound.

Executable checks include 17,587 independent recurrence/bound comparisons and
full PPM → QEC → SysProg tests for both changing selectors and recursive
measurements. Both VMs admit the generated fixtures, including physical and
record-frame checks in the literal VM; mutations removing rank decrease refuse.
The 903-test VM checkpoint predates the additional measured-recursion test and
the final compiler frame changes. It is not a full-paper validation or a proof.

## Enclosing allocations and shared expressions

Source loops now keep maintenance of enclosing encoded ancillas at their
original physical addresses. Capture-free internal markers distinguish those
borrowed addresses from the loop's fresh scratch frame, then disappear before
emission. Both interval endpoints, workspace, consumed sites and extraction-call
arguments participate in relocation. Explicit use or consumption of an enclosing
port still requires a supported ownership interface; it is not enabled by this
maintenance change. No QEC constructor or source instruction was added.

Compiler-built source loops retain transient timing metadata through address and
time relocation. The metadata records the actual local body finish, including
binder-dependent work, separately from the longest iteration's reserved period.
An existing changing-width-loop regression caught an initial conflation of these
two values; that was corrected. Parsed/public schedules without this metadata
still use structural completion analysis. Metadata is neither serialized nor a
VM certificate.

The lifetime calculation owns its expression caches for one pass. Identical
recursive release endpoints are deduplicated before closing enclosing loops.
System scope checking caches each immutable expression's required scalar names,
then checks containment at every use, including dormant branches. A successful
check in one gadget cannot admit an escaped name in another.
Its identity cache hashes both expression children separately, preventing a
common left clock prefix from placing every distinct right offset in one bucket.
The regression includes 20,000 offsets and still rejects the same expressions
where their required scalar is absent.
Cache ownership ends at each gadget boundary. Keeping earlier gadgets' nearly
identical clock keys caused severe lookup costs in later definitions. The saved
complete GE2021 system AST (35 source gadgets plus two extraction helpers)
passes this scope check in 68.031 CPU seconds / 72.113 wall seconds. This checks
scope and call arity, not resources or quantum semantics.

Preparation sharing retains complete-region comparison. Coordinate inference
removes a whole local term without rebuilding an unrelated shared prefix; its
fallback counts additive multiplicities instead of expanding shared expressions
into lists. Repeated terms are reconstructed with shared additions. The exact
natural-index equivalence checker has a scoped canonicalization cache; its
arithmetic rules are unchanged. Preparation mutations, total-natural coordinate
checks, deep shared-expression cases and 10,000 cached/fresh equality comparisons
exercise these paths. A read-only diagnostic of the actual distance-27
`powerProduct` now completes instruction lowering, lifetime placement, preparation
sharing and scope checks in about 38 seconds. It is a gadget diagnostic, not a
full-program resource result.

The native VM can exactly partition a nonlinear loop-index multiplication when
the selected interval contains at most 32 iterations. It rechecks the resulting
regions with all ordinary ownership and resource checks. Failed attempts roll
back their inferred declarations and action lists, while still consuming the
structural work budget. Larger unsupported nonlinear regions remain explicit
refusals. Tests compare literal VM results and reject reused identities and
incorrect releases; this is not a general nonlinear analyzer.

The complete 906-method root VM checkpoint passes after the recursive execution
and bounded partition changes. Later compiler changes have separate complete
compiler runs and focused public PPM-to-VM regressions. See the dated compilation
report for the final checkpoint and full-program outcome. None of these
executable checks extends the existing Lean compiler certificates.

## Optional expression sharing in SysProg text

`qec_sys --compact-expressions` shares repeated numeric expressions through the
existing `for E <= rv_textN < E+1 every 0 ns:` construct. Over natural indices,
this executes the body exactly once with `rv_textN = E` and no time shift.
The pass preserves physical instructions and resource contracts.
It does not add a source or QParamQEC primitive. The ordinary compiler path is
unchanged unless this flag is supplied.

The pass first interns identical expression syntax, including expressions built
independently by different lowering paths. It then shares outer expressions
before visiting child regions. This avoids repeatedly analyzing and printing the
same inherited clock in thousands of extraction loops. No arithmetic identity is
introduced by interning.

Within a region, candidate sizes are recomputed in dependency order after
accounting for already shared children. Ranking only original expanded sizes
spent the binding budget on overlapping outer clocks while reprinting their
large inner terms. The optional pass uses a 64-node minimum residual size and
at most 4,096 bindings per region. If the complete dependency walk exceeds that
budget, it raises the size threshold and considers the entire region again.
Truncating the walk starved later call arguments after selecting earlier small
details; the adaptive rule has a separate late-expression execution regression.
These are serialization heuristics, not
changes to the represented arithmetic or physical resource counts. A bounded
eight-binding regression checks a twenty-level repeated expression.

The renderer also releases folding, normalization and printing caches at each
gadget boundary and before the program body. Retaining physically distinct but
similar clocks from earlier gadgets caused long lookup chains. Each region
uses the same arithmetic and precedence rules; nested cache ownership restores
the surrounding settings on normal return and on exceptions.

Large gadget reservation spans may also become an extra ordinary scalar formal.
Every call supplies the original span expression with the original arguments
substituted, allowing the caller to share its repeated subexpressions. The VM
still checks the gadget body against the resulting duration. Extraction ABIs
and relative-coordinate preparation helpers are excluded. A callee-global name
shadowed by any caller formal prevents this transformation; so does a span
depending on a hidden frame formal that the text exporter relocates later.
These restrictions retain the original header when moving its evaluation would
change its environment. No new expression-binding or duration syntax is used.

Definitions are ordered by expression dependency, use fresh scalar names and
stay in the region where their expression is evaluated. A definition may also
replace uses in nested bodies: scope admission first excludes scalar shadowing,
so these occurrences have the same free-variable meanings. Expressions used only
inside a child body are not hoisted into its parent. Empty loops and skipped
guards therefore do not acquire eager body reads. Preparation helpers that use
the relative-coordinate printer are excluded. Structural scope admission runs
before and after the transformation.

The native VM recognizes an exactly singleton zero-period range by affine
endpoint subtraction, including bounds depending on an enclosing loop. It
interprets its body in the same allocation frame, extending only the scalar
environment. It neither inserts a resource envelope nor switches off flat
lifetime checks. Other loop ranges retain the ordinary loop rules. A related
arithmetic fix removes symbolic zero coefficients when multiplying by zero.
Constant singleton endpoints use exact integer subtraction even beyond the
native integer range; physical resource quantities retain their ordinary limits.
Refusal messages are limited to a short UTF-8-safe excerpt so a large generated
expression cannot fill an audit report with diagnostic text.
The native parser originally exposed the missing table evaluator with an
explicit `UNSUPPORTED_TABLE` refusal. The follow-up implements the existing
indexed-table and `tablemax` expressions with a separate `--inputs` file, without
changing QParamQEC or editing generated stages. Scalar bindings use `n=3` and
finite table bindings use `T=[2,7,3]`. Scalar inputs must complete exactly the
declared witness and cannot override an in-file value. Missing or insufficient
tables refuse; no entries are guessed or defaulted to zero. Empty maxima retain
their defined zero result. Exact affine table segments and bounded single-index
partitioning preserve ordinary VM admission checks. The launcher streams hashes
of the source, executable and external inputs and rejects concurrent changes.
See [the VM input contract](../../ftq_vm/SYMBOLIC_OCAML.md#separate-execution-inputs).

The final public GE2021 compilation emits a 681,075,103-byte review artifact in
1,739.144 seconds. Its actual native VM run now reaches `WITNESS`, listing the
missing scalar inputs. This replaces the former parser/table implementation
blocker; it does not supply the missing paper execution inputs or establish a
resource result. The separate partial capacity witness supplies only eight of
the thirty scalar parameters and does not define the execution tables.

Independent literal AST traces check numeric instruction fields, order and time,
including loop-dependent expressions, guarded paths and empty loops. Native and
literal VM comparisons exercise affine singleton bounds, resource totals and
allocation mutation controls. A public PPM-to-QEC-to-SysProg test exercises a
gadget with an actually shared header span, compares both VM resource results,
and requires both VMs to reject a shortened reservation. Independent call traces
also compare nested execution and reservation duration, with capture controls.
These are executable tests, not a formal compiler
proof or a full-paper resource result. Actual GE2021 attempts and regression
checkpoints are recorded in the audit continuation report.
