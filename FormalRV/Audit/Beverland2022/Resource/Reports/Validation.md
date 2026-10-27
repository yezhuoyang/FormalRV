# Validation status — 2026-10-26

## Completion percentage

**Full-stack implementation milestone completion: 62.5% (5 of 8 complete), as of
26 October 2026; change since the previous report: +12.5 percentage points (milestone 6).**
The same eight milestones apply to Pinnacle and Beverland2022. Each completed milestone contributes
12.5 percentage points; partial and open milestones contribute zero.

This measures delivery milestones, not engineering effort, time remaining,
formal-proof coverage or confidence. The first three milestones cover the
current authored implementation and diagnostic compiler stages. They do not
establish complete paper fidelity, which is required by milestones 4 and 5.
Component VM results and equation replay do not close whole-paper milestones.

| Milestone | Status | Evidence or remaining work |
|---|---|---|
| 1. Current parameterized audit source accepted with imports resolved | Complete | Parameterized implementation candidate accepted; equivalence to the unavailable original Rust/QIR trace is not established. |
| 2. Whole authored source compiled reproducibly to logical QPPM | Complete | Complete authored source generated reproducibly; current PSSPC QPPM is 1,769,793 bytes. |
| 3. Whole logical stage compiled to matching code-family QEC with parser readback | Complete | Complete distance-13 surface-code QEC: 8,286,107 bytes; parser readback passed before installation. |
| 4. Paper-specific transformations, protocols and architecture implemented | Partial; no completion credit | Partial. By user decision of 20 October 2026 the 73 loop-parametric Clifford quarter sites in 13 bodies stay as resource-charged capsules, reported as an over-count against the paper's free Cliffords, not eliminated. Open: two-tile packing, the fast-block measurement-ancilla region and extraction schedule, and k=2 preparation/readout preserving the spectator logical. |
| 5. Concrete target-point inputs and source/layout obligations admitted | Open | Open: cm, nA, ehL and ten machine services are now chosen by us (user decision of 19 October 2026; `Inputs/Assumed`), which is a reported gap, not the paper's values; seven rich-predicate projection gaps and 144 layout obligations remain. |
| 6. Complete paper System schedule generated and admitted | Complete | Admitted at the assumed point, not for every parameter value. The strict System compile (no report-only mode) with `point-checks` (user decision of 26 October 2026) writes the installed listing byte for byte (md5 9eab67df) and exits 0: C5 4,699 separations proved, 20 of them at the point only; C6 trips 0 not proved; C6 spans 52,802 ends proved, 424 of them at the point only, 0 not proved ([SystemAdmission.log](SystemAdmission.log)). Caveats: the point is ours, not the paper's, and the listing's layout side conditions are open (milestone 5). |
| 7. Independent resource VM validates the full-paper listing | Complete | The whole-program listing at the assumed point (`Beverland2022.sysprog`, md5 9eab67df) is RESOURCE_VALIDATED by the VM (`d43525ef`) in strict `--require-specs` mode: D_sys 1,013,392,518,762,011,170 ns (32.1 years), peak 2,864,563 qubits of 8,720,000 (`Reports/HierarchicalRuntime/Beverland2022.system.json`). Caveats: the point is ours (milestone 5), the listing is admitted at that point only (milestone 6), and its classical-memory figures are hulled upper bounds (owner decision of 21 October; the verdict does not depend on them). |
| 8. Published resource point reproduced or discrepancy reconciled from the admitted full program | Open | Open: no admitted full-program result to compare with the published target point. |

Every subsequent progress report should state the current percentage, completed
milestone count, change since the previous report and next open milestone.
Keep the denominator fixed; explain any agreed scope change before rescoring.
A passing component or an optimization within an open milestone can advance
the audit while leaving this coarse percentage unchanged.

## What the current result establishes about the language

| Requirement | Evidence and remaining boundary |
|---|---|
| Parameterized algorithm and surface-code lowering | The complete authored source compiles through the logical and matching-family QEC stages using existing syntax. It is not the unavailable original Rust/QIR trace. |
| PSSPC implementation | The actual expanded source completes allocation and frame transformation. Final assembly has not emitted an expanded stage, so complete Clifford elimination and two-tile packing are not established. |
| Contracts across stages | Readable requirements are carried; seven rich-predicate projection gaps remain. The complete source contract has not been transported. |
| Whole machine and numerical target | The paper's algorithm inputs and machine-service settings remain unpublished; our chosen values (`Inputs/Assumed`) let the System stage run at an assumed point, which is not the paper's. A complete System/VM result cannot be inferred from the published resource totals. |

One syntax addition has been required: the System language's negated guard `when ¬c[..]:` for the PSSPC rotation's outcome-0 branch (user decision of 19 October 2026, `bce51196`). The assembly
timeout is a compiler scalability problem, not a completed test of the
paper's entire architecture. Milestone 4 remains open before the missing
inputs and contract obligations of milestone 5 can be fully admitted.

## Detailed evidence

### Latest expanded-source run: final assembly reaches the one-hour cap (19 October 2026)

`BeverlandLongCanon` completes the full outlined PSSPC transformation, including
the depth-10 frame pass in **181.844 CPU seconds**, but the mandatory final
`Progc.assemble` does not finish. The fixed 3,600-second wall cap is reached at
**3,600.2759985 seconds**: compiler CPU **3,506.703125 seconds**, normalizer CPU
**58.234375 seconds**, peak combined sampled working set **3,237,249,024 bytes**.
The 4-GiB combined compiler/service memory limit is not reached. The supervisor
stops only the owned compiler and direct normalizer child; both are gone.
Monitor verdict 124/native exit -1 is a wall-cap outcome, not a natural compiler
refusal, user stop or assistant-directed early stop.

No expanded QPPM or report JSON is emitted, so final parser readback and any
new expanded-source QEC/System/VM result are absent. Installed default stages
are unchanged. This longer bounded attempt uses the same executable and
normalizer as `BeverlandFinalCanon`, with compatible compiler revision
**`fcbb931e`**; host launch **`abb7a18e`** is not a claim that this older binary
was built from that later tree. The executable SHA256 remains
`1ac3460ceb3228c674cf6c9328a3e054b0242a16e6e25cb827aa97d4ab3655c9`.

The [PSSPC guide](../Inputs/PSSPC/README.md#latest-expanded-source-terminal-run-19-october-2026)
records the exact command, input and normalizer hashes. Scratch
`BeverlandLongCanon.monitor.json`, `.stdout.log` and `.trace.log` retain the
terminal evidence. The parallel frozen Pinnacle production run and
documentation/read-only work are disclosed; no OCaml rebuild, test or pending
assembler patch was applied. These timings are diagnostic, not a controlled
performance comparison. Completion remains **37.5% (3/8), change 0 percentage points**.

### Prepared assembler follow-up (19 October 2026)

The [existing assembler proposal](../Inputs/PSSPC/README.md#proposed-final-assembly-follow-up-not-implemented)
now has an exact local patch against the recorded `progc.ml` revision. It
reuses final-memo counts for unit/specification emission and adds existing
phase profiling. Independent read-only review finds no correctness blocker,
but retaining count trees longer could affect memory. The claimed production
file remains unchanged: the patch is unapplied, unbuilt and untested while
shared-file coordination is pending. No new compiler result follows from this
preparation. Completion remains **37.5% (3/8), change 0 percentage points**.

### Public implementation follow-up (19 October 2026)

Microsoft's [Calculating resource estimates for cryptanalysis](https://quantum.microsoft.com/en-us/insights/blogs/calculating-resource-estimates-for-cryptanalysis)
describes an RSA implementation compiled from Rust to LLVM/QIR. It supplies the
RSA challenge input, generator 7 and both arithmetic window lengths 5, already
consistent with the known window choices. Its displayed bitcode URL
`https://aka.ms/RE/some-nice-uri` redirects to Bing when checked on
19 October 2026 at 07:05:30 UTC; no bitcode or source revision was recovered.
The article gives no original `cm`, `nA` or `ehL` values. Its resource points
differ from the selected point, and identity with the 2022 implementation is
not established. This evidence does not supply the missing trace, defaults or
machine services; no artifact or numerical claim changes.
Completion remains **37.5% (3/8), change 0 percentage points**.

The historical sample is also pinned to Microsoft's
[11 November 2022 commit `f7d76cc`](https://github.com/microsoft/Quantum/tree/f7d76cc28219b577404437b993a8fdfdc0dad33e/samples/azure-quantum/resource-estimation).
Its [factoring notebook](https://github.com/microsoft/Quantum/blob/f7d76cc28219b577404437b993a8fdfdc0dad33e/samples/azure-quantum/resource-estimation/estimation-factoring.ipynb)
inserts precomputed counts through `__quantum__qis__applyunimplemented__body`:
12,581 qubits, 3,731,607,428 CCZs and 1,078,154,040 measurements. It is not the
generating circuit. Complete repository-tree responses for
[11 November](https://api.github.com/repos/microsoft/Quantum/git/trees/f7d76cc28219b577404437b993a8fdfdc0dad33e?recursive=1)
and [10 December 2022](https://api.github.com/repos/microsoft/Quantum/git/trees/1cb6e1ba6d3b1e865ba7fafe9551275f1b106959?recursive=1)
each contain 894 entries, with `truncated=false`, and no `.rs`, `.bc`, `.ll`
or `Cargo.toml` paths. The adjacent QIR notebook builds a two-qubit controlled-S
example; the CLI factoring source uses Q#, a 31-bit input and generator 11.
Neither supplies the selected RSA-2048 implementation.
[Application-samples PR #743](https://github.com/microsoft/Quantum/pull/743)
adds no external artifact link in its description or discussion. This bounded
historical search recovers no original trace, `cm`, `nA`, `ehL` or machine-service
bindings; it does not establish that no public artifact exists elsewhere.

### Bounded QROM source expansion (18 October 2026)

**Current boundary:** the expanded source completes allocation and the PSSPC
transformation. Final ordinary resource/specification assembly has not yet
emitted an expanded stage. The installed default QPPM/QEC artifacts remain
the complete-source evidence; interrupted runs below are diagnostic only.

The new opt-in entry route reuses `Map_inline` and the ordinary P3–P6 compiler.
Existing source equalities fix `wExp=wMul=5`; no missing algorithm or machine
value is supplied. Generic declarations/specifications remain unchanged.
Focused source-event, scope, recursive-rank and private-record allocation tests
pass. The installed default PSSPC stage regenerates byte-for-byte, retaining
MD5 `c66ca6e4ce9baa494e80b86624514974` and 1,769,793 bytes.

The first actual-source expansion completes with **4,102 inlined calls,
57,364 visited nodes and 4,094 pruned closed guards**, including two depth-10
lookup trees. Lowering/assembly then reaches approximately **12.88 GB working
memory** and is deliberately stopped before producing an expanded QPPM or
report JSON. This attempt establishes a compiler scaling limitation; it supplies
no new residual-quarter count, QEC stage or resource result. The retained
scratch log is `compiler/_scratch/audit-continuation-20261017/BeverlandExpanded.log`.
A bounded follow-up substitutes only recursive depths already proved to be
closed natural literals, but still exceeds 4 GiB. Shared compiler phase
markers then identify P6 allocation: P3/P4/P5 finish in
0.016/0.031/0.000 CPU seconds before P6 exceeds the same cap. That phase run
lasts 12.4210104 wall seconds; peak sampled working memory is 4,323,418,112
bytes, and no output is produced. The zero-allocation branch cursor proposal
is recorded in the PSSPC input guide and was subsequently authorized by the
user. The allocator now reuses the nonempty arm's cursor when the other input
template is exactly empty, preserving both emitted branches and all nonempty
joins. Existing pipeline/allocation tests and the new 64-conditional source
regression pass. Post-fix default PSSPC exact regeneration also passes; the
installed generated stage is unchanged.

The post-fix actual-source run still stops in P6 at the 4 GiB cap:
11.4959601 wall seconds, 10.5625 last sampled CPU seconds and
4,297,428,992 bytes peak sampled working memory. The monitor returns 124;
the terminated native process reports -1. Its binary SHA256 is
`f22a29b0152494012c941d6021d336c79c889d463bf1dae3894b44359d86b887`.
The receipt prefix is `BeverlandExpandedAllocator` under the same scratch
directory. Expansion counts are unchanged, and no expanded QPPM, report JSON
or QEC is produced. The exact-empty-arm fix removes one source of symbolic
cursor duplication; it does not resolve the remaining allocation growth.

The next implementation outlines one depth-10 QROM helper through the same
`Map_inline` traversal. Both entry sites reuse that helper. It retains the
original formals, widths and complete specification, strengthened by `d=10`;
only the recursion rank is specialized inside its body. Entry-only equalities
do not leak into that contract. Missing/ambiguous specifications refuse.
Focused helper-reuse, event, allocation and scope tests pass, and the default
PSSPC stage again regenerates exactly.

This actual-source run expands **2,055 calls / 28,715 nodes**, pruning 2,047
closed guards. Compiling the helper alone still exceeds the 4 GiB cap in P6:
**11.5899307 wall seconds**, 10.3125 sampled CPU seconds and **4,379,414,528
bytes** peak sampled working memory (monitor 124, native -1). Its binary SHA256
is `3216758dc170cbc5a5989515fc3e857f6223b0ed394e87ea0e2cb25e89becf3c`;
the scratch receipt prefix is `BeverlandOutlined`. There is no expanded QPPM,
report JSON or QEC. This isolates the scaling problem within one lookup tree,
before compiling the entry or assembling PSSPC.

The shared `Prog.fold_e` now reuses an unchanged immutable Add/Sub/Mul node
when both folded children are unchanged. It keeps all original folding rules
and spelling, and adds no cache. Exact AST/text and actual capsule-prefix
sharing controls pass, as do the existing pipeline, loop-allocation and SSA
checks. Default PSSPC exact regeneration remains unchanged.

The same full-source retry now **completes both helper and entry P6 allocation**.
The depth-10 helper takes **3.516 CPU seconds** and allocates 6,685,483 words.
The run then reaches the 120-second cap inside intermediate specification/
resource assembly: **120.1528459 wall seconds**, 117.3125 sampled CPU seconds,
**663,908,352 bytes** peak sampled working memory, monitor124/native-1. No
expanded output is produced. Binary SHA256 is
`38a9a8dde6316ae8e4ae28cf2f01a31169f8e9426a8eca1eaf77561cc19ad0a2`;
receipts use `BeverlandNodeReuse`. The former P6 memory failure is resolved
for this run; output assembly is the next measured bottleneck.

The optional expanded route now passes the existing `qppm_file` representation
directly into PSSPC. It preserves canonical metadata and requirements, adds only
the outlined-helper requirement rows parsed with the original define environment,
and retains final ordinary assembly/readback. A manageable fixture compares
ordinary serialization against this handoff, including empty conditionals and
embedded call sequences; the default stage still regenerates exactly. Retained
affine placements use the existing shift extractor and supported offset-plus-index
spelling; no new syntax or shared printer change is introduced.

The full-source `BeverlandDirectAst` retry completes helper P6 in **3.062 CPU
seconds**, then exceeds 4 GiB inside PSSPC before final assembly:
**19.9805087 wall seconds**, 18.25 sampled CPU seconds, **4,341,993,472 bytes**,
monitor124/native-1. Binary SHA256 is
`6b0f0f3d1f3b2d3074a8a2d104e425935b285a170b44f8740f245deadf29eedd`.
No expanded QPPM or result JSON is produced. This receipt precedes the
delegation traversal improvement below.

The CCZ and T delegation walkers now normalize each instruction sequence once,
then reuse its remaining suffix. Nested bodies, including negative conditions,
still receive their own normalization. Exact capsule recognition, private-record
checks and instruction order remain unchanged. The focused source/serialization
suite passes in **3.215 seconds**; the existing coherent/negative PSSPC suite
passes **51,798 checks** in **8.669 seconds**. Default exact regeneration passes
in **2.537 seconds**, preserving the installed 1,769,793-byte stage and its
73-quarter declaration inventory.

The final bounded full-source retry, `BeverlandSpine`, completes helper P6
in **2.891 CPU seconds**, CCZ delegation in **52.234 CPU seconds** and T
delegation in **0.047 CPU seconds**. It then reaches the 4 GiB cap inside
`PSSPC.frame.unaryQROMSegCohOutlined10_0`: **84.7210296 wall seconds**,
83.25 sampled CPU seconds and **4,380,270,592 bytes** peak sampled working
memory, monitor124/native-1. The configured limits are 4,294,967,296 bytes and
600 wall seconds; sampled memory can exceed the threshold before termination.
Binary SHA256 is
`f200415037e679241d53235a1690b180aaf1cfa72e769c04d4a228e95e43472b`.
The run uses the ordinary `prepare_beverland_psspc.exe` entry point with
`FormalRV/Audit/Beverland2022/Beverland2022.prog --scoped-synthesis --external-ccz
--materialize-boundaries --expand-qrom`, `FORMALRV_PROFILE=1`, and scratch
`--report`/`-o` destinations named `BeverlandSpine.json`/`BeverlandSpine.qppm`.
The monitor JSON and phase logs remain under
`compiler/_scratch/audit-continuation-20261017/BeverlandSpine.*`.
No expanded QPPM or result JSON is emitted. The measured frontier at that checkpoint is
the outlined helper's Clifford-frame pass; final assembly, expanded-stage
readback and downstream compilation have not run.

The next narrow change applies sequence reuse to `Pbc_frame` itself and its
quarter inventory: normalize at a sequence/scope entry and reuse recognized
suffixes. Nested bodies, including negative conditions, still normalize;
record-observer checks, outside liveness evidence and all recognizers remain.
The existing PSSPC suite passes **51,815 checks** in **8.538 seconds**, including
association/scope and repeated opaque-boundary cases. Source tests pass in
3.469 seconds and default exact regeneration in 2.552 seconds.

The full-source `BeverlandFrameSpine` run then **completes the outlined helper's
frame pass** in **195.953 CPU seconds**, and completes the entire PSSPC
transformation, including synthesis delegation. Its CCZ/T delegation takes
53.391/0.032 CPU seconds. Mandatory final `Progc.assemble` subsequently reaches
the configured **600-second wall limit**: **600.2827342 wall seconds**,
591.828125 sampled CPU seconds, **2,499,260,416 bytes** peak sampled memory,
monitor124/native-1. The 4 GiB memory limit is not reached. The executable
SHA256 is `ae405b50dec75def171a35ffdac2b19602ae49e833c268705855e84ed4c1ed56`.
Arguments and profiling are the same as `BeverlandSpine`, with receipt and
output prefix `BeverlandFrameSpine`. No QPPM or result JSON is emitted.
This clears the observed frame memory failure; final output assembly and
readback remain unresolved for this expanded route.

The existing verified normalization path is now available through the adapter's
standard `--canon` option. It calls `Canon_emit.enable`; `Progc.simplified`
already applies that hook to generated body expressions, and derived columns
and widths use the same hook. It affects the initial source compilation as
well as final emission, so syntactic recognizer eligibility can change. It
does not add language syntax, substitute missing inputs or replace assembly.
Default normalization stays off, and `canonical_expression_spelling` records
the selected mode in the report.

The default exact check and an actual-source unexpanded canonical smoke both
pass (7.5180814 and 7.6538673 wall seconds, run concurrently). Canonical output
passes ordinary readback: **1,664,210 bytes**, MD5
`93e0f3e6f93b32a390756a15ac5bb2ff`, SHA256
`4dcb0f5ccfb9292da1abdcb7a80103e4a65a336b2993880138ff4da21fb082d3`.
Its residual declaration inventory remains 73 quarter sites. Scratch receipts
use `BeverlandCanonDefaultCheck` and `BeverlandCanonSmoke`; no installed stage
is replaced. The existing normalizer executable SHA256 is
`04ac9e446e1a807da36ba76f475dee49ef7dd247e8f3da66ace0c83218aaff99`.

The first expanded canonical run, `BeverlandFrameCanon`, completes the frame
pass in **303.688 CPU seconds** and finishes the transformation. Final assembly
then reaches the **600-second wall limit**: **600.3765595 wall seconds**,
588.1875 compiler CPU seconds plus 4.828125 normalizer CPU seconds, and
**918,032,384 bytes** peak combined sampled working memory. The compiler and
its direct normalizer child are both included in the 4 GiB limit and stopped;
monitor124/native-1. No expanded QPPM or result JSON is emitted. Binary SHA256
is `3699c66c0241b0598214e7803a2a9a00ef1a9f34a996d912880b387415035cad`.
Its arguments add `--canon` to the preceding expanded command, with the
`BeverlandFrameCanon` scratch prefix. This executable contains an intermediate
shared `Nat_inequality` revision, so this is diagnostic evidence, not a
final-source reproduction. The timing difference cannot be attributed to the
normalizer alone. The monitor receipt records this integration boundary.

The historical 1,200-second expanded canonical attempt uses the settled compiler sources later
committed at **`fcbb931e`**. Its default exact-regeneration check passes in
**2.4413664 seconds**, preserving the installed stage. The actual expanded run
then completes the outlined frame pass in **191.484 CPU seconds**
(74,879,414,831 allocated words), CCZ/T delegation in 55.703/0.047 CPU seconds,
and the full PSSPC transformation. Mandatory final assembly reaches the
**1,200-second wall limit**: **1,200.6664879 wall seconds**, 1,170.1875 compiler
CPU seconds plus 16.921875 normalizer CPU seconds, and **1,397,616,640 bytes**
peak combined sampled memory. Monitor124/native-1; the 4 GiB limit is not hit.
Both processes exit, and no expanded QPPM or result JSON exists. No parser
readback or downstream expanded-source QEC result follows.

The binary SHA256 is
`1ac3460ceb3228c674cf6c9328a3e054b0242a16e6e25cb827aa97d4ab3655c9`.
Arguments match the preceding canonical run, using the `BeverlandFinalCanon`
scratch prefix. Its monitor receipt retains the launch hashes and verifies
all seven recorded source files against `fcbb931e`: five match checkout-filter
bytes and two match the raw LF Git blobs. This is a reproducible committed
compiler checkpoint; the later Pinnacle-only search-policy change was not
in that executable. The final exact-check receipts use
`BeverlandFinalCanonDefaultCheck`. The later unchanged-binary one-hour attempt
is recorded above; it also stops during final assembly. The
[assembly follow-up](../Inputs/PSSPC/README.md#proposed-final-assembly-follow-up-not-implemented)
specifies profiling and count reuse in the existing assembler; that shared
file's ownership requires coordination before implementation.

Completion remains **37.5% (3/8), change 0 percentage points**. Complete PSSPC
elimination and two-tile packing remain open; default artifacts remain the
installed implementation evidence below.


The latest installed complete-source stage removes a redundant CX in `unaryQROMSegCoh`
after its target is measured in X and corrected to `|+>`. The returned outcome
and complete guarded correction are retained. The shared pass uses its existing
generated-CX recognizer and qubit-separation machinery; it rejects observable
or aliased private records, selected factors and unresolved aliases. The new
rule does not run inside loops because cross-trip private-record liveness is
not established. Coherent spectator/output comparisons and refusal controls
pass in the existing harness (51,738 checks total).

The complete source now produces a 1,769,793-byte QPPM stage with exact
regeneration. Residual quarter sites fall from 76 to 73, all three removed from
the actual QROM helper (21 to 18). Thirteen bodies still contain quarters, so
this is progress within milestone 4; overall completion remains **37.5% (3/8)**,
a change of **0 percentage points**. Complete PSSPC elimination and packing
remain the next open implementation milestone.

The installed QEC adds the existing `--opt fuse-cx`, `--opt fuse-cz` and
`--opt fuse-h` passes to `--opt reset-read --opt fuse-hcxh`. Recognized CNOT, CZ
and Hadamard quarter sequences use the existing lattice-surgery protocols.
The complete PSSPC source compiles and passes parser readback in
**8.432026 seconds**, emitting **8,286,107 bytes**. The raw pass
counters are CX24/CZ6/H4/reset6, including allocation retries; these are not
distinct executed gates. Three actual reset applications have all three
separation conditions proved and preserve the source outcome for later feedback.

The authored source is unchanged. An optional split of the final correction
would expose a fourth reset-read opportunity, but the existing post-lowering
admission check does not receive the QROM branch fact `d != 0`. Its refusal
was retained as a diagnostic; the installed transformation preserves the
original combined correction frame and the backend/checker is unchanged.
No new assumption was added to force admission. The 73 residual quarter sites remain in QPPM, and
126 layout obligations remain in QEC. This advances physical protocol selection,
not the paper's complete PSSPC packing. The missing machine services, including
`react`, still prevent a full System/VM result. The preceding 8,552,775-byte
Pauli-recovery stage's direct System attempt exited 1 in 1.8650253 seconds at that
missing input, before scheduling or point admission, with no System artifact.
That unchanged machine preflight was not rerun for the current fused stage.
The exact invocations, compiler fingerprints and stage hashes are retained in
[DirectCompiler.log](DirectCompiler.log). File-size reduction is not a physical
resource-cost result.

The historical preceding fused QEC was 8,290,931 bytes, generated in 8.1014996
seconds and byte-identical to its initial scratch result. That checkpoint kept
76 quarters and reported raw CX26/CZ6/H4/reset6 selection events.
The historical Pauli-recovery QEC run took 11.6413328 seconds and emitted
8,552,775 bytes using only reset-read and fuse-hcxh. The first reset-read run took 7.9912905 seconds and emitted
8,552,894 bytes before this Pauli simplification.
The historical preceding complete-source run repeats `prepare_qec --opt fuse-hcxh` with compiler
commit `53467af1` on the installed PSSPC QPPM and the existing
`--code surface --distance 13 --requires --entry-contract` flags. It exits 0
after parser readback in 8.98 seconds, reports two CZ fusions and
emits 11,494,861 bytes to session scratch. No source, compiler code or installed
stage was changed by this run. The QPPM remains 1,772,707 bytes with MD5
`f1a24f2222a7a5685a1db503fc272824`, and its 76 residual data-quarter sites remain.
This is a QEC optimization, not complete PSSPC packing or a System/VM result.
The missing `react` input remains unresolved; System lowering was not repeated.

The existing OCaml compiler successfully compiled the complete authored
Beverland source to logical QPPM and ordinary distance-13 surface-code QEC.
Fresh canonical QEC is byte-identical to the installed root stage. Direct
`qec_sys_staged` compilation of the fresh entry-contract QEC then refused the
missing machine input `react` at preflight, before scheduling or point admission.
The coupled `main.exe qec` frontend, run on fresh QPPM, reached the same refusal.
[DirectCompiler.log](DirectCompiler.log) records this run; no paper-specific
adapter, new language syntax or guessed input was needed for source-to-QEC
compilation.

The target remains the gate-based nanosecond, physical-error `10^-4` RSA-2048
point of [2211.07629v1, Appendix F](https://arxiv.org/html/2211.07629v1). Ordinary
compilation does not establish the paper's PSSPC packing or a resource-VM verdict.
The separate four-T CCZ and scoped-rotation transformation transports frames
through known CCZ calls. Earlier strict quarter-count reduction brought the
complete source from 84 to 76 residual sites. Corrected-X CX elimination now
reduces that inventory to 73 while preserving the measurement and correction.
Full-source and QEC generation pass.
This is a remaining
paper-fidelity optimization gap, not an inability of the standard
compiler to compile the source. Further whole-algorithm proof work is deferred;
the joint Lean receipt below remains the previous proof checkpoint.

| Check | Result and scope |
|---|---|
| Current complete PSSPC QPPM with reset-read, fuse-hcxh, fuse-cx, fuse-cz and fuse-h | Exit 0, parser readback, 8.432026 seconds; installed QEC is 8,286,107 bytes. Raw CX24/CZ6/H4/reset6 selection events include retries; three reset applications have proved separation. There are 48 source gadgets after entry wrapping, 43 carrying requirements, 33 readable entry clauses and 126 open layout obligations. Byte reduction is not a resource-cost result; exact invocation and fingerprints are in `DirectCompiler.log` |
| Recorded direct-pipeline `progc` checkpoint | Complete source generated 167,627 bytes / 2,121 lines, exit 0; source remains parametric. Earlier root-stage `--check` was line-identical |
| Recorded direct-pipeline `prepare_qec --code surface --distance 13 --requires` checkpoint | Generated 1,610,481 bytes, exit 0; fresh output byte-identical to the shared-reader joined canonical root QEC |
| Recorded direct QEC `--entry-contract` checkpoint | Generated 1,621,638 bytes, exit 0; 42 original source gadgets plus one entry wrapper (43 total), 33 readable top-level clauses carried and 114 layout obligations. At that checkpoint the only text changes added the entry wrapper and redirected the entry call |
| Stage-folder conversion | Existing shared converter retained byte-identical joined text |
| Lean source bindings | `lake env lean Semantic/Bindings/Source.lean` passed, exit 0; three definitional-equality reuse theorems |
| Initial Lean dedicated build | Earlier source-binding checkpoint passed, exit 0, 3,718 jobs |
| Current joint Lean build | Pinnacle and Beverland targets passed together, exit 0, 4,251 jobs, including the complete cleanup sweep, chronological record ledger, readout-window channel and actual source-cycle proof; current receipt in `LeanBuild.log` |
| Coupled QPPM-to-System frontend (`main.exe qec`) | Fresh QPPM run refused at machine preflight, before R2: `missing required machine input react`; exit 1 |
| Historical direct QEC-to-System compiler (`qec_sys_staged`) | The preceding 8,552,775-byte PSSPC QEC with the published partial machine, `--opt derive-contracts` and `PublicKnown.inputs` refused missing `react`, exit 1 in 1.8650253 seconds. Scheduling and point admission were not reached. The current fused QEC was not retried against the unchanged incomplete machine; no output, machine values or system specifications were invented |
| Resource VM | Not run: no admitted system listing or complete concrete inputs |

A further public-artifact check on 18 October 2026 did not recover those
services or the original `cm`, `nA`, and `ehL` inputs. The pinned
[Microsoft physical-qubit schema](https://github.com/microsoft/qdk/blob/a9ea0a5d8c07960c977653f9c86c1b225055d837/resource_estimator/src/estimates/modeling/physical_qubit.rs)
contains gate/measurement/T times and error rates, but no reaction, decoder,
routing or bandwidth services. Its
[QEC timing model](https://github.com/microsoft/qdk/blob/a9ea0a5d8c07960c977653f9c86c1b225055d837/resource_estimator/src/estimates/modeling/fault_tolerance.rs)
computes a logical cycle as `(4*twoQubitGateTime + 2*oneQubitMeasurementTime)*distance`;
that is extraction time, not post-input decoder latency. The current
[GateBased model](https://github.com/microsoft/qdk/blob/a90b8f777f3caea4cc7d103721a887415f65db00/source/qdk_package/qdk/qre/models/qubits/_gate_based.py)
also lacks the missing services. Appendix G assumes classical overhead does
not dominate rather than supplying these quantitative contracts.

The later
[factoring sample](https://github.com/microsoft/qdk/blob/a90b8f777f3caea4cc7d103721a887415f65db00/samples/estimation/EkeraHastadFactoring.qs)
uses exponent lengths 2048/1024 and padding 44 at RSA-2048, with
`RepeatEstimates` and `i=0` at both window levels. Those choices are not evidence
for the original 2022 trace and are not substituted into this audit. This
absence finding is limited to the inspected paper-linked and official artifacts.

The production refusal is evidence of an enforced input boundary, not a physical resource
verdict. The omitted classical and routing services are listed in
[PaperPoint.json](../Inputs/PaperPoint.json). The machine declaration uses the paper's rounded
8.72M-qubit capacity; it does not silently replace that value with a derived count.

Reproduce the direct pipeline from the repository root using the existing
executables and an existing scratch output directory `<OUT>`. These commands do
not change the canonical root stages; the receipt records the exact paths used.

```text
main.exe progc --out <OUT> FormalRV/Audit/Beverland2022/Beverland2022.prog
prepare_qec.exe <OUT>/Beverland2022.qppm --code surface --distance 13 --requires -o <OUT>/BeverlandCanonical.qec
prepare_qec.exe <OUT>/Beverland2022.qppm --code surface --distance 13 --requires --entry-contract -o <OUT>/Beverland2022.qec
main.exe qec <OUT>/Beverland2022.qppm --machine FormalRV/Audit/Beverland2022/Resource/Inputs/paper_ns_e4.machine -d 13 -o <OUT>/BeverlandR2.qec
qec_sys_staged.exe <OUT>/Beverland2022.qec --machine FormalRV/Audit/Beverland2022/Resource/Inputs/paper_ns_e4.machine --opt derive-contracts --point FormalRV/Audit/Beverland2022/Resource/Inputs/PublicKnown.inputs -o <OUT>/Beverland2022.sysprog
```

Generation uses the existing compiler, parser, program-stage readers, code family, and
machine syntax. No new syntax, surrogate physical code, guessed unpublished algorithm
parameters, or default-filled machine is used.

The 83 imported GE2021 members use `../GidneyEkera2021/GE2021.shared.prog/<member>`,
relative to the logical stage's parent directory. Both OCaml and Lean loaders accept
this form, as does the existing audit-layout check. Changing from repository-relative
include spelling left the generated QPPM byte-identical; QEC input and output are unchanged.
`LeanSourceCheck.log` records the fresh source recheck after that path correction:
exit 0, no Lean diagnostics, with all three source-definition equalities checked again.

To continue the ordinary System pipeline, supply the missing machine and factory
service contracts and justified execution inputs, then compile the listing and
run the resource VM. Reproducing the paper's resource point additionally requires
PSSPC Clifford elimination and fast-block packing, physical scheduling and error
budgets. Top-level semantic composition and compiler-refinement proofs remain
separate open obligations; direct compilation does not discharge them.

## Logical proof checkpoint

The checked source requires `Ninv < 2^(bits + cm)` and
`2^(nA - ehL) <= (N - 1)//2` explicitly. Inverse congruence alone does not imply
the canonical inverse range. The second condition keeps the table decoder's
exponent offset nonnegative. The canonical QPPM regenerates exactly;
the canonical root QEC bytes were unchanged at that proof checkpoint because the
format has no program-level requirement slot. The separate PSSPC stage now uses
the ordinary entry gadget described below to carry its readable program clauses.
Neither transport nor generation proves that these input requirements hold.

The [semantic index](../../Semantic/README.md) identifies the new Lean evidence:
closed-environment transport for the 41 imported arithmetic gadgets, coherent coset
preparation and the two-preparation prefix, the loaded multiplier's table-driven
coherent marginal action, and the actual feedback/readout cell's exact record/reset channel.
The readout uses a shared theorem in `QParamSpec/Hoare/ExpMeasure.lean`; the arithmetic
reuses the existing GE2021 proof modules. No new axioms or assumed whole-program
correctness premise is introduced.

The loaded action is `rmQN T`. The expanded multiplication module now extracts the
actual parsed source requirements to identify `T` with the intended straddled modular
table, prove its word bounds, and establish the `Tbar` unlookup identity. Its offset
bound follows from the explicit source guard. Reusing the existing arithmetic proofs,
the two-pass word map advances the ideal residue set for indices satisfying `GoodIx`;
a separate theorem identifies the terminal reference residue. These scalar/set results
are not a composed coherent theorem for the recycled program. The per-cell feedback phase,
history-word update and register restart are proved. The exact feedback phase is
`exp(-2πi*(p mod 2^u)/2^(u+1))`. The shared adaptive kernel now equals the
inverse-Fourier coefficient exactly, with unchanged input and outcome order; the
proof reuses the existing phase algebra through a shared phase-character theorem.
Source-derived record spans and geometry connect the actual five-wire layout to
the reused arithmetic contract. The parsed outer-loop bounds and requirements
establish that full and partial windows visit every exponent bit exactly once
in chronological order. The complete inner readout loop has a finite-outcome
channel for arbitrary coherent spectator pairs and history mixtures. Its labels
retain earlier records and inactive controls, write each outcome, and reset every
active wire. Fresh records and the initial history remain explicit state premises.
The prepared state meets the first multiplication's admission condition; the
coherent multiplication marginal retains all readout records, and each readout/reset
outcome preserves the next multiplication's workspace admission. The mathematical
five-bit reference window has the required reversed bit order, including a window
that straddles the two exponent registers. Relating it to the live recycled wires
remains part of the loop induction. The actual reload call has the uniform
active-window channel with exact amplitudes, assuming the five recycled wires
start clear; it retains inactive controls, readout records and arithmetic admission.
The actual source cycle now composes reload, verified multiplication and the
complete readout into an exact coherent-pair outcome channel. Canonical source
elaboration and all 18 multiplication arguments are pinned. Only the current
arithmetic record band is forgotten; the readout history and every new outcome
are retained. Its proof obtains the multiplication action from the existing
verified contract, rather than assuming an implementation or channel identity.
The cycle's layout, table, clear-wire, admission, history and fresh-record premises
still need to be established at every iteration.
The whole-loop induction, bad-index approximation-bound transport,
equality of the actual outcome distribution to the inverse-Fourier distribution,
and factoring success remain open.

Validation for this checkpoint: both dedicated targets pass together, exit 0,
4,251 jobs. The expanded multiplication module accepts ten `#verify_clean` gates,
the source-bound readout module twenty-four, geometry twelve, preservation/reload
ten, the complete readout window fourteen, and the source cycle seven. Pinnacle's
compact lookup accepts thirty-six gates; its shared record-rank and fanout modules
accept two and five. The two shared adaptive-conjugation gates, the new shared
phase-character gate, and seven arithmetic-locality gates also pass. All use
standard axioms only. The current full joint receipt is [LeanBuild.log](LeanBuild.log).
The earlier 4,248-job window-interface checkpoint is retained in commit `c9288142`,
and the 4,243-job source/cache refresh in `e1f9badb`; the direct checks and older
3,726-job checkpoint are historical evidence, not substitutes for this build.
The isolated checkout used the same pinned package sources from the primary
checkout, with its own FormalRV exports; no other checkout's FormalRV export was
placed ahead of the audited sources.

## Physical transformation checkpoint

The physical transformation and generated stages below were rerun on 2026-10-18.

The [PSSPC implementation](../Inputs/PSSPC/README.md) transforms the full authored
parametric source using the existing languages and signed Pauli algebra. It
recognizes all four static seven-T CCZ cores and delegates them to the shared
four-T Jones construction on private ancillas; no separate T-injection sites remain.
The actual symbolic feedback rotation still uses its external-ancilla helper.
The CCZ wrapper performs three data/synthesis parity measurements, copy-bit
corrections, ancilla-only synthesis and measured release. Source-level coherent
branch tests and emitted-helper allocation tests cover different parts of this
construction; neither establishes the paper's assumed zero extra synthesis
time, two-tile packing or complete schedule.
Both rotation signs and every tested outcome branch retain the
coherent data action; existing allocation rebases the synthesis service's local
workspace after its live target and parity records. The conservative
Clifford-frame traversal now recognizes the exact generated CCZ helper and
conjugates its three commuting Pauli axes using the existing signed algebra.
Negative axes reverse the corresponding copy-bit condition. Three generated
variants use explicit wire parameters and the unchanged private Jones body;
unknown calls, selectors, unresolved aliases and noncommuting axes remain
conservative boundaries. The complete source now leaves 73 static data-quarter
sites in 13 bodies, versus 76 before corrected-X CX elimination, 84 at the
earlier known-CCZ-transport checkpoint and 90 before that. These are syntactic
counts, not RSA execution counts.
The optional PSSPC adapter's strict mode refuses this optimization remainder.
The ordinary compiler accepts the operations, and the retained transformed stages
execute them through the explicitly named boundary-materialization mode.
The current harness checks the actual QROM reduction to at most 18 sites,
the whole-source improvement below 76, and retained refusal; the retained CLI
strict-refusal receipt is historical and records the preceding 90-quarter stage.

The focused Pauli-recovery cases pass for nonadjacent one- and two-wire
corrections, exact boundary emission, alias refusal and non-Pauli rejection.
Final/cumulative reporting, retained quantum-output frames and unresolved call
boundaries remain covered. The earlier transport cases pass for singleton, signed and overlapping commuting
axes, including coherent signed-copy branches, both existing allocators and
unknown-helper/name-capture controls. The existing harness also passes; its
receipt is [PSSPCTests.log](PSSPCTests.log). The scoped synthesis mode replaces the private-ancilla request with
an ordered loop over the existing certified Clifford/T word policy. Both
allocators preserve the live target when literal preparation slots are disjoint;
symbolic/overlapping writes and unknown calls remain conservative. The shared
[source-effect tests](SourceEffectsTests.log) check preparation widths, loop
boundaries and inherited allocation depth. The new per-slot admission and
selector traversal are executable extensions, not covered by the existing
whole-namespace Lean effect certificate.
The adjacent parent-scope, runtime-guard, recursive-choice and scalar-admission
regressions also pass. Repeated imports are checked at zero, one, two and four
trips through both allocators, including exact placement/depth and an actual
overwrite refusal; all 2,340 existing relocation cases pass.
The current frame pass first reuses exact signed conjugation to recognize
Pauli frames at materialization boundaries. Generator signs determine the
Pauli's X/Z components, up to the existing global-phase equivalence. Other
frames still use the Clifford merger, with a distinct private capsule for each
surviving quarter. Separation facts are scoped to their
source requirements, branches and loops. Tests cover shadowing, unsupported loop
headers and noncommuting barriers. The driver reuses this same pass and its
transport registry, accepting an additional result only on strict descent of
the existing quarter count. Equal-count AST changes are discarded, so the
procedure does not claim an AST fixed point. It neither expands recursive
calls nor drops quantum output frames. The current final-pass inventory records
18 region-exit boundaries, one call boundary in `unaryQROMSegCoh`, and one
unresolved symbolic separation in `powerProduct`. `cuccaroMAJ`, `powerProduct`
and `unaryQROMSegCoh` accept two passes; the other bodies accept one. The three
named bodies retain four, six and 18 sites respectively. The recursive calls
themselves are preserved; boundary counters report pass events, not call removals.
The top-level frame event report describes each body's final accepted pass:
72 absorbed capsules, 61 materialized and 11 eliminated. Cumulative accepted
pass events are reported separately as 102, 85 and 17; repeated visits mean
these are not final circuit counts. Elimination can retain a Pauli correction.
Boundary and capsule counts are not executed RSA operation counts.

Full-source QPPM generation and ordinary QEC lowering pass. The generated scoped
stage is 1,769,793 bytes (MD5 `c66ca6e4ce9baa494e80b86624514974`);
ordinary distance-13 QEC generation with `--entry-contract` and the existing
reset-read, fuse-hcxh, fuse-cx, fuse-cz and fuse-h options produces 8,286,107
bytes, 48 source gadgets including the entry wrapper, and 43 gadgets carrying
requirements. There are 126 outstanding layout obligations and seven unique
rich table predicates not carried through the
current expression projection. Bounded quantification itself is supported.
Current QPPM/QEC generation and parser readback pass. The current QPPM exact
`--check` passes after corrected-X CX elimination, with byte-identical output.
The QEC driver parsed its complete emitted output before installation; its
joined bytes are fingerprinted through the shared stage reader. A second QEC
regeneration was not run for this checkpoint.
The new opt-in entry wrapper carries 33 readable program clauses on one ordinary
gadget with an unchanged body and identity call. Both allocation paths pass exact
expanded-System-IR and resource-total comparisons, including nested placement,
initial preparations, record overwrite/parity and zero/one/multiple loop trips.
Unreadable predicates remain explicit; nine generation warnings include two
repeated program predicates on the wrapper, rather than nine distinct gaps.
The wrapper adds a call/fuel level and has no new Lean refinement certificate.
See [entry tests](EntryContractTests.log) and [generation receipt](PSSPCQec.log).
The existing
conditional/AutoCCZ and reset-read proof boundaries also remain. The current
installed QEC's joined-byte SHA256 is
`0ee88b3d35c69ccb99fbb846fbdda85822a4bcb84650b365129bd1ddc6248daf`
and MD5 is `d1b65c93d0afc34831d1039b7ec3074d`. The preceding Pauli-recovery
stage's missing-`react` refusal and the earlier `ac6e412b` refusal are historical
evidence; the current fused stage was not retried against the unchanged incomplete
machine. No system listing or VM verdict exists.

The word policy intentionally truncates depth zero and depths greater than 32;
its source error-budget obligation remains explicit. Resource counters sum
alternative primitive items and outcome branches conservatively. These results
must not be interpreted as the paper's sampled trace or exact resource cost.
The [partial-input contract probe](PublicRequires.log) supplies six inputs in
[PublicKnown.inputs](../Inputs/PublicKnown.inputs): `bits=2048`, `g=7`, `wExp=5`,
`wMul=5`, the public RSA-2048 challenge modulus and the derived inverse of 7
modulo that modulus. It reports 61 holds, zero failures and 256 undecidable
conditions on the recorded earlier QEC, exit 3; it was not rerun on this Pauli-recovery stage.
At the previous checkpoint, changing only
`bits` to 2047 failed both `bits = 2048` and `N < 2^bits`, giving 59 holds, two
failures and 256 undecidable conditions, exit 1; that negative-control receipt
is retained as historical evidence. The probe checks only predicates that survived into QEC; missing inputs
and dropped assumptions are not certified. This is not a full paper-point
instantiation.

The requirement checker now uses bounded exact arithmetic through the same
expression traversal as the native evaluator. Scalar inputs, table elements,
call formals and finite loops with large starting indices retain their exact
values; arithmetic or enumeration ceilings produce explicit refusals. Existing
native overflow checks and the [exact-integer regressions](ExactRequiresTests.log)
pass. Native requirement-parser constant folding still refuses a literal
`2^2048`; the actual source's parameterized `2^bits` is parsed and evaluated
exactly. No new expression syntax or Lean refinement theorem is introduced.

The public Appendix D description uses selected measurement outcomes to expose
dynamic layers. Its sampled outcome trace is unavailable in the retained public
evidence. Completing global frame transport, external synthesis for the remaining
forms, two-tile packing, machine services and semantic composition is still required.
The transformation tests and generated stages do not certify the paper's resource point.

## Conditions for the final success theorem

Appendix F identifies the public RSA-2048 challenge integer and trial generator 7;
the integer is not an undisclosed implementation parameter. The original trace's
`cm`, `nA` and `ehL` remain unfixed by the retained evidence. Once those and the
arithmetic input are fixed, the checked table law determines the table entries.
The separate repository RSA-shaped witness uses a different integer and generator
5; it must not be substituted for the paper's input.

The existing theorem
[`GERunway.rw_pure_selected_ge_recoverable`](../../../GidneyEkera2021/Semantic/FullState/Top/TopRwRecover.lean)
provides the intended success interface. With `ell = ehL` and `m = nA - ehL`, it
additionally requires distinct primes `p,q` with `N=p*q`, the offset relation
`2*(d+2^m+1)=p+q`, `d<2^m`, and no positive exponent below
`2^nA+d*(2^ell-1)` sending `g` to 1 modulo `N`. The current source guard does not
establish these conditions. In particular, the inverse certificate already gives
coprimality, but does not prove this finite order condition for generator 7.
The theorem's full-register layout belongs to a mathematical reference. The
authored source retains five recycled exponent wires; transferring the result
requires a proved equality of outcome marginals with that reference.

Its sampling parameters require `nA>=5`, `A>0` and `0<r0<=2^m`. For the one-piece
arithmetic error estimate, the additional budget is
`4^(B+1) * (2*numMults*(numWinMul+2)) <= 2^cm`. The resulting bound is
`1 - ehTail(ell,m,A,r0) - 2^(-B)`; a claimed positive target probability needs a
separate numeric bound. These are explicit mathematical conditions, not evidence
that the paper's hidden parameters or the RSA challenge satisfy them.
The paper's one-third execution-error budget is a separate fault budget; it does
not by itself prove a two-thirds factoring-success probability. The mathematical
sampling, finite-arithmetic and physical-fault bounds must be composed explicitly.

The recycled source still needs coherent loop composition, arithmetic-error
transport, and identification with the two-register distribution before this
success theorem can be applied. Recoverability also does not implement classical
candidate enumeration, factor validation, or retry. Those program obligations
must be proved, rather than inserted as correctness assumptions.


## Genuine two-qubit surface encoding (19 October 2026)

Completion remains **37.5% (3/8), change 0 percentage points**. The actual
six-boundary two-logical-qubit surface constructor and generated d13 catalog
are now installed; full fast-block architecture and VM milestones remain open.
The [PSSPC guide](../Inputs/PSSPC/README.md#implemented-two-qubit-surface-patch-19-october-2026)
records geometry, logical labels, primary sources, commands and artifact hashes.

The existing OCaml `general_code` suite passes 44 existing plus 42 new controls,
including actual d3/d5/d13 stabilizer rank and logical pairing, exact d5 boundary
supports, signed two-logical boundary equivalence and refusal controls.
The 11,983-byte d13 declaration contains 338 data qubits, 336 independent
stabilizer rows and two logical pairs; the existing parser reads it back exactly.
`rotated_surface` is unchanged. Test-only build: 32.2334787 seconds; suite and
export: exit 0 in 1.3441678 monitored wall seconds. Independent review finds
no correctness blocker. Source files and receipts are identified by
`LitinskiTwoQubitTests.run.json` and `LitinskiTwoQubitBuild.log` in existing
scratch. The stated code distance is not inferred from rank, and neither a
fault-tolerant extraction schedule nor full physical capacity is established.

The existing external-catalog/layout interface can load these rows without
rebuilding the production compiler or changing program syntax. The next
whole-authored-source attempt uses the installed PSSPC stage, preserving its
reported 73 static residual quarter sites and every parameter/input gap. It is
a test of actual code-family packing and compiler support, not a claim that
PSSPC elimination, the fast-block corridor or the full-paper VM audit is complete.

Precommit duplication guards pass all ten categories (22.1 seconds). The required
audit-layout check passes using the existing main-worktree `point_folder`
executable through `FORMALRV_POINT_FOLDER`; no VM is re-executed. That check's
four-paper inventory and 61 stored-verdict consistency checks cover the older
audits. The two new catalog/layout inputs remain under the existing PSSPC input
branch; their content is covered by the OCaml catalog readback above.


### Full-source attempt with the two-qubit data family

`BeverlandTwoQubit13` uses the complete installed 1,769,793-byte PSSPC source,
the new catalog and data layout, and the existing production compiler. It
exits naturally with **exit 1 after 56.9413314 wall seconds**, with 55.390625
sampled CPU seconds and 777,646,080 bytes peak private memory. Neither the
1,200-second nor 4-GiB cap is reached. It emits **no QEC artifact** and has no
parser-readback, System or VM result. Completion remains **37.5% (3/8), delta 0**.

The compiler cannot place every call to `relocAdder` in the data family. The
path through `ctrlAddConst` establishes placement, while an unshifted call
inside `geFoldOne` lacks a proved family bound for `qecParam53`. The final
refusal propagates through `mulAccConstLow`, `mulFromLowConst`,
`cosetPrepFromZero` and `bvRecycled`. One selection pass (19.500 CPU seconds)
is reused on the existing record-retention retry; resolve/allocation attempts
take 0.891 and 0.844 CPU seconds. This measures reuse, not successful admission.

Source inspection finds that the runway helper remains syntactically reachable
through `gMultiplyAddRwLoaded` and `geFoldRunways`. The particular caller passes
`gSep=bits`, making its runway loop mathematically empty. Existing conservative
`--closed-program` retains such syntactic edges, so it alone is not an
established repair. A proposed retry using only that option was held before
launch. The public `--specialize bits=2048` binding can propagate `gSep=2048` through
the actual unique caller chain, without setting `cm`, `nA` or `ehL`. However,
`Qppm_specialize` retains the loops; `--opt clone-by-value` can eliminate the
forward literal zero-trip loop through `Split_residues`, while its backward-loop
case preserves the body. No existing flag-only complete repair is established.

The zero-trip fact is at the caller; the generic `geFoldOne` call to
`relocAdder` has no enclosing loop binder, so local vacuity reasoning does not
reach the failing unit. `Qppm_effects.body` also retains empty-loop source writes,
and `Lower_resolve.loop_entry` uses those summaries for enclosing loops.
A correct next implementation must preserve this bookkeeping and account for
separately lowered helper declarations. Merely filtering footprint events or
deleting the loop early is insufficient. This is a compiler integration boundary;
no source rewrite, new syntax, relaxed placement rule or guessed input was added.

Exact command from the repository root:

```text
compiler/_build_audit_fullstack_20261018/default/bin/prepare_qec.exe FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/Beverland2022.qppm --code surface --distance 13 --codes-from FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/TwoQubitSurface13.codes --layout FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/TwoQubitSurface13.layout --requires --entry-contract --opt reset-read --opt fuse-hcxh --opt fuse-cx --opt fuse-cz --opt fuse-h -o compiler/_scratch/audit-continuation-20261017/BeverlandTwoQubit13.qec
```

`FORMALRV_PROFILE=1`; launch `171cdea959961832efe7f1d1d9acdd18d42a2d81`;
frozen executable source `93d4b5b725109ec1a242f45b28aac514a5491ae4`;
executable SHA256 unchanged before/after:
`c50d97b30a364e61450ec1d97844a29e471dbf56e89e9d6642c9a76278c15009`.
Shared-reader input SHA256:
`7062527a576675ee5da3947117078c64052e74a6d332a6ce4ee22a57164667e6`.
Catalog/layout hashes match the PSSPC guide. The matching `.run.json`,
`.stdout.log` and `.trace.log` under the scratch prefix above retain full
provenance and the verbatim refusal. The compiler and its supervisor have
ended. Pinnacle ran concurrently; timings are diagnostic, not controlled
benchmarks. Residual data quarters, physical corridor/extraction and missing
trace/machine services remain separate open obligations.


### Public RSA-size specialization: measured result (19 October 2026)

`BeverlandPublicBitsTwoQubit13` adds only `--closed-program --specialize bits=2048`
to the preceding full-source command, changing the output prefix to the same
name. It retains the genuine two-qubit catalog/layout, all five lowering options,
`--requires --entry-contract`, and the frozen production driver. No value is
supplied for `cm`, `nA` or `ehL`, and clone-by-value is not enabled.

The compiler exits naturally with **exit 1 after 39.627883 wall seconds**,
38.125 sampled CPU seconds, 646,467,584 bytes peak private memory and
642,052,096 bytes peak working set. The 300-second / 4-GiB limits are not reached.
It emits **no QEC artifact**; no readback, System or VM result follows.
The refusal is again the `relocAdder` call inside `geFoldOne`, now naming
`qecParam36`. Public-size specialization does not close this placement boundary.

The existing projection removes exactly nine declarations: `gePrepareRunways`,
`geInsertRunways`, `geInsertRunway`, `geShiftUp`, `geSubRunway`, `mulInPlaceConst`,
`holdCtrl`, `readout` and `psspcExternalCCZ`. It propagates constants through
16 retained gadget interfaces. The syntactically reachable `geFoldOne` remains.
The entry wrapper carries 33 readable clauses; unreadable clauses remain
explicit projection gaps. No removal of live program behavior is inferred.

Launch revision is `cbfd4eb0c79be78f11c48efa34501822d68c3dfb`; executable source
remains `93d4b5b725109ec1a242f45b28aac514a5491ae4`, with unchanged SHA256
`c50d97b30a364e61450ec1d97844a29e471dbf56e89e9d6642c9a76278c15009` before
and after the run. Source/catalog/layout hashes match the preceding attempt.
`FORMALRV_PROFILE=1 FORMALRV_SITE_FACTS_LOG=1` supplies diagnostics.
The `.run.json`, `.stdout.log` and `.trace.log` under the matching scratch
prefix retain exact command, fingerprints, removed names and refusal.
The compiler and supervisor have ended. Pinnacle runs concurrently; these
are diagnostic timings. Completion remains **37.5% (3/8), change 0 points**.


### Call-only inference repair: focused actual-source result

The [PSSPC guide](../Inputs/PSSPC/README.md#call-only-helper-placement-repair-19-october-2026)
records the implemented shared `Site_facts` repair, unchanged source/effect
boundary, commands and test provenance. The existing multi-code suite passes
in 1.281 seconds, and the real-source placement diagnostic passes in 30.832
seconds. It obtains 28 proved call-context facts for each actual runway wrapper
and places both retained `relocAdder` calls in Data, using known 51/52-term
transitive footprints. Independent review finds no material blocker.

The focused result resolves the measured wrapper-placement question, not the
whole compiler pipeline. No QEC, System or VM output is produced by that mode.
All missing instance/machine inputs and fast-block physical obligations remain.
The separate production result below tests the full source while preserving the
running Pinnacle executable. Completion remains **37.5% (3/8), change 0 points**.


### Full-source result after the inference repair

`BeverlandInferredTwoQubit13` uses committed source
`ebba08208db757e2e98877938a1fd7757e17302e` and a separate production build,
leaving the live Pinnacle executable untouched. The build passes in
41.5391471 wall seconds. The full compiler exits naturally with **exit 1 after
51.3365009 wall seconds**, 49.21875 sampled CPU seconds, 667,942,912 bytes peak
private memory and 670,961,664 bytes peak working set. Neither the 300-second
nor 4-GiB cap is reached. There is **no QEC artifact**, readback, System or VM result.

The preceding `geFoldOne` boundary is resolved. The next unproved call is
`relocAdder` inside `gRunwayAdd`: its data endpoint
`outBase + qecParam56` is not established inside Data. The complete inference
phase takes 22.094 CPU seconds; each round retains 28 facts for `geFoldOne`
and six for `gRunwayAdd`. Selection is reused on the existing retention retry.
These observations establish the changed refusal location, not complete layout
admission or independently valid exported helper contracts.

```text
compiler/_build_audit_beverland_20261019/default/bin/prepare_qec.exe FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/Beverland2022.qppm --closed-program --specialize bits=2048 --code surface --distance 13 --codes-from FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/TwoQubitSurface13.codes --layout FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/TwoQubitSurface13.layout --requires --entry-contract --opt reset-read --opt fuse-hcxh --opt fuse-cx --opt fuse-cz --opt fuse-h -o compiler/_scratch/audit-continuation-20261017/BeverlandInferredTwoQubit13.qec
```

`FORMALRV_PROFILE=1 FORMALRV_SITE_FACTS_LOG=1`; executable SHA256 before/after:
`faa7a555c6a87418ddc05312c1ac8f706b1733780b52d37a907b26fabc4e3820`.
Input/catalog/layout hashes remain those of `BeverlandPublicBitsTwoQubit13`.
The matching `.run.json`, `.stdout.log`, `.trace.log`, `Build.json` and
`Build.log` in the existing scratch directory retain full provenance. Both
Beverland processes have ended. Pinnacle continues concurrently with its
original `c50d97b3...` executable; timings are diagnostic. No unchanged retry,
fixture System schedule or paper-root artifact is installed.
Completion remains **37.5% (3/8), change 0 percentage points**.


### Next physical protocol boundary

Read-only review finds reusable square surface-check scheduling in
`Rules2.standard_layers`, generic signed Pauli extraction in
`Sysc_expand.check_circuit/check_parts`, and resource/outcome plumbing in
`Local_plan.with_measurement_provider` and the existing surgery-window pass.
The square scheduler does not yet accept the new rectangular patch. Generic
controlled-Pauli ladders do not supply a native planar seam or the cited twist
schedule. Current `SPart` new/deformed-row forms also restrict how many parent
data operators a new seam row can contain.

The next concrete protocol candidate is the pure-Z parity seam in Litinski
Figure 40a, between the short Z boundary of the actual two-qubit patch and an
adjacent ordinary patch, with spectator logicals preserved. Its exact retained,
replaced and new checks must be derived and checked against existing surgery
representations before implementation. Mixed twist rows already fit `Code.oper`,
but their physical circuit, changing-code transition and recovery remain open.
This is a reuse plan, not an implemented physical protocol or a demonstrated
need for new language syntax. Any syntax extension still requires user approval.
Completion remains **37.5% (3/8), change 0 percentage points**.


### Supported System continuation and public-input boundary

The existing next entry is `qec_sys_staged.exe`, using
`Resource/Inputs/paper_ns_e4.machine` and `PublicKnown.inputs` with
`--opt derive-contracts --point`. A fresh QEC artifact is required first.
The current machine declaration cannot start that compilation: the first
mandatory missing field is `decoder_latency_ns`. The other eight mandatory
missing values are `route_latency_ns`, `reset_ns`, `pauli_frame_update_ns`,
`decoders`, `max_parallel_gates`, `classical_data_bandwidth`,
`qubit_routing_bandwidth` and `ancilla_bandwidth`. The public factory footprint
and period also do not supply a full workspace/traffic/delivery contract.

This is read-only inspection of the existing admission path, not another
negative run. `Sysc_machine.t` requires concrete integer timings/capacities;
symbolic System contracts cannot replace missing machine services. No fixture
or default machine may be presented as the paper's. Once QEC is emitted,
existing `Sysc_admit.admit` can perform structural/code admission without a
machine, but that alone emits no schedule and establishes no VM result.

Separate implementation gaps also remain: the staged destructive data-readout
and existing-qubit preparation paths currently require `k=1`, whereas the actual
data patch has `k=2`. A native nondestructive logical operation must preserve the
other encoded qubit. The pure-Z seam described above is a candidate for
that integration. Existing System gates, measurements, syndrome records and
frames can express its circuit; the current `SPart` provider cannot directly
represent replacement of a pair of parent checks by their product. This is a
provider/lowering gap, not an established need for new language syntax.
Completion remains **37.5% (3/8), change 0 percentage points**.


### Existing address specialization: negated-condition traversal failure

`BeverlandAddressTwoQubit13` adds only the existing `--opt clone-by-value` to
the preceding command, changing its output prefix. It reuses the same
`ebba0820` executable and actual inputs, with no new build, guessed values or
limit increase. The compiler exits naturally with **exit 1 after 3.1269323 wall
seconds**, 2.015625 sampled CPU seconds and 63,086,592 bytes peak private memory
(66,052,096 working set). The 300-second / 4-GiB limits are not reached.
There is no QEC, System or VM output.

The run reaches a concrete implementation omission before placement:
`Split_residues.addr_exprs` at line 150 has no `CondNot` case and raises a
pattern-match failure. The fresh production build had independently emitted
that exact non-exhaustiveness warning. This is not an address-copy limit or a
new-language-syntax issue. No existing earlier driver option safely removes
these negative guards; the later QEC frame-only rewrite does not cover the
measurement and rotation bodies used here.

The narrowly prepared repair must preserve the negative guard across six
existing traversals, including nested-call and loop-bound relevance and body
rewriting. After separate user approval, the exact three-file patch is applied
and the existing split-residue and specialization suites both pass. The PSSPC
guide records the concrete scope, fingerprints and focused test results. The
subsequent production build and full-source result are recorded below. The matching `.run.json`,
`.stdout.log` and `.trace.log` retain command, unchanged hashes and refusal;
the compiler and supervisor have ended. Pinnacle continues concurrently.
Completion remains **37.5% (3/8), change 0 percentage points**.


### Full-source result after the approved negated-condition repair

`BeverlandNegativeGuardsTwoQubit13` uses committed source
`3ced7fb94392794df74de98dc6304dc1db1923d7`. Its separate production-driver build
passes in 6.0101843 wall seconds; executable SHA256 is
`ffd9c2937eddc3449e8314d586588135a5adabf69e5e6e8025d05c01bb919682`.
The command is the preceding `BeverlandAddressTwoQubit13` command with only the
output prefix changed. Input, code catalog, layout and options are unchanged.

The compiler exits naturally with **exit 1 after 3.7100354 wall seconds**,
2.0 sampled CPU seconds, 61,448,192 bytes peak private memory and 64,753,664
bytes peak working set. Neither the 300-second nor 4-GiB limit is reached.
The missing `CondNot` pattern-match failure is resolved. The next refusal is
`Gexpr.Refused("a conditional (IfLt) has no index image and must not reach the index language")`,
after public-bits specialization and constant propagation through 16 interfaces.
No QEC, System or VM output is produced. This run does not establish which
specific conditional reached that refusal; the next investigation must identify
its producer and consumer before changing normalization or inputs.

The matching `Build.json`, `Build.log`, `.run.json`, `.stdout.log` and `.trace.log`
under the existing scratch prefix retain command and source/input fingerprints.
The executable hash is unchanged after execution; both compiler and supervisor
are closed. Pinnacle had ended before this separate production build/run.
No unchanged retry or further compiler change is made at this checkpoint.
Completion remains **37.5% (3/8), change 0 percentage points**.


### Conditional-expression diagnosis for the next agent

Read-only inspection identifies a concrete path matching the latest exception:
loop rewriting in `Split_residues.apply` invokes `subst_body`, which uses
`Gexpr.subst_idx`; that index substitution explicitly refuses `IfLt`. The
actual `bvRecycled` source retains conditional widths such as
`min(5,nA+ehL-5m)`. The first executed stack is not yet confirmed by a backtrace.
The Eq-copy naming path also uses index-only `Gexpr.pp` without an IfLt case,
but that would cause a different exception and is not established as the current
first failure. Existing general-expression helpers are candidates for reuse;
TableMax and binder behavior must remain intact. No safe existing option was
found that removes the symbolic nA/ehL-dependent conditions without guessing.
No new repair or syntax is installed. Completion remains **37.5% (3/8), delta 0**.

The portable next-agent checkpoint is
[the two-paper handoff](../../../Resource/Reports/PINNACLE_BEVERLAND_HANDOFF_2026-10-19.md).
All production runs are terminal; there is no active compiler to monitor.


### Conditional-substitution repair and full-source result (19 October 2026)

With backtraces enabled (`OCAMLRUNPARAM=b`), the unchanged `3ced7fb9`
executable (`ffd9c293...`) reproduces the refusal in 2.5 seconds and prints its
stack: `Split_residues.apply` -> `body`, in the residue-split copies of a loop
(`List.init k`, logged as "loop over qecSpecial26 unrolled by 2 in order") ->
`subst_body` -> `Gexpr.subst_idx` -> `no_index_image`. The loop is
`bvRecycled`'s `for 0 <= m < numMults`, split by `m mod 2`. Its body holds the
conditional widths `if 5 < nA+ehL-m*5 then 5 else nA+ehL-m*5`. This confirms
the path identified statically in the preceding section.

The repair changes one function. `subst_body` keeps `Gexpr.subst_idx` and only
when that refuses (it refuses only `IfLt` and `RecBand`) substitutes with the
existing whole-language `Stream_z.subst_g`, which covers `TableMax` and shadows
`Sum` binders. Every input that compiled before gets the same expression. The
handler names `Gexpr.Refused`, so the pass's own copy and unroll budget
refusals are not caught. No syntax, option, budget or source change. The
[PSSPC guide](../Inputs/PSSPC/README.md#conditional-substitution-repair-19-october-2026)
records scope, tests and fingerprints.

`BeverlandIfLtSubstTwoQubit13` repeats the `BeverlandNegativeGuardsTwoQubit13`
command with only the output prefix changed. Executable SHA256
`397c8a43746084de614faa9f5f6ee861a87e4b71d15cdfc457c8fb70754677d9` is unchanged
after the run; the shared-reader input SHA256 is
`7062527a576675ee5da3947117078c64052e74a6d332a6ce4ee22a57164667e6`.
It exits naturally with **exit 1 after 69.2025032 wall seconds**, 66.140625
sampled CPU seconds and 790,441,984 bytes peak private memory. The
1,200-second / 4-GiB caps are not reached. There is no QEC, System or VM output.

The `IfLt` refusal is gone. Clone-by-value makes 74 copies; preparation,
call-site inference and gadget resolution/allocation complete. Lowering
(`Rules1`) then refuses a placement:

> `cuccaroMAJ` is placed in Data by its call in
> `relocMajChain__accBase_e7b2b82_n_ecde9b7_qecParam17_e21d47c`, but its
> unshifted call in `relocMajChain__n_ecde9b7` is not provably inside it: the
> data wires `[qecParam17 + (2048 + cm)]` of `cuccaroMAJ` are not provably
> inside one code family.

Reading the actual source: with `bits = gSep = 2048`, the loop
`0 <= p < (bits+gSep-1)/gSep` in `gRunwayAdd` has exactly one trip (logged
"loop over qecSpecial42 unrolled completely (1 trips)"). Its call
`relocAdder(pieceLen, runBase, outBase)` is therefore live with symbolic bases
and becomes `relocAdder__n_ecde9b7`. The `k = 0` arm of `relocMajChain` then
calls `cuccaroMAJ(addBase+n, ...)` with `addBase = outBase` symbolic and
`n = 2048+cm`. This is the boundary recorded above for
`BeverlandInferredTwoQubit13` without clone-by-value (the data endpoint
`outBase + qecParam56` of `relocAdder` in `gRunwayAdd`), now reached through the
copy. The copy chain is read from the copy log and the source, not from a
logged call stack.

Two latent gaps of the same pass remain; this program does not reach them and
neither is changed. (1) In the complete-unroll branch (clone-by-value or window
copies, at most 16 literal trips), substituting a literal can make a conditional
argument closed. It then becomes an `Eq` copy fact whose name is printed with
`Gexpr.pp`, which has no `IfLt` arm (`Match_failure`); before the repair such an
input stopped earlier with `Gexpr.Refused`. (2) Window-copy mode evaluates a
closed argument at the point with bare `subst_idx` in `call_facts`.

`BeverlandIfLtBacktrace` and `BeverlandIfLtSubstTwoQubit13` (`.run.json`,
`.stdout.log`, `.trace.log`) in the existing scratch directory retain commands,
hashes and refusals. Pinnacle's focused diagnostics ran concurrently; timings
are diagnostic. Completion remains **37.5% (3/8), change 0 percentage points**.


### Base facts through the runway wrappers (19 October 2026)

`BeverlandScalarRangeTwoQubit13` repeats `BeverlandIfLtSubstTwoQubit13` on the
committed `61c4f23c` driver (`940e6d4b...`), which has the scalar caller-range
candidates and continues inference while facts change. It exits 1 after
96.17 seconds (893,599,744 bytes peak private memory) with the same `cuccaroMAJ`
refusal, so neither change reaches this boundary. Inference traces
(`FORMALRV_SITE_FACTS_TRACE`) then follow `outBase` down the runway path:
`bvRecycled -> gMultiplicationRwLoaded__...outBase_e2d32bf... ->
gMultiplyAddRwLoaded__... -> gLaRwAtLoaded__... -> gLaRunwayAt__... ->
gRunwayAdd__qecParam56_ecde9b7 -> relocAdder__n_ecde9b7 -> relocMajChain__n_ecde9b7`.
Every wrapper on it calls only other gadgets, and the recursive lookup
`unaryQROMSegCoh__...` below them ("changes its placement or arguments") makes
each whole footprint unknown. A call-only wrapper with an unknown footprint got
no candidate at all, so the bound
`outBase + (2048+cm) + 1 <= ctrl + 1` was never proposed. The source contract
does imply it: `outBase + bits + cm <= addBase`,
`addBase + bits + cm + 1 <= addrZone`,
`addrZone + zoneStride(wExp, wMul) <= expWire` and `expWire + wExp <= ctrl`.
The gadgets name their formals after these parameters, so the contract reaches
them only through call-site facts.

`compiler/lib/qppm_passes/data_footprint.ml` gains `bounded_part`, documented
as a proposal-only subset: the footprint when it is known, otherwise the bounded
wires and the callees' bounded parts instantiated at each call, skipping an
unbounded wire, a recursive call and an unknown part. `footprint` and placement
are unchanged. `Site_facts` proposes a call-only wrapper's candidates from it,
and every candidate is still proved at every reachable site. The extra inference
rounds now go to at most six beyond the first three, still only while a round
changes the table; facts move one wrapper per round and this chain is seven
deep. A new `multicode_layout` block (an unknown recursive lookup beside a
bounded leaf, under a call-only chain) fails on the `61c4f23c` inference and
passes now, with a past-bound control. The whole suite and `cell_decode`,
`family_extents`, `merge_phase`, `multicode_sys`, `synth_multicode`,
`fuse_fanout_chain`, `nat_inequality`, `reset_read_check`, `surgery_semantics`,
`transfer_protocol`, `split_residues` and `qppm_specialize` pass; `stream_z`
fails with its pre-existing message. All ten duplication categories pass.

`BeverlandBoundedPartTwoQubit13` (same command and inputs; driver
`5679801aca12daf5ae3d5eb81d04db6bbc3ce9d502d9c7ad116c48a381312e1e`, unchanged
after the run) exits naturally with **exit 1 after 420.83 wall seconds**,
389.31 sampled CPU seconds and 2,195,546,112 bytes peak private memory, below
the 1,800-second / 4-GiB caps; two other compiles ran concurrently. Inference
takes 8 rounds and 308.78 CPU seconds (185.05 in an uncontended run with the
same 21.58 G words allocated), against 20.39 before. Facts now reach the
whole chain (70, 52, 46, 50, 13, 13 facts down to `relocAdder__n_ecde9b7`), and
the `cuccaroMAJ` placement refusal is gone. The next refusal is in
`geCopyFoldedWindow__qecParam47_ecde9b7`, reached through `gLaRwAtLoaded__...`:

> cannot establish a single code family for wire `addrBase + qecSpecial40 - k*wMul`

The offset `v - k*wMul` lies in `[0, wMul)` by the loop bounds, but `k*wMul` is
nonlinear while `wMul` is symbolic, and the formal `wMul` shadows the contract's
`wMul = 5`. `PublicKnown.inputs` fixes `bits=2048, g=7, wExp=5, wMul=5`, so the
existing `--specialize wExp=5 --specialize wMul=5` is the next run (below). No QEC, System or VM output. Completion remains
**37.5% (3/8), change 0 percentage points**.


### Public window sizes: lowering completes; entry-contract overflow (19 October 2026)

`BeverlandPublicWindowsTwoQubit13` adds only the public `--specialize wExp=5
--specialize wMul=5` (from `PublicKnown.inputs`, which fixes `bits=2048, g=7,
wExp=5, wMul=5`) to the preceding command, on the `827e9914` driver
`5679801aca12daf5ae3d5eb81d04db6bbc3ce9d502d9c7ad116c48a381312e1e` (unchanged
after the run; its receipt's `launch_head` was read at exit). A first attempt
with an 1,800-second cap stopped at the cap during gadget resolution; the
receipt run uses 7,200 seconds and 4 GiB. It exits naturally with **exit 1 after
4,284.79 wall seconds**, 4,043.23 sampled CPU seconds and 3,118,878,720 bytes
peak private memory; Pinnacle compiled concurrently.

The `geCopyFoldedWindow` boundary is passed (its copy resolves and allocates),
and lowering of the whole program completes. Inference takes 83.05 CPU seconds.
Compile time is now dominated by resolving the eight `gMultiplyAddRwLoaded`
copies, 238 to 389 CPU seconds each with an identical 101.85 G-word allocation:
the same work is repeated per copy, a scalability problem, not a refusal.
Readable requirements are carried; the quantified table clauses are reported as
not carried, as before.

The refusal is then `Gexpr.Refused("natural index multiplication overflow or
negative operand")`, from `Qppm_entry_contract.specialize`. Substituting
`bits=2048` into the carried program contract folds `N < 2^bits` to `2^2048`.
The entry specialization deliberately refused there (a tested control), whereas
`Code_layout.requires_hook` drops such a conjunct. By user decision of
19 October 2026, an entry-contract conjunct whose specialized constants leave
the native integers is now dropped and reported as an explicit projection gap
(`conjunct not carried (its specialized constants leave the native integers)`);
the other conjuncts stay and the shadowed-binder refusal is unchanged. The
existing `entry_contract_cases` control now checks that exactly the overflowing
conjunct is reported and the rest kept; the suite passes in 8 seconds. The
full-source retry follows. No QEC, System or VM output yet. Completion remains
**37.5% (3/8), change 0 percentage points**.

### Entry-gap retry: lowering passes its checks; emission exceeds 4 GiB (19 October 2026)

`BeverlandEntryGapTwoQubit13` repeats `BeverlandPublicWindowsTwoQubit13` on the
committed `8d261cd8` driver
`ccfd29b3be9ad1eb7f1775633722237acefdda41ef3408421115b0a7f5e2b209` (unchanged
after the run), with 7,200-second / 4-GiB caps. The entry-contract step reports
exactly one gap, `conjunct not carried (its specialized constants leave the
native integers): N < 2^bits`, and continues. Resolution and allocation of all
gadgets complete (5,238.45 CPU seconds, about 1.22 T words allocated); 92 gadgets
carry requires; the incomplete-lowering and unresolved-record checks pass, and the
layout notes are printed. The runner then stops the compiler at the **4-GiB memory
cap** after 6,690.48 wall seconds (5,546.72 sampled CPU seconds, 4,368,265,216
bytes private): a cap event during QEC text rendering (`Qec_print.render`) or
parser readback, not a compiler refusal. No QEC artifact is written. The 12-GiB
retry below completes. Completion remains
**37.5% (3/8), change 0 percentage points**.


### First full-program QEC on the two-qubit data family (19 October 2026)

`BeverlandEmitTwoQubit13` repeats `BeverlandEntryGapTwoQubit13` (same `8d261cd8`
driver `ccfd29b3...`, inputs and options: `--closed-program --specialize bits=2048
--specialize wExp=5 --specialize wMul=5`, distance 13, the two-qubit catalog and
layout, `--requires --entry-contract`, reset-read, fuse-hcxh/cx/cz/h,
clone-by-value) with the memory cap raised from 4 to 12 GiB and
`FORMALRV_QEC_DUMP` set. It exits **0 after 4,413.78 wall seconds**, 4,254.59
sampled CPU seconds and **4,555,706,368 bytes** peak private memory, which is why
the 4-GiB attempt stopped; Pinnacle compiled concurrently. The executable hash is
unchanged after the run.

The driver writes a **35,084,557-byte QEC** (SHA256
`2507f1ab58be9b01ef9121f4b410939647b903311f2194330fe0e7a0c2845c9e`, 103 gadgets)
after its built-in parser readback of the rendered text passes; the dump is
byte-identical. It is kept in the scratch directory as
`BeverlandEmitTwoQubit13.qec` and is not installed as a paper stage. Recorded
gaps: 144 layout obligations, carried as `requires` or notes; nine quantified
table clauses outside the `.qec` precondition language; and one entry-contract
conjunct not carried, `N < 2^bits`. 92 gadgets carry requires; fusion makes
62 CX, 24 CZ and 48 H fusions.

This is the public-slice program (`bits`, `wExp`, `wMul` fixed from
`PublicKnown.inputs`; `cm`, `nA`, `ehL` and the tables remain symbolic and
missing) on the genuine two-qubit data family. It is not a paper-faithful
milestone-4 artifact: PSSPC packing, the fast-block measurement-ancilla region
and extraction schedule, and k=2 preparation/readout preserving the spectator
logical are still open. The next stage, `qec_sys_staged`, requires a machine;
the paper machine declaration lacks nine mandatory services (`decoder_latency_ns`
first), so no System schedule or VM result can be produced without inventing
inputs. Completion remains **37.5% (3/8), change 0 percentage points**.

### System stage at the assumed point (19 October 2026)

By user decision of 19 October 2026 the audit chooses the inputs the paper does
not fix and reports them as gaps; the chosen point and machine are in
[`Inputs/Assumed`](../Inputs/Assumed/README.md) (`Assumed.inputs`,
`assumed_ns_e4.machine`), separate from the public files. Results at that point
are not a reproduction of the paper's figure. `qec_sys_staged --opt
derive-contracts --point Assumed.inputs --machine assumed_ns_e4.machine` on the
QEC above stops at one obligation per run, each after about 20 minutes and
2.1 GB:

| Run | Commit | Refusal | Resolution |
|---|---|---|---|
| `BeverlandAssumedSystem` | `10aa153a` | `derive-contracts` needs `decoder_window_rounds` | chosen as 10, as for GE2021 and Gidney2025 (`952fed24`) |
| `BeverlandAssumedSystem2` | `9aa24150` | `request_magic` needs a `spec factory` contract | the paper's factory, other fields chosen (`75bdbd79`) |
| `BeverlandAssumedSystem3` | `952fed24` | a negated selector outside a Pauli frame has no `.sysprog` form | System language extended (below) |
| `BeverlandAssumedSystem4` | `53c4092a` | an extraction syndrome band of 13 x 168 where the merge has two blocks | emitter repaired (below) |

**Language.** `psspcExternalRotation0` walks its rotation word under
`when ¬m[2]:`, the outcome-0 branch of a measurement. The System language had
positive guards only (and negation for frames-only bodies and readout pairs). By
user decision the language now has a negated guard `when ¬c[..]:` (`bce51196`;
[MachineSpectable.md](../../../../../MachineSpectable.md#negated-record-guard-2026-10-19)),
lowered by the staged compiler and read by the resource VM, with tests; its Lean
semantics is not yet written. Run 4 passes this point.

**Emitter.** Run 4 then refuses `merge Z[LogicalAncilla[0][0]]
Z[LogicalAncilla[q*5+2][0]]`, whose syndrome band covers one block while the
identical merges on blocks `q*5+3` and `q*5+4` cover two. Before relocation the
loop trip's fresh block has local index 0, and under a layout the QEC compiler
counted blocks without their allocation scope, so it matched the enclosing
block 0. `7e50499a` separates the scopes as the single-code path already did; the
QEC must be regenerated (`BeverlandEmitScopes13`).

No System listing or VM verdict exists yet. Milestone 4 (PSSPC packing, the
fast-block region and schedule, k=2 preparation and readout) is still open, so a
System listing at the assumed point would not by itself close milestones 5-7.
Completion remains **37.5% (3/8), change 0 percentage points**.

### First System listing at the assumed point (20 October 2026)

Three user decisions shape this run. The 73 loop-parametric Clifford quarter sites are charged
and reported, not eliminated (20 October). Rotations take the table-driven route: the PSSPC
stage is regenerated without `--scoped-synthesis`, whose inlined word table gave 300 KB loop
bounds and exhausted 16 GB. The negated guard is in the System language (19 October).
`prepare_beverland_psspc --materialize-boundaries --data-axis-synthesis --external-ccz`
(`ed3dd3fa`) keeps each symbolic rotation on its data axis, so `prepare_qec --opt
synth-rotations` walks the certified words; the generator's kickback ancilla is not used.
The stage is 196 KB (SHA256 `c67607f0...`, was 1.9 MB), scratch only.

The QEC (same arguments as before plus `--opt synth-rotations`) is 12,201,589 bytes, SHA256
`34d68c8a...`, in 3,517 s and 1.46 GB. Compiler fixes on the way, each with a regression:
`7e50499a` (layout merge blocks by scope), `b4a71daf` (opaque keys by structure), `989c98f7`
(negated-guard walks), `d127e8cc` (C5 presence cap), `21318756` (zero numerator fold),
`8283f73a` (synth items only with the pass), `048f1d6b` (C6 dead loops; normaliser literal).

`qec_sys_staged --opt derive-contracts --point Inputs/Assumed/Assumed.inputs --machine
Inputs/Assumed/assumed_ns_e4.machine` with `SYSC_LISTING_REPORT_ONLY=1` and `OCAMLRUNPARAM=o=40`
**exits 0** after 1,555 s, peak 11.8 GB: a 15,395,387-byte listing (SHA256 `0f3627a2...`) and
its report, in scratch. Report-only mode lists the listing checks it cannot prove instead of
refusing: C5 4,678 separations proved, 21 not proved; C6 spans 52,376 proved, 282 not proved;
C6 trips 0 not proved, 7 overlapping loops unverified, 69 loops not compared; L1/L3 clean; one
unit unchecked by L2. Almost all open items are in `bvRecycled` and `powerProductRelease`,
whose loops walk the synthesized words. The derived totals at the point are 2,989,983 qubits
and 1.02 x 10^18 ns (about 32 years) of runtime, an upper bound from the compiler's schedule,
not a VM result and not the paper's 17 h 43 min.

The independent resource VM has not validated the listing. With inputs binding exactly the
listing's parameters (scratch `BeverlandVM.inputs`: `bits`, `wExp`, `wMul` were specialized
into the QEC; six unused names bound to 0), it stops at `PARTITION_LIMIT` in
`relocMajChain__accBase_e2d32bf...` (line 53,937, a 2,092-trip loop) after 1,244 s and 11 GB,
with `FORMALRV_VM_STRUCTURE_LIMIT=60000000`. Completion remains **37.5% (3/8), change 0**.

### Independent VM on the full listing: adder chains and readout pass, exponent loop out of memory (20 October 2026)

Completion remains **37.5% (3/8), change 0**: the VM has not validated the whole listing.

**Listing.** The System stage was rerun with `--opt derive-contracts,min-arms` (finding F41's
existing option; same QEC, machine, inputs and report-only mode as the first listing): 15,041,162
bytes, SHA256 `ef8eb451...`, 1,414 s, 12.0 GB, the same 21/282/7 open listing checks. `min-arms`
charges a presence-coded minimum at its smaller arm: the `hadamards` before each multiplication
covers min(5, remaining exponent wires) wires, 5 at every trip, which the default schedule bounded
by the larger arm (a start time that moved with the exponent index, 423 occurrences).

**VM changes** (OCaml, `ftq_vm/ocaml/resource_vm.ml`, commit `df349e7f`, each with cases against the
trips written out; gates: VM suite 3,269 rows and cases, 0 failures; corpus 1,240 pairs same;
vm-random 0 of 5,436 differ; GE2021, Gidney 2025 and the 8 large examples give the base VM's
verdicts):

- quotients of a loop index on its residue classes (a two-qubit tile's block address `338*(x/2)`)
  are exact, so the 2,092-trip Cuccaro chains are walked as two classes instead of 1,046 blocks
  (the stop at `PARTITION_LIMIT`);
- a class's sites, windows and counts are taken over its own trips; a `case` on the first trip
  under classes is one cut;
- a declared step that is a table sum varying over the region stays a declared step;
- a table read at several loop indices, and a sum without a closed form, cut the loop with the
  smallest range (exact partitions; a sum's binder is not cut, its terms are taken one by one);
- the parametric walk keeps numeric formals concrete first and walks a jointly kept formal whose
  argument varies from call to call as a parameter again, so the two multiplications are walked
  2-3 times in all instead of once per exponent step.

**Result.** With `FORMALRV_VM_STRUCTURE_LIMIT=60000000` and `FORMALRV_VM_CACHE_LIMIT=256`, the VM
passes everything before the exponent loop of `bvRecycled` (coset preparation, the adder chains,
the first multiplications) and walks the readout's rotation loops exactly. The exponent loop
(307 trips, each with two multiplications and two windows of semiclassical rotations,
`(10*u1 + q27) % nA` rotations per exponent bit) is cut to single trips, which is exact; about half
way through it the process held 14.5 GB and grew by about 1.1 GB per minute. It was stopped at
22:38 because the machine had 4.7 GB free (another session held 23 GB). Extrapolated, the whole
listing needs about 25-30 GB. No verdict was produced: this is a resource limit, not a refusal.

**Next.** Run the same command when 32 GB is free, or reduce what each exact trip of the exponent
loop keeps (the live-heap profile `FORMALRV_VM_MEMPROF_LIVE` at about 1,400 cpu-s names it).

### Paper-faithful Toffolis, the hierarchical runtime and the success rows (21 October 2026)

Completion remains **37.5% (3/8), change 0**: these rows are evidence for the logical layers, not a
milestone.

- **Toffolis as the paper counts them.** The paper uses four T states per Toffoli (Eq. 9) in three
  logical steps (html:2045). The root `.qppm` is now the PSSPC data-axis stage, in which every Toffoli
  is a four-T Jones helper; the generic stage with seven-T bodies is removed. The root `.qec` is its
  two-tile QEC. It requests 0 CCZ-type states and 10,921,505,308 T states: four per source Toffoli
  plus 8,652,324 for the readout's rotations.
- **Runtime rows** ([Runtime](../Runtime/README.md)):
  - Program: 11.706 h, pinned, against the paper's 17.717 h. Each factor is measured: the census is
    0.731 of the paper's Toffolis (exponent length), free measurements give 0.912, overlap 0.990.
  - PPM: 3,172.4 h, pinned, ×271.0 the program row: every lookup table bit is three charged
    quarter-rotation measurements on the lookup's control. The stage is limited by its Pauli
    frames, whose records run ahead of the wires; with the opt-in `walk marks` the record marks
    join the wires as the lagging-wire reference (raising only delays), so the 3.17·10⁹ unit
    applications reuse 130 certificates.
  - QEC: 1,628.8 h, pinned, ×0.513 the PPM row. The path is bound by the lookup control (busy
    1.41·10¹³ rounds of 400 ns, 96% of the path); a table bit's three 13-round merges touch it
    once, so the path holds 6.67 rounds per PPM-layer step instead of 13. Walked with `walk marks`
    (1.55·10⁷ unit applications on 137 certificates); the coverage is four-T (0 CCZ-type requests,
    4 × 2,728,213,246 |T> requests besides the rotations' 8,652,324), checked before the walk.
  - System: D_sys = 1,013,392,518,762,011,170 ns (32.1 years), validated by the VM in strict mode
    (2,673 s, 2.19 GB peak; peak 2,864,563 qubits), ×172.8 the QEC row. 99% is the 614
    multiplications; in each of their 419 windows per pass the table lookup takes 94%: 1,024 x
    2,048 table bits of about 873 us each, serialized on the lookup's control, each a charged
    Clifford quarter-rotation sequence whose 13 two-tile rounds take 9,650 ns in the listing (the
    round's 336 checks within the block's routing share of 365 qubits/us), against 400 ns at the
    QEC layer.
  - How the VM got there: with `FORMALRV_VM_CACHE_LIMIT=256` and `OCAMLRUNPARAM=o=20` the 307-trip
    exponent loop takes about 25 minutes (at the 64-entry setting about 24 hours: every trip
    re-walked its adders). The loop is cut to exact single trips (an inner loop's bound
    `(10*u1 + q27) % nA` varies with the trip), and each trip exported about 190,946 strided record
    cells to the frame's classical-memory accounting, more than 20 GB in all; the opt-in
    `FORMALRV_VM_CM_EXPORT_HULL=4096` (`d43525ef`, owner decision of 21 October) keeps such exports as
    hulls, so the classical-memory figures are upper bounds and the verdict does not depend on them.
- **Success rows** (`--expected-attempts`, [`Beverland2022.success`](../Runtime/Beverland2022.success)):
  - The paper's 2/3 is reproduced exactly from its own inputs.
  - Its locations in the bound form give 0.8025.
  - With the paper's assumed source success of 1 (no proof for this program; rows conditional) and
    our synthesis error E ≤ 2·10⁻⁹ × 2,619,904 requests, the success is 0.8981.
  - With the `.qppm`'s measurements and states: 0.8973.
  - With idle over the program row: 0.9657.
  - With idle over the PPM, QEC and System rows (all include the charged Cliffords): 6.0·10⁻⁹,
    0.0563 and 1.4·10⁻²¹⁵ (Λ 494.7: 4,231 two-tile blocks for 32.1 years); the expected time stays
    at the program row (owner decision of 21 October).
- **Tool fixes** (OCaml, with cases):
  - The planners no longer withhold a gadget formal named like an unbound program parameter.
  - QEC units bind the program's parameters below their formals.
  - The QEC planner reads a `ppmrot`'s expressions.
  - The success hierarchy names an unproved source success, prices synthesis per request, and
    reports a layer without a report as a blocked row.
  - Stage-folder member names over 64 characters are shortened, so that the new QEC's clone names
    stay within Windows' and git's path limit.

### System schedule admitted at the assumed point (26 October 2026)

Completion is **62.5% (5/8), change +12.5 percentage points (milestone 6)**. Next open milestones: 4
(two-tile packing, the fast-block measurement-ancilla region, k=2 preparation and readout), 5 (the
paper's own inputs; the listing's layout side conditions) and 8.

**Compile.** `qec_sys_staged` built from `696f9a4c` (main's staged compiler with this branch's rules as
options, `docs/design/QEC_TO_SYS_PASSES.md` §4.6a), on the installed QEC, machine and point:

`--opt derive-contracts,min-arms,opaque-keys,presence-cap,empty-ranges,atom-bounds,point-checks`

The run is strict (no `SYSC_LISTING_REPORT_ONLY`), with `OCAMLRUNPARAM=o=40` and
`FORMALRV_HEAP_BUDGET_MB=9000`. It **exits 0** after 1,705 s. Its listing is byte for byte the
installed `Beverland2022.sysprog` (joined md5 `9eab67df`), the one the VM validated in strict mode on
21 October. The receipt is [SystemAdmission.log](SystemAdmission.log).

**What the options do.**
- `opaque-keys`, `presence-cap` and `empty-ranges` are the rules of the compiler that wrote the
  installed listing (`b4f571ab`).
- `atom-bounds` and `point-checks` act only in the listing checks that run after P6 (C5 and C6), so the
  listing is the same with or without them.
- `point-checks` takes each obligation the symbolic proof leaves open and decides it at the assumed
  point. The unit's formals are replaced by their values over the instances called there, and the loop
  indices stay symbolic over their ranges.

**Checks.**
- C5: 4,699 separations of ancilla allocations proved, 0 not proved. 20 of them hold at the point only:
  the trips of `bvRecycled` whose ancillas follow the synthesized word lengths.
- C6 trips: 0 not proved, 0 overlapping loops unverified.
- C6 spans: 52,802 ends proved within their unit's declared span, 0 not compared, 0 not proved. 424 of
  them hold at the point only.
- L1, L2 and L3 as before.

The report-only listing of 20 October had left 21 C5, 282 C6 span and 7 C6 trip items open. Three rules
close the last C6 items at the point:
- an end whose remainders by a literal k only make it larger is bounded with each remainder at k - 1
  (the word walk's `(10*u1 + q27) % 2048`);
- a clocked loop's starts after its base are proved at the point;
- a loop of at most one trip is read at its only index (the tail multiplication `for t1 < numMults % 2`).

The cases are in `compiler/test/c5_at_point.ml`, `c6_at_point.ml` and `sysc_lin_fact_atoms.ml`.

**Not used.** The same compile with `fact-contexts` and `normal-keys` (at `735c8f8b`, where
`normal-keys` still held the opaque keys) instead of `opaque-keys` also admits its listing, but that listing is a different one (md5 `9e6fcc8b`). It times the word walk's
trips in `bvRecycled` by five times the sum at the largest index, where the installed listing reads
each trip's sum. It has no VM verdict and is not installed.
