# PSSPC implementation stages

**Full-stack implementation milestone completion: 62.5% (5/8), as of
26 October 2026; change since 19 October: +25 percentage points (milestones 7 and 6).** See the [shared completion rubric and remaining milestones](../../Reports/Validation.md#completion-percentage).
This is the overall audit status, not this component's proof coverage or a time estimate.

**21 October 2026: the PSSPC stages are installed at the audit root.**
[`Beverland2022.qppm`](../../../Beverland2022.qppm/sources) is the data-axis stage of
`prepare_beverland_psspc --materialize-boundaries --data-axis-synthesis --external-ccz` (195,674 bytes,
SHA256 `c67607f0…`, [report](../../Reports/PSSPC.json)): every Toffoli calls the four-T Jones helper, as the
paper counts four T states per Toffoli (Eq. 9), and rotations are table-driven (owner decision of
20 October). [`Beverland2022.qec`](../../../Beverland2022.qec/sources) is its QEC on the two-tile codes of this
folder (12,201,589 bytes, SHA256 `34d68c8a…`): 0 CCZ-type requests and 10,921,505,308 T states, four per
source Toffoli plus 8,652,324 for the readout's rotations. The generic root stages and this folder's
`Beverland2022.qppm` and `Beverland2022.qec` are removed; the sections below describe them as they were.
Runtime and success rows: [Resource/Runtime](../../Runtime/README.md).

The [19 October public-source follow-up](../../Reports/Validation.md#public-implementation-follow-up-19-october-2026) retains the missing original Rust/QIR trace and exact defaults explicitly; the published bitcode link did not yield an implementation.

These stages are generated from the complete authored
[Beverland source](../../../Beverland2022.prog), using its GE2021 arithmetic imports.
They are a partial implementation of the transformations in
[Appendix D of 2211.07629v1](https://arxiv.org/html/2211.07629v1#A4).
They retain unresolved Clifford operations as executable operations. They do not
reproduce the paper's complete PSSPC schedule or two-tile data-block packing.

The shared frame pass now removes a redundant CX into a target just measured
in X and corrected to `|+>`. It preserves the returned measurement and original
guarded correction in the actual recursive QROM helper. Complete source
generation and exact regeneration pass: 1,769,793 bytes, MD5
`c66ca6e4ce9baa494e80b86624514974`. The whole-source quarter inventory decreases
from 76 to 73 sites in 13 bodies; QROM alone decreases from 21 to 18.

The standard QEC compiler's existing `--opt reset-read` recognizes the
transported reset ordering `measure X; conditional Z; H`. It emits the existing
destructive X read, zero preparation and decode, retaining source outcomes for
later feedback. The complete installed QPPM now compiles with this option,
`--opt fuse-hcxh --opt fuse-cx --opt fuse-cz --opt fuse-h` in 8.432026 seconds,
producing the installed 8,286,107-byte QEC with exit 0 and parser readback.
Reported CX24/CZ6/H4/reset6 selection events include allocation retries and are
not executed gate counts; three reset applications have proved separation
obligations. Existing CNOT, CZ and Hadamard lattice-surgery protocols replace
recognized quarter sequences. File size is not a physical resource estimate.
The QEC carries requirements on 43 gadgets and 33 readable entry clauses. The QPPM's 73
static quarter sites and the QEC's 126 layout obligations remain. This protocol
selection does not complete fast-block packing or supply the missing machine
services. See [the compiler receipt](../../Reports/DirectCompiler.log).

The new rule requires distinct unselected data operands and six distinct,
unobserved private CX records. It rejects unsupported record effects and is
disabled inside loops, where a later trip could observe a deleted outcome.
The existing coherent-branch harness checks retained outcomes and spectators.
Splitting the final correction could expose a fourth reset-read, but its
admission check does not receive QROM's `d != 0` branch fact. That opportunity
is deferred: the installed stage retains the combined correction frame and
the existing reset-read check and source preconditions are unchanged.

The opt-in `--external-ccz` route recognizes the ordinary source compiler's
seven-injection CCZ cores and replaces each with one external synthesis helper.
It prepares three private synthesis qubits in `|+>`, measures their individual
Z parities with the three data wires, and corrects the copied bits on the
synthesis qubits. It applies CCZ there as H, the existing Jones four-T Toffoli
helper, then H. Finally, X readouts select Pauli Z corrections on the data.
All non-Pauli synthesis takes place on private ancillas. The actual emitted
Jones body is reused with disjoint private ancilla and record addresses; no
CCZ factory or new service syntax is assumed.

Each recognized CCZ uses four T states and three data/synthesis parity
measurements. This does **not** establish three total logical timesteps: the
helper also executes synthesis and ancilla readouts. The paper's assumption
that synthesis takes no additional time still requires a physical schedule.
The recognizer checks unselected Z axes, private measurement records, prior
writes and name collisions. Its input remains compiler-generated P6 capsules;
it is not an equivalence checker for arbitrary hand-authored shared records.

Other T capsules retain the existing one-T external helper. Existing call
scoping allocates every helper's private ancillas and records. The default
without `--external-ccz` remains a separate comparison route.

The actual recycled-register feedback also contains a symbolic-angle rotation.
After frame transport, the compiler moves that request into an external helper:
prepare a synthesis qubit in `|+>`, measure its joint parity with the data Pauli,
apply the requested rotation or its inverse to the synthesis qubit according to
that outcome, then measure it in X and apply the data Pauli correction. The two
branches retain the requested exponent and opposite rotation signs. With
`--scoped-synthesis`, each branch executes the existing certified Clifford/T
word policy in one ordered symbolic position loop. Existing arithmetic
expressions select its constant word data; no new table input or syntax is
introduced. The wrapper owns `anc[0..1]` and `m[0..3]`; primitive temporaries
use `anc[2..4]` and `m[4..9]`. Their actual primitive resources replace the opaque
service estimate. The ordinary resource counter conservatively adds alternative
items and mutually exclusive branches, so this is not the paper's sampled-trace
resource count.

The shared allocator now preserves a literal imported ancilla slot when all
preparations in the loop are provably disjoint. It reuses actual preparation
widths, retains the original allocation depth and treats symbolic addresses,
overlap and port-writing/unknown calls conservatively. Both allocation paths
have positive, negative and lifetime tests. The existing whole-namespace Lean
effect theorem does not certify this finer admission rule or the new selector
traversal; those proof obligations remain open. The ordinary opaque synthesis
path still explicitly refuses a private-ancilla operand.

Depths zero and greater than 32 truncate exactly as in the existing word policy.
The source synthesis/truncation error obligation remains necessary. Physical
services and fast-block placement remain open. Jones's primitive certificate
and bounded branch tests do not certify this complete OCaml recognition,
relocation and composition traversal.

The shared `Pbc_frame` pass then transports compile-time Clifford frames through
measurements, Pauli corrections, known single-rotation calls, and the exact generated
CCZ helper. For CCZ it conjugates all three commuting Pauli axes. A negative axis
reverses its synthesis-copy condition; the final unsigned Pauli differs only by
an outcome-global sign. Three generated variants use explicit support-wire
parameters, disjoint private scopes and the unchanged four-T Jones body.
Recognition compares the exact helper modulo the compiler's existing sequence
normalization. It refuses unknown helpers, selectors, unresolved wire separation
and noncommuting axes, and chooses fresh names across declarations and calls.
The pass uses the existing
signed Pauli algebra and only proven wire separations, including unconditional
inequalities parsed from the existing source contracts. Unknown aliases, general
calls, and final quantum interfaces materialize the frame. Conditional frames are
not discarded. The transformation introduces no language syntax or machine defaults.
At materialization, the shared signed-conjugation check first recovers any
complete Pauli frame, including its signs. Otherwise, the existing Clifford
merger combines equal rotations while retaining their Pauli corrections and
distinct surviving private capsules. Unresolved aliases and non-Pauli frames
retain the conservative materialization path. Loop
and branch inequalities are used only in their valid scope; shadowed loop facts
are removed. Materialization can expose a quarter/Pauli combination that the
same pass can simplify further. The driver therefore accepts another pass only
when its existing static quarter count strictly decreases, reusing the same
transport registry. It discards equal-count candidate AST changes; this is a
bounded improvement procedure, not a claim of reaching an AST fixed point.
Quantum output frames are retained and recursive calls are not expanded.
The installed four-T route now retains 73 sites, down from 76 before corrected-X
CX elimination, 84 at the known-CCZ-transport checkpoint and 90 before that. The previous comparison route
without external CCZ had 84 sites; its current exact count is not used as the
installed result.

The current source has four recognized seven-T CCZ cores and one symbolic
feedback rotation site. With both options enabled, it has no separately
delegated T sites: the four CCZ helpers each use four T states. Its transformed
bodies retain 73 static data-quarter sites in 13 bodies. These are syntactic
sites, not executed RSA gate counts. The machine-readable inventory is [PSSPC.json](../../Reports/PSSPC.json).
Strict mode refuses to write a stage while this remainder is nonzero. The checked
stages here use the explicit `--materialize-boundaries` mode.
The current harness checks QROM at most 18, a whole-source improvement below 76,
and retained refusal;
the retained CLI
strict-refusal log records the previous 90-quarter checkpoint.
The report also records the expanded source and generated QPPM byte fingerprints;
these identify the artifacts and are not semantic or resource certificates.
The report identifies the bodies responsible for every materialization boundary.
The current four-T route reports one call boundary in `unaryQROMSegCoh`,
one unresolved symbolic separation in `powerProduct`, and 18 region exits
(previously 19). `cuccaroMAJ`, `powerProduct` and `unaryQROMSegCoh` each accept
two passes; all other bodies accept one. Their final remainders are four, six
and 18 sites respectively. Recursive calls are preserved; boundary counters
are pass events, not removed calls. The report's top-level
frame events describe each body's final accepted pass: 72 absorbed capsules,
61 materialized and 11 eliminated. Separate cumulative events are 102, 85 and
17; these revisit capsules across accepted
passes and are not a final circuit inventory. Elimination may retain a Pauli
correction. Recursive unary-QROM and conditional/global frame transport remain
open.

| Evidence | Result and boundary |
|---|---|
| [Frame and helper tests](../../Reports/PSSPCTests.log) | 51,738 checks pass, including corrected-X CX elimination with coherent spectators and retained outcomes, alias/selector/record-observer refusals and cross-trip controls; existing signed CCZ, frame, synthesis and allocator cases remain |
| [Actual-source generation](../../Reports/PSSPCGeneration.log) | Complete parametric source transformed and parsed; 1,769,793 bytes, MD5 `c66ca6e4ce9baa494e80b86624514974`; unresolved operations retained |
| [Exact QPPM regeneration](../../Reports/PSSPCCheck.log) | Passes on the current corrected-X CX source: the shared stage reader confirms byte-identical generated QPPM |
| [QEC generation and parser readback](../../Reports/PSSPCQec.log) | Passes with exit 0 in 8.432026 seconds: 8,286,107 bytes, 48 source gadgets including the entry, 43 carrying requirements, 126 layout obligations and 33 readable entry clauses. Existing Clifford fusions report CX24/CZ6/H4/reset6 selection events including retries; three reset applications have three proved separation obligations. Complete emitted output is parsed before installation; no second QEC regeneration was run. Seven unique rich source-predicate projection gaps and the conditional/AutoCCZ L4/L5 proof boundary remain |
| [Entry-contract tests](../../Reports/EntryContractTests.log) | Both allocation paths preserve exact expanded System IR and resource totals on preparation, record overwrite, parity, nested placement and zero/one/multiple loop trips; invalid contract scopes are refused |
| [Public-input probe and historical negative control](../../Reports/PublicRequires.log) | Six public or derived inputs gave 61 holds, zero failures and 256 undecidable conditions on the earlier QEC identified in the probe receipt; this probe was not rerun on the current stage. The previous checkpoint's control changed only `bits` to 2047 and failed two carried requirements |
| [Historical System lowering](../../Reports/PSSPCSystemRefusal.log) | Direct `qec_sys_staged` at `ac6e412b` refused the published machine declaration because `react` was missing, before point admission or scheduling. That machine declaration is unchanged; [validation](../../Reports/Validation.md) records subsequent preflight runs. No system listing or VM verdict exists |

The tests check the implemented transformation; they are not a Lean proof of the
OCaml traversal or a discharge of the QEC obligations. Existing
`FrameConjugation.lean` supplies general matrix identities, with its rotation-sign
convention distinguished from the compiler IR in the implementation and tests.
The generated helper contracts are unspecified until their semantic certificates
are connected. Ordinary distance-13 surface lowering does not realize the paper's
fast-block geometry or establish its qubit/time point.
QEC has no program-level `requires` slot. The opt-in `--entry-contract` pass
therefore moves the unchanged program body into one ordinary zero-argument
gadget, called once at identity placement, and copies its source specification.
The existing requirement projection carries 33 readable clauses on that gadget,
including the canonical inverse and exponent-offset bounds. The original source
specification also remains available to layout analysis. This closes the carrier
gap for the readable subset without new syntax; it does not prove the clauses.
Exact expanded-IR and resource tests cover both lowering paths. The wrapper adds
a call/fuel level; a general Lean refinement proof has not been added.
Bounded quantification is supported by the existing requirement language. The
seven missing table predicates instead involve richer arithmetic and definitions
that the current projection does not transport. Global layout obligations are
copied onto gadgets, but this does not carry unreadable source assumptions. A
complete audit must retain, separately certify, or explicitly leave open each
such assumption before admission.

[Appendix D, footnote 4](https://arxiv.org/html/2211.07629v1#footnote4) says the
resource estimator chooses measurement outcomes to make dynamic layers explicit.
The selected outcome trace and original Rust/QIR implementation are not provided
by the pinned public sample. The audit preserves symbolic inputs and does not
invent either. Completing the full PSSPC lane requires justified global transport
across the instantiated calls and loops, scheduling the executed synthesis
protocols, the two-tile packing/surgery realization, and the missing
classical and routing service inputs.

From the repository root, after building the named OCaml executables:

```text
beverland_psspc_cases.exe
prepare_beverland_psspc.exe FormalRV/Audit/Beverland2022/Beverland2022.prog --materialize-boundaries --data-axis-synthesis --external-ccz -o FormalRV/Audit/Beverland2022/Beverland2022.qppm --report FormalRV/Audit/Beverland2022/Resource/Reports/PSSPC.json
prepare_qec.exe FormalRV/Audit/Beverland2022/Beverland2022.qppm --closed-program --specialize bits=2048 --specialize wExp=5 --specialize wMul=5 --code surface --distance 13 --codes-from FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/TwoQubitSurface13.codes --layout FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/TwoQubitSurface13.layout --requires --entry-contract --opt synth-rotations --opt reset-read --opt fuse-hcxh --opt fuse-cx --opt fuse-cz --opt fuse-h --opt clone-by-value --opt site-bounds --opt reset-read-transported -o FormalRV/Audit/Beverland2022/Beverland2022.qec
```

The stage was generated by the compiler of `codex/audit-logical-checkpoint`, whose behaviour the last two options name (joined md5 `006ef1ff`, 12,201,589 bytes; 73 minutes; byte for byte again on that branch's compiler with the options). The merge with main of 26 October 2026 keeps main's `Nat_inequality` (owner decision: main's tools), without the finite prover the layout proofs of this recipe used, and the merged compiler refuses the recipe (`bvRecycled`'s calls do not lower). The installed stage is kept as generated (`Resource/Reports/ArtifactIdentity.json`).

All program stages use the shared folder reader/writer. The authored source is not
edited by this transformation; it writes the root stages.

## Bounded source lookup expansion

The optional `prepare_beverland_psspc --expand-qrom` route reuses `Map_inline`
before P6 allocation. It admits `wExp=5` and `wMul=5` only from the original
entry's unconditional equality clauses, giving the existing QROM a depth-10
bound. It expands the selected wrapper path and generates one reusable lookup
helper at that depth through the same inliner. Both entry call sites retain calls
to this helper, giving P6 a separate private allocation scope for its tree.
The helper keeps every original formal and width expression. Its body specializes
only the admitted recursion depth; other formals and ambient globals remain
symbolic. Its complete original specification is copied and strengthened by
`d = 10`; missing or ambiguous specifications refuse. Entry-only equalities do
not become assumptions inside the helper.

The shared traversal prunes only closed source guards. A repeated recursive
call must have a strictly smaller literal depth; unknown depths, unsupported
recursion, non-affine outlined placements and node-cap exhaustion refuse.
Source register/record substitution and fresh binders use the existing inliner;
private PPM records are allocated afterward by the ordinary compiler.
Earlier runs expanded both trees directly into the entry body and exceeded the
memory cap; those receipts describe the preceding implementation. The reusable
helper route passes focused checks and preserves the default stage exactly.
Before the node-sharing change below, its actual depth-10 helper exceeds the
4 GiB cap in P6 after 11.5899307
seconds (4,379,414,528 sampled bytes), before entry compilation. It emits no
expanded stage. The `BeverlandOutlined` receipts in the audit scratch directory
and the validation record retain this outcome.

Generic declarations and all original specifications remain in place. The
report separately inventories distinct bodies reachable from the same expanded
entry before and after the frame pass. Those inventories are not dynamic RSA
counts and cannot be compared directly with the unexpanded 73-site declaration
inventory. This is an implementation route under validation; no full PSSPC,
packing, System or resource-VM completion is inferred. Missing original
algorithm parameters and machine-service inputs remain explicit. Overall
completion remains **37.5% (3/8), change 0 percentage points**.

### P6 empty-branch cursor fix

The earlier directly expanded source reaches P6 allocation after P3/P4/P5 complete in
0.016/0.031/0.000 CPU seconds. P6 then exceeds the bounded 4 GiB monitor.
Its 2,048 lookup leaves contain a scalar conditional with an empty else arm.
The preceding allocator joined both resource cursors as
`cx + (cy - incoming)`, even when the empty arm allocates nothing, retaining
repeated symbolic prefixes in the ancilla cursor.

The user-authorized change is limited to `Pass_alloc.barrier`'s existing `Ite` case
in `compiler/lib/prog_to_qppm/pass_alloc.ml`. Preserve both emitted branches
and their order, but choose the nonempty arm's final cursor when the other
input template list is exactly empty: `x=[] -> cy`, `y=[] -> cx`. Otherwise
retain the current cursor join unchanged. This uses the zero allocation of an
empty template; it does not infer a branch condition, remove a runtime branch,
alter a measurement, or change syntax. Existing source/allocation tests and the
same bounded full-source run exercise the change; successful component checks do not establish full-source completion.

The user authorized this narrow change on 18 October 2026 despite the other
session's allocator claim. The existing pipeline/allocation harnesses and the
64-conditional source regression pass. After this fix, the installed default
PSSPC stage still regenerates byte-for-byte; no generated stage was overwritten.
The earlier directly expanded retry still exceeds 4 GiB inside P6 after 11.4959601
seconds, without QPPM or QEC. The fix alone is insufficient for that workload;
the outlined-helper improvements below advance beyond P6. Compiler stage timing wrappers reuse `Compile_profile`
and are off by default.
Completion remains **37.5% (3/8), change 0 percentage points**.

### Shared resource-expression nodes

`Prog.fold_e` retains all original folding rules and reuses unchanged immutable
Add/Sub/Mul nodes. The actual capsule record-prefix regression, existing
allocation tests and default exact PSSPC regeneration pass. No cache or new
syntax is introduced. With this change the real outlined depth-10 helper
finishes P6 in 3.516 CPU seconds and the entry also finishes P6. The subsequent
intermediate assembly reaches the 120-second cap at 663,908,352 sampled bytes;
`BeverlandNodeReuse` records no expanded output. Full PSSPC completion remains
open, with **37.5% (3/8), change 0 percentage points** overall.

The expanded route now hands compiled bodies directly to PSSPC using the
existing `qppm_file` type and canonical contracts; only new helper requirement
rows are appended. Final ordinary resource assembly/readback remains required.
The manageable serialization-equivalence fixture and default exact regeneration
pass. The full-source `BeverlandDirectAst` retry passes P6 but exceeds 4 GiB inside
PSSPC after 19.9805087 seconds, before final assembly; no expanded artifact is
emitted. See the validation record for fingerprints and subsequent outcomes.

The CCZ/T delegation walkers now normalize each sequence once and reuse its
remaining suffix, retaining normalization of nested bodies and all existing
recognition/private-record checks. Focused sequence-shape and source tests pass;
the existing PSSPC suite passes 51,798 checks and default exact regeneration
still preserves the installed 73-quarter stage. The final `BeverlandSpine` run
completes helper P6 in 2.891 CPU seconds and both delegation passes. It then
reaches the 4 GiB cap in the outlined helper's Clifford-frame pass after
84.7210296 wall seconds (4,380,270,592 peak sampled bytes). It emits no expanded
QPPM or result JSON. Final assembly and downstream compilation remain untested
for this route. Exact command, binary fingerprint and limits are in the
[validation record](../../Reports/Validation.md#bounded-qrom-source-expansion-18-october-2026).
Completion remains **37.5% (3/8), change 0 percentage points**.

The same sequence-reuse change now applies to the shared frame pass and its
quarter inventory, preserving nested scopes and private-record liveness checks.
The existing PSSPC suite passes 51,815 checks and the default artifact remains
byte-identical. The subsequent `BeverlandFrameSpine` full-source run completes
the outlined helper's frame pass in 195.953 CPU seconds and finishes the entire
PSSPC transformation. Final ordinary assembly then reaches the 600-second wall
limit (600.2827342 seconds, 2,499,260,416 peak sampled bytes), before producing
an expanded stage. This advances beyond the prior frame memory failure;
final assembly/readback and downstream compilation remain open. The validation
record retains its exact executable fingerprint and monitor settings.

`--canon` now exposes the existing `Canon_emit`/`Canon_service` path in this
adapter. The ordinary compiler uses it for generated body expressions and
derived specification columns/widths; it applies during initial source
compilation as well as final emission. Default behavior remains unchanged,
and the report records `canonical_expression_spelling`. The actual unexpanded
canonical smoke passes ordinary parser readback at 1,664,210 bytes and retains
the same 73-quarter inventory. It is scratch evidence, not a replacement of
the installed default artifact or a full PSSPC result. No new syntax or
assumed machine inputs are introduced.

The first expanded canonical attempt, `BeverlandFrameCanon`, finishes the
transformation but reaches the 600-second limit during final assembly:
600.3765595 wall seconds and 918,032,384 bytes peak combined compiler/service
memory. No expanded QPPM or result JSON is produced. That executable contains
an intermediate arithmetic-checker revision, so this is diagnostic evidence,
not a result reproducible from the final committed sources. The timing cannot
be attributed to canonical spelling alone. Completion remains **37.5% (3/8),
change 0 percentage points**.

## Latest expanded-source terminal run (19 October 2026)

The unchanged executable is given a longer fixed budget in `BeverlandLongCanon`.
The full outlined PSSPC transformation completes, with the actual depth-10
frame pass taking **181.844 CPU seconds**, but final ordinary `Progc.assemble`
reaches the **3,600-second wall cap** before emitting an artifact. Final parser
readback is not reached. There is no expanded QPPM, report JSON or new
expanded-source QEC/System/VM result; the installed default stages are unchanged.

The monitor records **3,600.2759985 wall seconds**, **3,506.703125 compiler CPU
seconds**, **58.234375 normalizer CPU seconds**, and **3,237,249,024 bytes** peak
combined sampled working set. The fixed **4,294,967,296-byte** combined working
memory cap is not reached. Monitor verdict 124/native exit -1 records wall-cap
termination; the supervisor closes both owned processes and exits 0. This is
neither a natural compiler refusal nor a user or assistant-directed early stop.
The run spans `2026-10-19T04:20:57.6579574-07:00` to
`2026-10-19T05:20:57.9141554-07:00`.

Reproduction command from the isolated worktree, with `FORMALRV_PROFILE=1`:

```text
compiler/_build_audit_fullstack_20261018/default/analysis/system_sensitivity/prepare_beverland_psspc.exe FormalRV/Audit/Beverland2022/Beverland2022.prog --canon --scoped-synthesis --external-ccz --materialize-boundaries --expand-qrom --report compiler/_scratch/audit-continuation-20261017/BeverlandLongCanon.json -o compiler/_scratch/audit-continuation-20261017/BeverlandLongCanon.qppm
```

The host launch revision is `abb7a18e42db1ca11db7081c49183e297ba6c721`, but the
existing executable is compatible with recorded compiler revision
`fcbb931ef4e0a2c167c2cff26d84b81d636ec2db`. It was **not rebuilt from the host
launch tree**. The seven recorded source fingerprints are verified against
that compatible revision; this is not a whole-repository source manifest.
Executable and normalizer hashes match before and after the run:

| Input or executable | SHA256 |
|---|---|
| `prepare_beverland_psspc.exe` | `1ac3460ceb3228c674cf6c9328a3e054b0242a16e6e25cb827aa97d4ab3655c9` |
| `.lake/build/bin/nexpr_canon.exe` | `04ac9e446e1a807da36ba76f475dee49ef7dd247e8f3da66ace0c83218aaff99` |
| Shared-reader authored entry, `Beverland2022.prog` | `1f7c577b36b26e1c28ca6c04547e50de23c140dccefc8c37c0369e33247172c4` |

The authored entry is 8,001 bytes and imports GE arithmetic; this byte count
does not describe the entire imported source closure. Full evidence remains in
`compiler/_scratch/audit-continuation-20261017/BeverlandLongCanon.monitor.json`,
`.stdout.log` and `.trace.log`. The frozen Pinnacle production run executes in
parallel, with documentation and read-only evidence work also occurring. No
OCaml build/test, production dependency edit or pending assembler patch is
applied during this run. Later documentation commits do not alter launch
provenance. Timings are diagnostic, not a controlled comparative benchmark.
Completion remains **37.5% (3/8), change 0 percentage points**.

## Proposed final-assembly follow-up (not implemented)

The historical `BeverlandFinalCanon` attempt is tied to committed compiler
`fcbb931e`. Default exact regeneration passes in 2.4413664 seconds. The full
expanded transformation finishes (outlined frame: 191.484 CPU seconds), but
final assembly reaches 1,200.6664879 wall seconds with 1,397,616,640 bytes peak
combined memory and emits no expanded QPPM or result JSON. The validation
record contains executable/source provenance and exact monitor results.
The later one-hour attempt above uses that same executable and also ends
inside final assembly; neither run identifies a dominant assembly subphase.
Completion remains **37.5% (3/8), change 0 percentage points**.

The expanded source reaches the ordinary `Progc.assemble` path after its
transformation. The existing profiler does not identify the subphase consuming
the remaining time. `compiler/lib/prog_to_qppm/progc.ml` is claimed by another
session in the code map, so the following narrow changes require coordination.
This proposal changes no syntax, resource rule or required admission step.

1. Use the existing `Compile_profile.stage` markers around memo construction,
   program/unit counting, the library-emptiness render, continuity calculation,
   per-gadget rendering, specification rendering and final joining. Retain the
   existing profiler switch and exact execution order; add no second assembler.
2. Reuse each gadget's already-computed final-memo counts from the `units` list
   when emitting its resource specification. The current assembler computes
   those same counts twice with the same memo. Do not substitute a stored
   `build_memo` entry: recursive entries represent bounded unrollings and need
   not equal a further `counts_with` call on that final memo.
3. Preserve recursive/ceiling labels, synthesis-error accounting, inherited
   specifications and mandatory parser readback. Compare the existing default
   artifact exactly, then run the actual expanded source once with profiling.
   Any further optimization must follow the measured subphase.

The raw program is also rendered once to test whether it is empty and later
rendered for output. This is a candidate for measurement, not evidence that
rendering dominates. The existing normalizer cannot simplify that first raw
render. No complete expanded artifact or full-paper VM result is inferred.

An exact local patch is prepared on 19 October as
`compiler/_scratch/audit-continuation-20261017/BeverlandAssembly.pending.patch`.
It targets `progc.ml` SHA256
`f02b195b2b2b6a85966d7f68a5618ccbebf98a0f3d264dfdfbc1c5ee780c7657`;
the production file is unchanged. Independent read-only review finds no
correctness blocker in retaining each final `counts_with` result for its
unit and specification or in the existing profiling wrappers. Count trees
may remain live longer, so neither runtime nor memory improvement is claimed.
The patch is **unapplied, unbuilt and untested** pending shared-file
coordination. Before applying it, reconcile the target revision and preserve
any other session's changes. Completion remains **37.5% (3/8), change 0 points**.

## Implemented two-qubit surface patch (19 October 2026)

[TwoQubitSurface13.codes](TwoQubitSurface13.codes) is an OCaml-generated
`[[338,2,13]]` declaration with 336 independent stabilizers and two logical
X/Z pairs. It implements the six-boundary, width-`2d` construction in
[Litinski Appendix A, Figure 37](https://arxiv.org/pdf/1808.02892v3), which
supplies the surface-patch geometry used for the two-qubit encoding in
[Beverland Figure 6 and Appendix D](https://arxiv.org/html/2211.07629v1#A4).
The optional width-`2d-1` variant is not selected. The distance is the paper's
stated parameter; the algebra checks below do not independently prove distance
or noisy fault tolerance.

The constructor is `Code.two_qubit_surface`, beside the unchanged
`Code.rotated_surface`. It reuses signed Pauli rows and the existing declaration
printer/parser. Data vertex `(x,y)` is numbered `2*d*y+x`, with coordinates
growing right/down. Our logical pair 0 uses X on the top-right boundary and Z
on the top-left; pair 1 uses X on the bottom-right and Z on the bottom-left.
Left vertical X equals X0*X1 modulo signed stabilizers, and right vertical Z
equals Z0*Z1. The explicit labels, including this coordinate convention, are
checked; no disconnected one-qubit patch or small regression code is substituted.

At d=13, 338 counts **data qubits**. The 336 check rows, extraction ancillas,
routing space and measurement corridor are distinct resource quantities.
The declaration alone does not establish the paper's two-tile physical capacity
or its one-logical-step arbitrary-Pauli measurement schedule.

[TwoQubitSurface13.layout](TwoQubitSurface13.layout) maps the unchanged source's
`q:ctrl+1` data register to this family. Existing `Code_layout.place` maps wire
`w` to block `w/2` and logical index `w%2`, allowing a final partial block.
This is a logical packing declaration, not a spatial fast-block layout.
The ordinary `--code surface --distance 13` option continues to select the
single-logical family for private synthesis ancillas. No new program syntax,
registry default, source parameter or machine-service value is introduced.

The existing `general_code` suite passes its 44 controls and 42 added checks:
actual d3/d5/d13 rank and logical algebra, exact Figure-37 d5 boundary supports,
signed boundary products, serializer/parser equality and malformed-boundary,
wrong-logical, unsupported-distance and overflow refusals. Independent review
finds no blocker. The test-only build takes 32.2334787 seconds; the suite and
catalog export exit normally in 1.3441678 monitored wall seconds. These run
concurrently with the frozen Pinnacle compiler, so timings are diagnostic.
The production driver is not rebuilt by this constructor/test change.

Reproduce the catalog with the existing test/export entry point:

```text
compiler/_build_audit_fullstack_20261018/default/test/general_code.exe --export-two-qubit-surface 13 FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/TwoQubitSurface13.codes
```

The installed catalog is copied byte-for-byte from that OCaml export in
`compiler/_scratch/audit-continuation-20261017/LitinskiTwoQubit13.codes`:
11,983 bytes, SHA256 `08d5d3577d5c05d79238e93b588230dba7a1c22e948d756d5f3b876d5d60d7be`.
The authored layout SHA256 is
`f928a8352ac996561038f5b8798bc1b608aafd4c8ac91de16d11e9016e656135`.
`LitinskiTwoQubitTests.run.json`, stdout/stderr logs and
`LitinskiTwoQubitBuild.log` retain exact commands and source/binary fingerprints.
The current full-source compiler attempt and remaining boundaries are recorded
in [Validation.md](../../Reports/Validation.md).

Full fast-block execution still needs the connected measurement-ancilla region
and a local extraction schedule, complete PSSPC frame elimination, the original
instance parameters/trace and machine services. Reuse `Local_plan` and the
existing `SPart`/`SSystem` machinery for those protocols. Generic surgery and
capacity-based routing alone do not establish planar geometry or paper timing.
Completion remains **37.5% (3/8), change 0 percentage points**.


## Call-only helper placement repair (19 October 2026)

The public-size full-source attempt still refused the unshifted `relocAdder`
call in `geFoldOne`. Existing `Site_facts` only proposed bounds from direct
wire accesses, so the call-only runway wrappers had no candidates even when
all their call sites lay in the actual specialized empty loops.

The shared inference now reuses `Data_footprint` endpoints to propose bounds
for call-only wrappers. Every candidate must hold at every reachable call site.
For a literal empty range, the existing arithmetic prover may certify a
contradiction from renamed trip facts; that proof is cached per site. Arity and
ambient-name checks remain required. Unknown footprints, missing program roots
and unreachable helpers provide no facts. This changes no syntax, source loops,
write summaries, helper contracts or lowering rules. The inferred facts are
whole-program call-context facts, not standalone helper-contract certificates.

The existing `multicode_layout` suite passes in 1.281 seconds, including new
forward/reverse empty-loop cases and live-call, library, scope, arity, recursion
and private-bound-name controls. The test-only build passes; its total wall time was not measured.
Its actual-source mode reads the unchanged installed PSSPC program through
`Artifact_io`, uses the existing closed projection and `bits=2048` specialization,
and selects ordinary surface-13 private ancillas with the genuine two-qubit Data
layout. It passes in 30.832 seconds: `geFoldOne` and `geUnfoldOne` have known
51/52-term footprints, retain their empty-loop callers and each obtain 28 proved
call-context facts. Both exact calls to `relocAdder` now place in Data. This is
focused placement evidence; no complete QEC, System or VM artifact is emitted.

```text
compiler/_build_audit_fullstack_20261018/default/test/multicode_layout.exe --beverland-sites FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/Beverland2022.qppm FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/TwoQubitSurface13.codes FormalRV/Audit/Beverland2022/Resource/Inputs/PSSPC/TwoQubitSurface13.layout
```

The actual-source and suite logs are `BeverlandEmptySitesActual.log` and
`BeverlandEmptySitesTests.log` in the existing audit scratch directory. Exact
measured durations are 1.2806707 seconds for the suite and 30.8324683 seconds
for the actual-source mode;
`FORMALRV_PROFILE=1 FORMALRV_SITE_FACTS_LOG=1` is enabled for the actual-source
mode. Source SHA256 (`site_facts.ml`):
`d87d13fa25cabfc07052fff66910682ac9b45638d176e9623d3220d8a95458a8`;
test-source SHA256:
`a0136818b40f76c318bc50255217e30a495b82239ac5f000e961fc1259204039`. Test
executable SHA256 is
`245cdc7363cac318c986522873abadea88cc245754bed04b33be74820b57498f`.
Independent review finds no material blocker. The live Pinnacle driver retains
its original executable hash. Tests and source edits run concurrently with it;
timings are diagnostic. The subsequent complete-source results and next
refusals are recorded in [Validation.md](../../Reports/Validation.md).
Completion remains **37.5% (3/8), change 0 percentage points**.


## Approved negated-condition repair (19 October 2026)

The complete `--opt clone-by-value` attempt reaches an existing-construct bug
before placement: `Split_residues.addr_exprs` omits `CondNot` and raises a
pattern-match failure. No existing earlier normalization option safely removes
the negative guards around these measurement/rotation bodies. The source uses
already-supported syntax; changing that syntax is unnecessary.

The installed repair is confined to existing traversal behavior:

1. Visit a `CondNot` body in `addr_exprs`, `window_sites.has_candidate`,
   `window_sites.go`, `calls`, and `relevance.window_loops`, just as for `Cond`.
2. In `apply.body`, reuse `Qppm_ast.map_exprs` to specialize the record index
   and reconstruct `CondNot` around the recursively rewritten body. Preserve
   negative polarity, local scope, order, limits and all source contracts.
3. Extend the existing OCaml trace interpreter with the corresponding negative
   record branch and extend its existing split-residue suite with both record
   outcomes, nested calls, address-relevant loops and window relevance. No
   second interpreter or Python checker is introduced.

The coordinated paths are `compiler/lib/qppm_passes/split_residues.ml`,
`compiler/test/qppm_oracle.ml`, and `compiler/test/split_residues.ml`. All are
claimed by the existing surgery-pass lane in `docs/codemap/owners.json`.
The user separately approved this three-file change on 19 October 2026.
All target fingerprints matched before the prepared patch was applied. The
existing focused test suites build and pass, and independent review confirms
that the applied diff matches the approved patch exactly. The next step at that checkpoint was the
actual full-source compiler command with unchanged inputs and caps. That run
now confirms the CondNot crash is gone and stops on an IfLt index-substitution
boundary; see the latest result in [Validation.md](../../Reports/Validation.md).

The concrete diff is retained as
`compiler/_scratch/audit-continuation-20261017/BeverlandNegativeGuards.pending.patch`.
It is 8,572 bytes, SHA256
`1592925b1049eeffe8ce5f4e162efc05f5288c17224d842c631ff09f4ded7342`;
`git apply --check` passed against the pre-application targets. Target SHA256
values before application were:

- `compiler/lib/qppm_passes/split_residues.ml`:
  `421b75bf484ba78b52c3374e6445f105ed9ff0e1d2b0c5b42e5994f67807c5a7`.
- `compiler/test/qppm_oracle.ml`:
  `6b7d0e49f7bede8e67ebf2552932bcd633255b6a0e565a2d09db422f3c29bd5`.
- `compiler/test/split_residues.ml`:
  `a74ee52cbd05af14ad54cb993388687fe1cbf8df75c4a1b00bfcba88f6577327`.

The local-scope regression uses a separate constant-index guard so that valid
residue unrolling from the separate modulus-index fixture does not obscure the
scope property being checked. Trace fixtures use the existing interpreter;
the local-scope fixture is structurally inspected, not executed with its unread
record. The test-only build passes in 7.4527738 wall seconds. The complete
existing `split_residues` suite passes in 0.5926537 seconds; the other existing
consumer of the shared oracle, `qppm_specialize`, passes in 0.4968852 seconds.
No production driver is rebuilt by these test targets. Logs are
`BeverlandNegativeGuardsTestsBuild.log`,
`BeverlandNegativeGuards-split_residues.log` and
`BeverlandNegativeGuards-qppm_specialize.log` in the existing scratch directory.
Independent applied-diff review finds no material concern. Pre-edit and
pre-commit duplication checks pass all ten categories. These tests verify the
repair's bounded regression cases, not full-paper compilation or semantics.

Installed source SHA256 values are `dfbc29927ef8875f966bc68591ee0e92538b6c53f18d23cd428959ef4a7f3612`
(production pass), `6df59b8e157c96adb602e55b2094bee6b03b1d55082c0850c6da45e0bd6a5aa8`
(shared oracle), and `b4c4aa721676cb92cf9dd1e3c7139a6cb465091aebd378cd2b1d249fd6dae5e8`
(split-residue tests). Test executable SHA256 values are
`98b2ce657023b16d76a268d35d3e43a673bef5fa4f9ce44d9c0c28f9af972371`
and `875cee84e1cb1e8e0865bf29029882918ad9983d6d94f00ac3533272a45a50f6`,
respectively. All work is concurrent with the frozen Pinnacle run; durations
are diagnostic, not controlled comparisons.

If the existing copy budget subsequently refuses the symbolic QROM recursion,
the already supported scalar specialization may use the explicitly fixed
`wExp=5` and `wMul=5` alongside `bits=2048`. Shared-reader inspection of both
source contracts confirms `bits = 2048` and `g = 7` and `wExp = 5` and
`wMul = 5`; `PublicKnown.inputs` and `PaperPoint.json` agree. These values
preserve the selected instance. They do not supply missing `cm`, `nA`, `ehL`,
tables or machine services. No copy-limit increase is proposed.
Completion remains **37.5% (3/8), change 0 percentage points**.

## Conditional-substitution repair (19 October 2026)

After the negated-condition repair, the full-source clone-by-value run stopped
on `Gexpr.Refused("a conditional (IfLt) has no index image ...")`. A backtrace
shows the residue-split copies of `bvRecycled`'s loop over `m` substituting
into conditional widths through the index-only `Gexpr.subst_idx`.

The repair is confined to `subst_body` in
`compiler/lib/qppm_passes/split_residues.ml`. It keeps `subst_idx`, and only on
its refusal (only `IfLt` and `RecBand` refuse) substitutes with the existing
whole-language `Stream_z.subst_g`, which covers every expression constructor,
`TableMax` included, and shadows `Sum` binders. It adds no second
substitution. The handler names `Gexpr.Refused`, not the pass's own `Refused`.
It was made at the user's direction of 19 October 2026 ("reuse existing
general-expression infrastructure for a narrow repair"). The file and its tests
remain claimed by the surgery-pass lane in `docs/codemap/owners.json`.

`compiler/test/split_residues.ml` gains one case of the actual shape: a loop
split by `m mod 2` whose body has a conditional frame address and a
conditional call width. It checks identical `Qppm_oracle` traces at
n = 0..5 and t = 0..4. Built from the unchanged pass it fails with the
production exception (exit 2); with the repair it passes. The existing
`split_residues`, `qppm_specialize` and `multicode_layout` suites pass.
`stream_z` fails ("the straddling call was lowered without the pass") both with
and without the change, built from unchanged `HEAD` source, so the failure is
pre-existing. All ten duplication categories pass (79.0 seconds). An
independent read-only review finds no blocker and names the two latent gaps
recorded in [Validation.md](../../Reports/Validation.md).

Installed source SHA256 values: pass
`c19d118abb8ee9d40d8a4316957ec3d9645e2662783f7b0d234c5c1b188045ce`, tests
`4e07c86a8b27a62cd2df30ab50ea44a78e80cf3f7dd2c8c88fc7678caa71fda0`; test
executable `7f42416ab441784fc5f0514e4316195867e05bd2c59498945d1576a9efef5bcc`.
Build command (private build directory, ignored):

```text
opam exec --switch=default -- dune build --root compiler --build-dir _build_audit_beverland_20261019b -j 2 bin/prepare_qec.exe test/split_residues.exe
```

The full-source result is in [Validation.md](../../Reports/Validation.md):
the run now completes preparation and allocation and stops at the known
`gRunwayAdd` Data placement boundary. These tests verify the repair's
regression case, not full-paper compilation or semantics.
Completion remains **37.5% (3/8), change 0 percentage points**.
