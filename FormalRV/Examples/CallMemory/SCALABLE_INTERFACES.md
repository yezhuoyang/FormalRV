# Resource proof infrastructure checkpoint, 2026-09-08

The later [symbolic iteration checkpoint](SYMBOLIC_ITERATION.md) adds an actual 100000-call
file certificate by specializing one generic theorem. The finite-example limitations below
describe this earlier checkpoint.

This increment targets the large paper audits. It does not establish their final resource theorems
or universal correctness of the OCaml QEC lowerer.

## Automatic interfaces and reuse

`QParamSpecSys/ProtocolInterfaces.lean` partitions the actual preceding protocol state by the next
region's record traffic and quantum footprint. Full tokens are preserved: record identity, readiness,
decoded completion, and route readiness. Writes also participate in the footprint, so an earlier
record cannot be hidden in the foreign frame to permit an SSA overwrite. Unrelated pending records
remain in the final completion obligation. No boundary initializes measurement results as ready.

`fromLocal` accepts an already proved local cursor. `assembleWith` accepts a producer of these
region proofs, permitting specialized parametric gadget theorems to replace repeated interpreter
evaluation. The default producer checks local bodies. Both paths return the same proof type,
indexed by the exact operations and actual incoming state, and reuse `MixedProtocolExecution.Plan`.

`SourceProtocolInterfaces` groups contiguous operations from the same immediate source owner.
`chunks_exact` proves exact equality with the generated schedule. Interleaving a caller or another
callee splits a region, without relaxing the independently proved whole-call physical reservation.

`AutomaticSourceExecution.verified` combines this protocol proof with the existing automatic memory
plan and source service admission. It constructs the canonical `VerifiedResources.Certificate`;
neither global interpreter run is an input. Completion, machine/header agreement, declared widths,
named order, and source ownership are retained when wrapping the existing whole-file certificate.

`MixedSystemCalls/AutomaticInterfaces.lean` reads `classical_loop.sysprog` directly. Three iterations
call readout, pass the decoded record to a consumer gadget, then execute a caller H gate. The hand
upper schedule is `3 * (1000 + 2000 + 50 + 100) = 9450 ns`, using one qubit. Decoded records return at
3000, 6150 and 9300 ns. Missing or undecoded inputs are rejected. The separate lower-bound theorem
requires at least 6000 ns for every admitted retiming, from three jobs on the single decoder; it
does not assume the concrete 9450 ns schedule is optimal.

`AutomaticInterfacesMixed.lean` also uses inferred interfaces for the existing mixed two/three
iteration traces, including routing, factories, ancillas, decoding and explicit release.

## Ordering and independent execution at scale

`StableSort.merge_eq_insertion` proves equality of merge sort and the previous insertion sort for
total preorders. Antisymmetric-sort uniqueness would be insufficient: distinct instructions can
have the same time/rank. A structurally recursive, reducible implementation supports kernel
checking; a proved compiler simplification uses the library's efficient implementation at runtime.
All four certificate sorting paths now use it. Tie order and release/return priority are unchanged.

The VM ownership audit now sweeps intervals indexed by physical identity. It still reserves a
callee's entire opaque footprint, including its idle gaps. It retains nested-call exemptions and
the existing half-open and zero-duration release rules. An independent all-pairs predicate agrees
on 2500 generated cases, with additional opaque-gap, boundary, and 10000-call controls.

The VM no longer mistakes ancilla/classical SSA namespace widths for materialized live storage.
Large address indices are checked against declared bounds; physical qubits still require explicit
allocation, readiness and release. Tests relocate actual small programs above index 10^12 while
preserving their physical peaks. Persistent data materialization and operand expansion remain
subject to execution limits.

`python -m ftq_vm.benchmark_opaque_calls --calls 100000 --directory <scratch>` emits and executes a
100010-line file with 100000 opaque calls. The recorded run gives one qubit and 10000000 ns,
matching the hand calculation. Source and VM implementation hashes are recorded alongside wall
time. This is VM scaling evidence, **not** a Lean certificate for 100000 calls and **not** a test
covering every system instruction at that scale. The separate small examples cover those services.

## Paper readiness and remaining obligations

The inspected paper artifacts are `Audit/CainXu2026/CainXu2026.sysprog`,
`Audit/Gidney2025/Gidney2025.sysprog`, and `Audit/GidneyEkera2021/GE2021.sysprog`.
All three currently have no machine declaration or named program spec and carry warnings about
unbound tables. Strict VM parsing refuses them with `MISSING_SPEC`. The inspection report records
their hashes; no missing hardware assumption or table value was filled with a silent default.

The next essential compiler work is universal, source-bound semantic/SSA certificates for every
lowering rule, plus a generated family of gadget/loop certificates quantified over admissible
parameters. The current finite source admission still materializes loop instances and uses some
list-based ledgers. Improving sort and exposing reusable region proofs does not make that entire
path sublinear in dynamic execution size. Unresolved tables, guards/recursive calls outside finite
admission, full QEC channel refinement, and interior maintenance scheduling optimization remain.

## Validated checkpoint

`compiler/_scratch/resource-review/SCALABLE_INTERFACES_VALIDATION.json` reports PASS for 308 clean
declarations across 27 freshly elaborated Lean roots, 154 Python tests, 21 VM cases, and 12
byte-identical regenerated compiler artifacts. The integration build also passed all 2097 jobs.
The validator checks the current source hashes and the 100000-call benchmark implementation
hashes. The benchmark completed in 21.37 seconds.
The updated OCaml suite passed `dune runtest --force -j 2`; its final log and exit code are
`interfaces-compiler-final-tests.log` and `interfaces-compiler-final-tests.exit` in that directory.

The original `SCALABLE_INTERFACES_AUDIT.json` remains FAIL: all commands passed, but
`compiler/test/dune` changed concurrently. The later `SCALABLE_INTERFACES_RUNTIME_AUDIT.json`
passed without source drift. The validator confirms that all noncompiler proof inputs and all
12 reproduced artifacts agree between these phases; it does not relabel the original report.

Fresh finite proofs remain costly: `AutomaticInterfaces.lean` took 143.66 seconds and
`AutomaticInterfacesMixed.lean` took 203.92 seconds in the shared checkout. These measurements
reinforce the need for compiler-generated symbolic certificate families; this checkpoint makes
no claim that the current finite producer can prove a 100000-call program efficiently.

Benchmark evidence is in `scaling/opaque_100000.json`; paper inspection is in
`paper-parser-readiness.json` in the same scratch directory. All three inspected paper artifacts
still matched their recorded hashes at the final check. Earlier checkpoints predate this
increment and must not be used to assert that these new sources were checked. The validation
explicitly records `goal_complete: false` for the remaining compiler and paper-proof obligations.
