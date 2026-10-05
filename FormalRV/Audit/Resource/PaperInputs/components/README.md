# Direct QEC component compilation

These are single-block extraction components using code distances from the three
papers in `Library`. They are not complete paper programs, factory implementations,
or noise-threshold claims. All primitive machine values not supplied by a paper are
labelled engineering assumptions in each `input.machine`.

The current repetition stress fixture is `Gidney2025Surface25Fast/repeat21.sysprog`.
It manually calls the unchanged compiled extraction gadget 21 times and executes 109389
physical instructions. The independent VM reports 1133 peak qubits and 4455675 ns; the
printed program bounds are 625–1352 qubits and 3969000–4455675 ns. This uses the fast
engineering profile, not an established paper machine. The source retains explicit units.

`Surface25RepeatedProtocol`, `Surface25RepeatedLowerBounds`, and `Surface25RepeatedServices`
prove facts for every natural repetition count: complete canonical protocol execution,
624 new records per call without duplicate writes, all six machine-service capacities at
every time, a concrete deadline of 212175 ns per call, and a routing-work floor of 189000 ns
per call for every instruction-preserving reordering/retiming. Work inequalities also retain
arbitrary alternative capacities. The actual schedule witnesses the machine-check domain.
`Surface25RepeatedResources.region n` now closes the canonical primitive physical resource
certificate for every repetition count. The actual memory ledger passes between calls,
including readiness and historical peak; its peak is 625 for zero calls and exactly 1133
for every positive number. A real prefix attains 1133, and every prefix is bounded by it.
All temporary ancillas are returned, and historical quantum-allocation and record SSA are
proved for the same trace. The full physical certificate now witnesses the lower-bound domain.
`Surface25RepeatedSource` additionally proves the actual parsed loop's expansion and successful
materialization, including all 21 decoders; its loop family covers arbitrary repetition counts.
`Surface25SourceNormalization` now connects its retained arithmetic operands to the saved
physical trace for arbitrary bases, epochs and repetition counts. `Surface25ParsedFile`
proves every declared virtual register bound, including the tighter `c: 0` declaration,
and constructs `StructuredResources.FileCertificate` for the actual file.
`Surface25ParsedSpec.physical` binds that file to its machine and printed upper budget;
`Surface25ParsedSpec.lower_certificate` proves the printed lower budget for every independently
admitted instruction-preserving reordering/retiming. Its actual physical certificate witnesses
the lower-bound domain. Opaque whole-call memory composition and final certificate assembly
still remain before `VMResources.Certificate` admission. Full paper
proofs: 0/3. General guarded synthesis, continuous physical protection and universal upstream
quantum compiler correctness also remain open; optimal scheduling is not claimed.

`Surface25RepeatedCall.call i` now proves the source-linked opaque extraction call for every
natural loop index. It reuses the saved local contract under register offsets and clock shifts,
preserving its exact 1133-qubit peak, zero private ancilla returns and all six service
reservations for the entire 202175 ns call interval. It reads the gadget specification from
the repeated file. `Surface25RepeatedBlocks` now composes the actual mixed call/decoder loop
for arbitrary repetition counts. Its canonical expansion has exactly 109389 instructions at
21 iterations. `Surface25RepeatedReservations` proves all six full-reservation service limits
at every time, including each 624-bit decoder request. `Surface25RepeatedCompletion` proves
the original source-completion checker, including all call returns and decoder finishes.
`Surface25RepeatedOwnership` proves full-call exclusion from the actual source footprints;
adjacent scope bounds avoid repeated footprint comparisons. Opaque caller-memory composition
and final certificate assembly remain separate obligations.
The generic `ClockLifetimeContract.shift` handles original ready-at-zero inputs, including
untouched inputs, without replaying primitive execution. Explicit certificate projection
lemmas keep the caller from expanding the saved gadget just to read its peak.

The delayed `ScalableResourceBounds/clocked_primitive_local.sysprog` has a complete Lean
certificate and an independent VM audit: 3 peak qubits, physical finish at 1896 ns, opaque
return at 1921 ns, and a schedule-independent 1301 ns lower bound. The focused suite now
passes 80 tests. Its five new controls check exact values, a later call, insufficient ancilla
bandwidth, insufficient qubits, and a deadline that covers the physical finish but violates
the opaque return. All 50 existing machine-parameter fixtures remain unchanged.

The mixed `ScalableResourceBounds/mixed_call_decoder.sysprog` is a hand-calculated companion:
three 1500 ns route/CNOT/measurement gadgets, each followed by a 1100 ns decoder outside the
gadget. Its complete Lean and VM admission agree on 12 instructions, 2 qubits and 7800 ns;
3300 ns is the proved decoder-work lower bound for independently admitted reschedulings.
The suite now passes 87 tests. New controls vary decoder latency, decoder count, gate slots,
classical bandwidth and routing bandwidth. A one-ns decoder increase violates the fixed
deadline; even with that extra ns allowed, overlapping the next whole-call reservation is
rejected. The generic primitive completion and ownership rules consume saved source and
window proofs, support primitive loops, and explicitly exclude opaque calls and guards.

The parsed-source checkpoint passes 75 focused VM tests, including insufficient ancilla/routing
bandwidth, insufficient classical call capacity, zero decoders, retired ancilla-name reuse
and overlapping borrowed-qubit calls. A two-call instance passes with a 1133-qubit machine;
1132 qubits is refused. Advancing the second call by one ns is refused because the outgoing
decoder overlaps the next call's full classical reservation. The existing 50 machine-parameter
fixtures are unchanged.
The small `ScalableResourceBounds/arithmetic_route_history.sysprog` now has a complete file
certificate that reuses execution from the distinct literal-operand example via the generic
`OperandNormalization` rule. Its bounds are 2 qubits and 3300–7800 ns. Negative VM tests reject
free operand parameters, wrong decoder records and insufficient routing bandwidth.
Six additional large-gadget controls exercise independent nonzero data, ancilla and syndrome
bases, equivalent closed arithmetic, missing decoder relocation, tighter register limits,
free parameters and insufficient ancilla bandwidth. Ten Lean boundary controls check the
generic rule's coverage of operand fields and units and reject non-affine base subtraction.
See `SCALABILITY_AUDIT.json` for saved proof hashes and the exact scope of the new checkpoint.

| Component | Code | One round + decode | Two rounds + decode | Peak physical qubits |
|---|---|---:|---:|---:|
| Gidney 2025 hot block | rotated surface [[625,1,25]] | 1,261,000 ns | 2,512,000 ns | 626 |
| Gidney–Ekerå 2021 data block | rotated surface [[729,1,27]] | 2,144,000 ns | 4,276,000 ns | 730 |
| Cain–Xu 2026 cultivation-code block | rotated surface [[49,1,7]] | 96,400,000 ns | 191,800,000 ns | 50 |

The Cain–Xu component tests extraction on the surface code used for cultivation.
It does not implement cultivation, the LP24 memory, BB18 processing/factory blocks,
or heterogeneous transfer. In particular, it is not a surface-code replacement for
the paper's LP/BB architecture. The Gidney 2025 component does not implement yoked
cold memory. The GE2021 component does not implement the distance-15 factory stage.

## Independent calculation

For distance `d`, there are `d²−1` checks, half of them X checks. Their total weight
is `4d(d−1)`. The present sequential helper uses one reset, route and measurement per
check, one H per X check, and one CNOT per support site. Therefore:

```
R = (d²−1)(reset_ns + route_latency_ns + measure_ns)
    + ((d²−1)/2) gate1q_ns + 4d(d−1) gate2q_ns
T(rounds) = rounds * R + decoder_latency_ns
peak = d² + 1
```

Every check ancilla is released. The large SSA ancilla address range does not mean
that all these historical qubits are simultaneously live. Both helper specifications
and the program specification are present in every `.sysprog`. The VM also checks
the helper reservations and all machine service capacities.

The extraction round alone is 1,251,000 ns / 2,132,000 ns / 95,400,000 ns respectively.
These exceed the papers' reference periods of 1,000 ns / 1,000 ns / 1,000,000 ns.
The current serialized check implementation and chosen primitive assumptions cannot
substantiate those paper timing estimates. These are concrete schedule upper bounds,
not lower bounds on all implementations or schedules.

The earlier 4,096-node scheduler fallback has been removed. The scheduler analyzes
generated extraction helpers locally, caches call summaries, uses a ready queue and
an event sweep, and retains opaque call reservations. A 100,000-instruction causal
chain passes the scheduler regression. The explicit materialization safety bound is
now 200,000 nodes per local analysis; this is not an unlimited expansion guarantee.

`Gidney2025Surface25Fast/one.sysprog` uses the same code and machine as the baseline,
with larger helper reservations permitting overlap. The independent VM admits
**212,175 ns and 1,133 peak physical qubits**, versus 1,261,000 ns and 626 qubits for
the space-constrained baseline. Routing work supplies a **189,000 ns** lower bound
under this machine's routing capacity. The chosen upper is about 12.3% above that
floor; neither global optimality nor attainment of the lower bound is claimed.
The VM evidence is not a Lean certificate for this large component.

## Reproduce

Build `bin/qec_sys.exe` and `test/paper_extraction.exe` in `compiler` with Dune. To
regenerate input fixtures, use `paper_extraction.exe input.machine <directory>
--distance <d> --inputs-only`. This only prints inputs, not a compiled SysProg.

For each `one`/`two` input, run the actual text compiler:

```
qec_sys.exe one.qec --machine one.machine --system-spec one.sysspec -o one.sysprog
```

From the repository root, `python -m scripts.vm_audits.audit_paper_surface_components` runs the
independent VM, compares it with the formula above, and writes `VM_AUDIT.json` with
source, machine, contract and output hashes. `python -m unittest
ftq_vm.test_paper_surface_components ftq_vm.test_qec_text_cli
ftq_vm.test_paper_architecture_inputs` runs the focused controls. Set `QEC_SYS` if the
direct compiler was built outside `_build_resource_review/default/bin`.

The machine sensitivity tests reduce qubits, gate slots, decoder slots and each of
the three bandwidths separately. They also lengthen each of the six used primitive
latencies without rescheduling. Each change must invalidate the existing schedule.
Factory capacity, factory latency and frame-update latency are unused here and are
not covered by these components.

## Compiler and proof boundary

`qec_sys` invokes the same R2 implementation as the existing QPPM pipeline. It reads
the supplied stabilizers and logical representatives; it does not choose a registry
code or invoke R1. It accepts explicit code declarations, scalar parameters/witnesses,
bounded gadget/program declarations, data-block extraction, decoding, single-factor
readout/frame operations, loops and calls. Code well-formedness and scalar/family
validation run before emission. Errors preserve existing output.
The command also requires a program contract and contracts for every emitted gadget,
including compiler-generated extraction helpers. Direct QEC compilation now requires
both explicit program minima, using QParamSpecSys named resource syntax:

```
spec program:
  resource { qubits_min: 625 total, qubits: 1352 total,
             runtime_min: 189000 ns, runtime: 212175 ns }
```

`qubits` and `runtime` are upper bounds; the `_min` fields are lower bounds.
All six baseline inputs and the fast input declare both. Compilation preserves the
claims; it does not prove them. VM lower-bound evidence uses shared-record causality
and work/capacity, never the selected makespan. Unsupported lower claims are refused.

The initial text fragment deliberately refuses merged-code templates, heterogeneous
lowering, logical-ancilla ownership reconstruction, guarded records, rotations and
unrecognized declarations (including legacy resource footers). Reusing the QPPM
arithmetic reader also currently rejects its reserved `rv_` identifiers. Thus this
entry point is not yet a round-trip reader for arbitrary R1 output or paper programs.
Its parser round-trip tests and VM admission are not a universal compiler theorem.

The full paper resource certificates remain unproved. `VM_AUDIT.json` records VM
admission only; it must not be described as a Lean proof.

The distance-25 Lean admission probe on 2026-09-12 successfully round-tripped the
10,422-line SysProg, then failed `SourceCompletion.check ... 4096 ... = true`.
`SourceCompletion.check` spends fuel on each sequence descent and on entering calls
and loops; this helper has 5,208 primitive instructions in a sequential body.
That historical probe is retained in `LEAN_PROBE.json`; its hash identifies the older
input, not the regenerated listing. Certificate traversal fuel now comes from source
size and is cached as a numeral. All original kernel admission equations remain.
A subsequent full distance-25 certificate attempt was stopped after 756 seconds and
roughly 8 GB working memory, without an accepted certificate. Large local proof
construction and caller composition therefore remain an open scalability boundary.

Profiling subsequently isolated source-definition construction as an earlier
bottleneck. `sys_def_shared` now stores the exact parsed tree in small transparent
definitions. The complete 10,421-line fast listing round-trips and loads through
that path in a bounded 3 GB reader probe. Kernel definitional-equality tests cover
a long distance-seven helper and a parametric nested call/loop program. This reader
success is separate from admission of the large resource certificate.
Direct kernel evaluation of `SourceCompletion.check` exceeded the 3,000 MB proof
limit even with timing and budget tables proved equal to the text. That completion
bottleneck is now resolved by `completion_by_parts`: proved sequence/call/loop rules,
an explicit traversal work list and small checked theorem pieces establish the
original checker obligation. The complete distance-25 source deadline passed under
the same 3,000 MB limit. `Surface25Completion.lean` records this completion-only
certificate, including its binding to the actual machine timing and program budget.
The canonical resource command now uses this assembler. Whole-call ownership is
also certified by `Surface25Ownership.lean`, including an explicit check binding
the timings and supply to the printed machine. Full service/memory reservation,
physical protocol, SSA and capacity admission remains to be completed.
The initial isolated ownership probe was stopped without a certificate after its
working set exceeded 5.8 GB. A proved primitive-only decision shortcut now avoids
unnecessary pairwise checks in scopes containing no calls; actual calls retain the
full original predicate. The small Lean controls and eight VM ownership/gadget
tests pass. Direct evaluation still exceeded the kernel limit, so the canonical
command now uses `ownership_by_parts`. It assembles the existing `Exposes` and
`Safe` certificate and proves each call's instruction expansion before deriving
its footprint. The large ownership certificate passes under 3,000 MB. Small tests
also prove exact region equality with the old checker on nested and disjoint
examples. Source sequences and loop-trip proofs are stored in checked pieces.
The next admission stage is `SourceServices.certify`, covering local gadget
service profiles, qubit memory and returns. General consecutive-interval ownership
composition rules are proved in `OwnershipIntervals`; automatic selection of
those rules for large mixed loops remains future work.
The isolated large `SourceServices.certify` probe was stopped without a certificate
after its working set reached about 8 GB. This is a proof-construction scalability
boundary, not evidence that the VM-admitted service or memory limits are false.
The 64-call `LoopChunks` example meanwhile has a complete Lean and VM resource
certificate under a different machine: both time bounds equal 8768 ns and both
qubit bounds equal one. Its gate-duration controls exercise both upper and lower
bound sensitivity.

`CallMemoryAssembly` now constructs the existing opaque-memory certificate in
kernel-checked segments of 32 events. Its small regression module passes under
a 3,000 MB limit and agrees exactly with the previously admitted loop and parallel
examples. A general theorem identifies every assembled certificate with the
original executable checker's result. Long-lived borrowed locks and private
reservations remain active across segment boundaries. This assembler is not yet
integrated into the standard source-service traversal. Primitive-memory tests also
match the original extraction ledger and reject raising preparation latency from
250 to 251 ns without rescheduling. The latest small regression build passes.

`Surface25Trace.lean` now constructs the distance-25 operations together with their
canonical source-expansion proof under a 3,000 MB limit. This avoids comparing two
separately built large traces. The existing source traversal supplies the proof;
no operation is omitted or reordered. Separate native materialization produces
5,209 operations. The generic expansion-uniqueness theorem now has one proof shared
by its existing entry points.

The former first-segment memory failure is resolved. One-event execution proofs
share unchanged 32-lease chunks, and initial data-register uniqueness reuses its
general theorem. The exact first 32 source operations now have an accepted memory
certificate with all 625 inputs under 3,000 MB. Resolved operation data also avoid
the previous interpreter recursion through gadget argument projections.
The extended 256-operation prefix, including 14 releases, also passes under 3,000 MB
with balanced identity-based sharing. The full 5,209-operation primitive-memory
diagnostic is a separate remaining gate; the prefix result alone does not establish
its final peak or full admission.
The distance-25 component's full service/memory admission and all three complete
paper resource conclusions remain unproved. SysProg expansion does not establish
universal quantum correctness of the upstream QEC compiler.

The reusable `PrimitiveCallMemory.of_storage` rule passes Lean and replaces the
duplicate memory derivation in the universally indexed `ParametricCalls` example.
Stable sorting of primitive call-memory events is proved to agree with the
existing lifetime order, so callers reuse that ordering theorem as well.
A fifth complete small certificate, `WideLedger`, has matching 65-qubit and
411 ns lower/upper bounds, including retained untouched data. Its independent VM
controls reduce qubit capacity and increase gate capacity to check sensitivity.

The standard `SourceServices.compile` path now selects reuse automatically using
the typed primitive registry. It uses the existing `CallContractAssembly.LocalProof`
record, relocated to `LocalCallContract.lean`, and reuses both peak and return
obligations along with memory execution. `Registry.localProof_eq` proves the result
equals the original checks. Opaque entries take the existing admission path.
The reuse theorem holds for every local qubit index. A concrete control keeps
primitive readiness at 100 ns and opaque borrowed readiness at 1000 ns.

Primitive local contracts can now be assembled in the other direction as well:
`primitive_local_by_parts` reuses one segmented memory execution to obtain the
physical lifetime proof and completes the existing local storage checks.
General equations prove equality with canonical admission, including rejection.
The sixth complete small example, `PrimitiveLocalParts`, independently passes
Lean and the VM with three qubits, 1,575 ns physical completion and a 1,600 ns
opaque return. Its declared 1,301 ns lower bound is proved from preparation
latency for every admitted reordering/retiming of the same instructions. Named
upper/lower clauses, explicit releases and all source service/SSA obligations
are retained. The combined focused VM regression now passes 42 tests, including
relocation of the two private ancillas into a larger virtual namespace.

`PrimitiveTemplateParts` supplies that local proof directly to the existing
template cache and derives a complete caller certificate. `Template.ofProof`
retains the indexed timing table, environment, source operations and actions;
`seed_eq` proves equality with canonical seed admission. A separately checked
caller scope reconstructs relocated identities without a handwritten mapping.

The former full memory run failed at the 3 GB limit after at least 2,096 checked
single-event segments. Its certificate was rejected. Position-based sharing still
copied many leases after releases and created 111,786 concatenation nodes in a
full-trace data-shape diagnostic. Identity buckets and a balanced tree reduce
that diagnostic to 36,559 nodes and 201,400 stored lease entries, with the VM's
1133-qubit peak and 625 final data leases unchanged. This measures candidate-data
storage; it does not establish the full large Lean certificate.

The balanced full-memory attempt also failed at 3 GB; its last progress-file
checkpoint was 3,920. The next implementation avoids compiling a native evaluator
for each candidate segment and avoids native compilation of intermediate data
used only in proofs. The final state stays executable for subsequent admission.
The actual 256-operation prefix passes under the same memory limit in 123 seconds.
The new full run completed all 5209 transition checks and their assembly, then exceeded
the 3 GB kernel limit at the final equality with the original sorted event list. Its final
certificate was rejected after 3301 seconds. This narrows the current bottleneck to the
ordering connection; it does not establish full memory admission. The next check isolates
that ordering obligation using the existing stable-order theorem and adjacent-order evidence.
Terminal evidence is recorded in `SCALABILITY_AUDIT.json`.

The isolated full-trace ordering obligation now passes at 3 GB in about 17 seconds. The
general `CallEventOrder` theorem proves that adjacent chronological/time-rank checks preserve
the exact existing stable ordering. The memory builder now proves its source-event connection
first and reuses those same event suffixes when joining executions. MemoryParts,
PrimitiveLocalParts and PrimitiveTemplateParts all pass with this change. The new full memory
run now passes all 5209 transitions and its final certificate at 3 GB in 2759 seconds. Its
original event partition, unique inputs and closed frames are all kernel checked. This is
primitive-memory admission, not complete service or opaque-call resource admission.

Guarded service composition now has a general quantified range rule with arbitrary monotone
iteration boundaries. It retains facts about the exact operations, allowing local mandatory-work
proofs to be reused alongside full-window service reservations. The existing guarded-loop example
uses this rule and still proves its source-linked upper bound and every-schedule bandwidth lower
bound for every natural loop count. All seven new core proof gates and 18 example gates pass;
36 focused VM tests pass, including changed latencies, bandwidth and release controls. This does
not complete automatic invariant inference, large opaque admission or compiler correctness.

`Examples/ScalableResourceBounds` provides smaller complete upper/causal-lower
certificates and a VM regression for route-bundle invalidation. Per-qubit instruction
order alone was insufficient: moving one member invalidates the entire old route.
The scheduler now preserves that protocol lifetime, including when a source release
has already retired the route before a later route is encountered.

Mixed regions containing opaque calls and primitive routing/two-qubit gates retain
their input schedule until the call contract exports the required route protocol.
The optimizer does not infer private route state from a resource-only summary.
Pure extraction helpers and callers containing calls plus non-routing services
still use the scheduling search.

The nested guarded example now has an explicit quantified opaque-boundary proof as well.
`GuardedCallContracts` joins each local state/service proof by exact source reification,
collects dynamic calls, and proves the original child-reservation checks for monotone windows.
`NestedCalls.actual_source_admission` attaches each exported batch's own sense contracts and
memory/service admission to that same batch, while retaining actual-source success, SSA and
physical resources for every loop count. Root and child levels reserve only their immediate
calls. Automatic admission of arbitrary guarded source programs remains open.

The new `GuardedInstrument/closed_private_calls.sysprog` receives a standard full Lean VM
resource certificate: three qubits, 6554 ns physical finish and 7217 ns final call return for
four calls. Its explicit 900 ns lower bound holds for every admitted instruction-preserving
retiming/reordering. The declared one-qubit lower bound is conservative. The concrete caller's
actions and final memory are exactly the instance of `CallMemoryClosedCalls`, whose opaque
memory proof covers every loop count and explicit private-block return. The new machine uses
900 ns ancilla preparation and a 3 qubits/us ancilla bandwidth. A larger request at the same
latency is rejected. Across these additions, 49 Lean gates and 106 focused VM tests pass.

The full distance-25 primitive-memory proof now passes, resolving its earlier final-order
failure at the same 3 GB limit. The public `Surface25Memory` module finished in 2756.56 seconds
and saved its 35,644,240-byte olean. All four gates passed: the complete 5209-operation memory
certificate, exact peak 1133, exact return of the 625 input data qubits and an every-prefix
demand bound. A separate bounded consumer successfully imported the peak and return theorems.
The fresh independent VM still agrees on 1133 qubits and 212175 ns; source bytes are unchanged.
The primitive service check is now proved separately below. Full opaque-call admission and all
three complete paper conclusions remain unproved.

The latest compositional checkpoint adds `CallMemoryClosedFamily` (19 clean gates), covering
arbitrary retained input lists, changing borrowed subsets, private-block sizes and ordered call
windows. The existing singleton proof now reuses its canonical entry/return theorem.
`GuardedClosedCallAssembly` constructs exact source-indexed local contracts, memory admission
and service reservations together; both levels of the quantified nested guarded example now
use it, and all 17 `NestedCalls` gates still pass. Local source/implementation proofs, protocol
composition and SSA remain explicit inputs or separate proofs.

`GuardedInstrument/multiport_private_calls.sysprog` has a complete four-call source certificate
(24 gates): seven qubits, physical finish 7328 ns, return horizon 8017 ns, and conservative
every-schedule lower bounds of four qubits and 1100 ns. The quantified memory actions and
final state match the actual source certificate exactly. Eleven independent VM tests exercise
changing borrowed pairs, retained spectators, variable private sizes, explicit release,
preparation bandwidth/latency and full-window service capacity. The latest combined VM suite
passes 117 tests. This is a small source witness, not a complete paper proof.

The latest positive-maintenance checkpoint adds the independent primitive-word bridge in
`Compile/MaintenancePrimitives`. Forty clean gates across its core and seven circuit instances
identify the addressed X/Y/Z and signed-phase matrix products with the existing maintenance
instrument, preserving outcomes, order, arity failure and arbitrary input matrices. The explicit
negative-YY witness has trace one, positivity and nonzero weight. Thirty-five focused VM tests
and a seven-case quantum/resource audit pass; fourteen QEC/SysProg hashes are checked. The full
physical allocation/reset/readout implementation bridge and continuous-protection insertion
policy remain separate; these local results are not universal compiler correctness.

`Surface25ServiceBounds` now proves the original primitive machine service check for the same
5209-operation source trace, reusing the saved 1133-qubit memory theorem. Its sixteen clean
gates passed and the public olean was saved in 106.19 seconds with a 3000 MB Lean limit.
All six axes are checked: gates, factories, decoders, classical traffic, routing and ancilla
preparation. The machine supply is proved equal to the printed machine fields. This component
still uses the engineering fast profile, not an established paper machine assumption.

`ServiceSweep.check_iff` proves both directions of the all-times load bound. The admission
bridges prove equality with the existing machine, gadget and whole-call reservation checkers.
The implementation skips zero demand on each axis, scans chronological inputs directly and
uses the existing verified stable sort for unordered inputs. Compact scalar claims are stored
separately; their equality with the original instruction weights and windows is kernel checked.
The rejected direct calculations are retained in the audit; compact data binding resolves the
observed 3 GB failure for primitive services, without changing their semantics.

`MachineParameters/Sweep.lean` passes 99 gates on 25 printed positive sources, 17 supply
controls, and interval/duplicate/empty-window controls. `ServiceSweepCalls` adds seven gates
on real opaque reservations, including insufficient gate/ancilla capacity and an early parent
return. The independent parameter audit passes its 627 tests, 25 positives and 25 negatives.
Source-bound opaque admission for the large component, universal compiler correctness and
complete paper resource theorems remain open.

`Surface25LocalMemory` now extracts the 5208-operation callee memory proof from the saved
whole-program proof in 31.15 seconds with a 3000 MB limit. Its nine clean gates preserve the
exact 1133-qubit peak and all 625 returned inputs. The decoder suffix has an empty memory
footprint; its protocol and service obligations remain in the complete source program.

`LifetimePermutedInputs` reuses the existing lease-refinement proof to transport executions
between exact input permutations, preserving readiness, peak, private returns and borrowed
inputs. `BorrowedInputAssembly` reuses the saved canonical event-order equation when inferring
local inputs. Together with passive-suffix rules and small parsed examples, this checkpoint
passes 48 clean Lean gates and 24 independent VM tests. Removing either required decoder or
reusing a measured qubit early remains rejected. All 50 parameter source hashes are unchanged.
That checkpoint left first-use input binding and local contract assembly open; the next
checkpoint below closes those two local steps. Complete paper resource proofs remain 0/3.

`Surface25LocalContract` now saves the original named storage and primitive-memory template
for the actual 5208-operation extraction gadget. It proves a 1133-qubit peak, preserves all
625 borrowed data inputs, releases all private ancillas and binds the template to the exact
source gadget body. Assembly from saved proofs takes 48.80 seconds with a 3000 MB Lean limit
and a 64 MiB stack. A separate file imports and checks the peak, returns and canonical seed.
This timing excludes the previously saved memory proof and the 403.80-second port inference.

`BorrowedInputParts` uses the same kernel-checked segmented fold construction for accumulating
ports and removing duplicates, preserving their exact first-use order. The cached storage
constructor and a general projection theorem reuse existing execution evidence without
evaluating the complete ledger again. `PrimitiveServiceGroups` proves exact agreement with
the existing primitive service and parent-reservation checks, including duplicate demand.

The small `permuted_ports.sysprog` has complete source, service, protocol and SSA resource
admission: at most three qubits and 2587 ns, with proved schedule-independent lower bounds of
two qubits and 1700 ns under instruction-preserving retiming/reordering. Both input data qubits
remain reserved throughout the opaque call. Twelve focused VM tests pass, including eight
new controls for input order, missing services/releases, capacities and changed latencies.

That local-contract checkpoint left caller admission and the declared lower-bound theorem
open. The source-side admission and lower bound are now closed by the checkpoint below.
The engineering fast profile remains distinct from an established paper machine assumption.

`Surface25SourceObligations` now assembles the canonical source half of the VM certificate:
whole-call ownership, opaque memory, all six service axes and the 212175 ns source deadline,
with an explicit binding to the printed machine. `Surface25Caller` preserves the actual
5209-operation expansion, a 1133-qubit peak, all 625 returned data inputs and their exclusive
locks until the extraction call returns at 202175 ns. The trailing decoder remains an explicit
instruction. Final caller assembly takes 24.86 seconds from saved proofs; the separate
caller-memory proof takes 14.16 seconds. These are reuse timings, not clean-project timings.

The local service envelope reuses saved whole-trace bounds and separately proves zero local
factory/decoder demand. Primitive-only source assembly rejects a nested call, so it cannot
flatten an opaque boundary. Summary export preserves exact first-use identities, all potential
private identities and the proved 508 private slots. The same segmented fold builder handles
duplicate removal. Caller memory uses the existing general entry/return theorem plus a passive
decoder memory step. Explicit state arguments prevent theorem instantiation from re-evaluating
the concrete run. No caller lifetime or service condition is removed.

`Surface25LowerBounds` proves the printed 189000 ns floor for every machine-admitted
instruction-preserving reordering/retiming, using routing work 3024000 in the canonical
reservation units and routing capacity 16 qubits/us. The same work inequality retains arbitrary
alternative supply as a parameter. A saved current-trace primitive-machine certificate is a
witness; this time floor does not depend on first proving the complete physical protocol.
The 625-qubit lower bound uses the existing initial-data theorem for fully admitted candidates.

The new loop example has full Lean resource admission, a four-qubit peak, 3260 ns physical
finish, 3300 ns opaque return, and a conservative 2100 ns ancilla-service lower bound. The VM
caught an initial reuse of a retired ancilla name. Fresh SSA identities and explicit releases
fix it without increasing the peak. Its seven regression tests join the earlier single-parameter,
service and port controls: 34 focused VM tests pass, and all 50 parameter-source hashes remain
unchanged. The independent large VM run still reports 1133 qubits and 212175 ns.

That checkpoint left the complete physical supported-operation/protocol/SSA certificate open.
`Surface25ResourceCertificate` now closes it and attaches the saved source obligations through
the original `VMResources.Certificate`. The unchanged 5209-operation source has physical and
opaque peaks of 1133 qubits and finishes at 212175 ns under its printed engineering machine.
The printed program budget is 1352 qubits and 212175 ns. Every fully admitted instruction-
preserving schedule needs at least 625 qubits and 189000 ns; the completed physical certificate
now witnesses that this lower-bound domain is nonempty. This remains a component proof under
an engineering profile, not a resource conclusion about the Gidney paper.

The physical extraction protocol is saved after checking 5208 instructions in bounded pieces
using the same fold engine as borrowed-input inference. `ProtocolDecoderAssembly` proves the
remaining full-band decode once from readiness and the exact record set, allowing producers
in any order. All 624 records are decoded at 212175 ns. `PhysicalSSAAssembly` combines exact
allocation uniqueness with the canonical protocol's write history, avoiding another global
duplicate scan. Register bounds and supported instructions are independently checked.

`MaterializeCompleteness` proves that every finite declarative source expansion runs in the
original executable materializer with sufficient traversal fuel, including calls and all loop
trips. Classical choice selects this proof-only fuel for the saved certificate; it introduces
no machine, resource or execution assumption. It avoids re-evaluating the large recursive
materializer. The original concrete operation list and timestamps are retained throughout.

Protocol extraction takes 127.92 seconds, decoder assembly 26.05 seconds, SSA/static admission
31.91 seconds and final certificate assembly 69.89 seconds, all reusing saved dependencies.
These are not full clean-project timings. The independent VM still reports 1133 qubits and
212175 ns. The new shifted-band example has matching upper and causal lower bounds of 2600 ns
with two qubits. Its five rejection/result tests bring the focused VM total to 39; all 50
single-parameter corpus sources remain unchanged.

Universal upstream QEC/compiler quantum correctness, physical preparation/reset/readout and
continuous-protection policy, general guarded synthesis, scaling through complete paper-sized
parametric callers, scheduling optimality and all three paper resource theorems remain open.

`Surface25RegisterFamily` now reuses the saved component's memory and protocol proofs for every
per-register offset and start epoch. `RegisterOffset` constructs the exact instruction-image
proof for arbitrary operation lists, preserving inclusive ranges, fallback allocation sizes,
empty/reversed ranges, factory workspace and record bands. The local peak remains 1133 and
SSA and all six service capacities hold at every absolute time. Incoming ownership and record
state are explicit; complete caller source/port/history assembly is still required.

This family builds in 22.59 seconds using saved dependencies. Ten small Lean controls and six
new independent VM tests cover relocation and rejection when decoding or bandwidth requirements
are violated; the focused VM suite now has 45 tests. The existing `PhysicalSSAAssembly` interface
delegates to `CompositionalSSA`, removing a duplicate proof path. See the `register_frame_reuse`
checkpoint in `SCALABILITY_AUDIT.json` for current hashes and import evidence.

`ProtocolHistory` now carries old records and route capabilities through a locally proved
gadget. Old records retain their readiness and decoding timestamps. Old routes disappear only
when a real instruction invalidates them; pending foreign syndromes cannot be hidden. The
automatic mixed-plan assembler uses this rule when adding route tokens to its active callee,
while still rejecting another continuation that needs an invalidated route.

`Surface25ProtocolHistory.enter_disjoint` applies this rule to all 5209 component instructions.
The caller supplies an entry clock and proves its old syndrome identities lie outside the
callee's fresh 624-record interval. Old records may lie below or above that interval, and old
routes may overlap the new routes. The resulting state has exactly 624 additional records;
its protocol-completeness flag equals the incoming flag. This boundary proof reuses the saved
component run; it does not replay that run against the growing caller history.

The small `repeated_route_history.sysprog` example has a complete source/machine resource
certificate connected to composed protocol proofs: three calls, two qubits, 7800 ns concrete
upper time and a conservative 3300 ns decoder-work lower bound. The focused VM suite now has
53 tests. Existing nested and mixed-call regressions also exercise the changed assembler.
Source certificates and exact event-order facts for the mixed regression are saved separately
from composition proofs to avoid a combined-module memory failure.

Protocol history reuse does not discharge physical input ownership, source expansion, opaque
reservations or whole-caller parameter synthesis. Complete resource certificates beyond 100000
instructions, general guarded scheduling, continuous positive-maintenance coverage, universal
compiler quantum correctness and the three complete paper conclusions remain open.

## Full repeated-caller certificate, 2026-09-13

`Surface25RepeatedCertificate` now supplies the complete canonical `VMResources.Certificate`
for the unchanged `Gidney2025Surface25Fast/repeat21.sysprog`: 109389 physical instructions,
21 opaque extraction calls, and an explicit decoder after each call. Physical protocol/SSA,
whole-call ownership, all six physical and reserved service capacities, caller memory and
source completion refer to that same parsed source. Both physical and reserved peaks are
1133 qubits; the physical finish and final reservation horizon are 4455675 ns. The printed
program upper specification remains 1352 qubits and 4455675 ns under its explicit engineering
machine. Every fully admitted instruction-preserving rescheduling needs at least 625 qubits
and 3969000 ns. The completed physical certificate witnesses a nonempty lower-bound domain.

`Surface25RepeatedCallerMemory` proves memory admission for every natural repetition count.
Each call retains 625 data qubits and reserves 508 private slots, despite using 624 distinct
virtual ancilla identities over its duration. Private reservations are released at return.
Zero iterations retain only the 625 initial data qubits. `ClosedCallerSuffix` preserves these
memory facts across passive instruction suffixes while keeping their shape, duration and
ordering obligations; service and decoding correctness remain separately required.

`SourceAdmissionAssembly.copyMemoryActions` retains the saved ledger and reindexes only its
execution proof. This avoids expanding the whole action list through a dependent data cast.
The caller memory, source admission and final certificate build in 16.92, 21.31 and 31.53
seconds respectively using saved dependencies. These are incremental timings, not clean
project builds. The independent VM agrees on the exact resources; all 88 focused tests pass,
including the new empty-loop control and existing machine-capacity/latency/bandwidth controls.
The 50 single-parameter source fixtures remain unchanged. Saved-artifact hashes and a separate
import check are recorded under `opaque_repeat_full_resource_certificate` in
`SCALABILITY_AUDIT.json`.

This closes full resource admission beyond 100000 instructions for this engineering component.
The repeated caller was composed manually. General automatic guarded synthesis, continuous
positive-maintenance coverage, universal upstream QEC/compiler quantum correctness, scheduling
optimality and all three complete paper resource theorems remain open.

### General mixed-call memory assembly, 2026-09-13

`ClosedMixedCallFamily` now constructs canonical call identifiers, stable event ordering and
memory execution for arbitrary repetition counts with variable-length passive instruction
suffixes. Each call supplies its own borrowed/private scope and timing facts. The rule covers
zero iterations, zero-duration empty calls and coincident boundaries. It proves that the
historical peak is the maximum of the retained input allocation plus each call's private
reservation. Private storage is released when each closed call returns.

`Surface25RepeatedCallerMemory` now uses this rule. Its source admission and full 109389-op
resource certificate have been rebuilt and independently imported, preserving the existing
protocol, SSA, ownership, completion and all physical/reserved service obligations. The
independent VM agrees on 1133 peak qubits and 4455675 ns. This remains a manually composed
engineering component, not a complete paper workload or an optimality proof.

The new `ScalableResourceBounds/variable_call_decoder.sysprog` exercises empty calls and
nested decoder loops with different call lengths and fresh private identities. Its concrete
full certificate proves a two-qubit, 9000 ns schedule and a 3600 ns service-work lower bound.
The generic memory family also proves exact agreement with the parsed source actions and
canonical memory result. A singleton-route negative control is rejected in both Lean and VM.

The updated checkpoint records 115 clean proof checks, 97 passing VM tests, seven existing
maintenance VM runs and unchanged hashes for all 50 single-parameter fixtures. Build times
reuse saved dependencies. Evidence and artifact hashes are in `SCALABILITY_AUDIT.json`, under
`general_mixed_call_memory_family`.

Automatic synthesis for arbitrary guarded callers and universal compiler quantum correctness
remain open. Positive maintenance circuits are checked, but continuous protection still needs
a justified rule for the maximum permitted gap between correction rounds; machine service
latencies alone do not establish that gap. Complete paper resource proofs remain at zero.

### Guarded mixed source/resource family, 2026-09-13

`GuardedMixedCallAssembly` extends the closed-call composition rule to variable-length passive
caller suffixes. It selects a separately proved callee implementation for each local guard path,
preserves the exact interleaving of all physical instruction occurrences, and derives canonical
memory numbering/order/execution and reservation admission from local boundary contracts. Its
current intervals are separated; this does not synthesize arbitrary overlapping mixed schedules.

The hand-authored `Examples/GuardedInstrument/mixed_suffix.sysprog` exercises this constructor
with nested sense/batch calls and caller frame-update loops. A new public decoded-record return
contract lets those caller updates use the batch result without inspecting its implementation.
The new bounded-range state rule requires contracts only for indices the loop actually executes.

For every natural loop count and every permitted guard path, the saved Lean proofs construct a
canonical physical resource certificate, whole-trace SSA, opaque memory and service admission.
The actual parsed source executor supplies the path; no successful whole-caller resource run is
a proof premise. All-skipped paths witness a nonempty certificate domain for every count.
For n=3, all 64 independent VM paths use one peak qubit and finish at 13000 ns; Lean proves the
printed 13000 ns upper bound and the 6000 ns lower bound for every admitted rescheduling preserving
the instructions. The generic lower theorem tracks decoder capacity and actual classical traffic.

This checkpoint passes 77 clean proof checks and 105 VM regressions, with all 50 single-parameter
fixtures unchanged. Its independent import check also loads the existing 109389-instruction full
certificate. Artifact hashes, exact scope and limitations are recorded under
`guarded_mixed_source_resource_family` in `SCALABILITY_AUDIT.json`.

The faster-decoder regression exposes the current bandwidth granularity assumption: the VM/Lean
service model reserves whole units/us per operation. Rounded reservation-work floors apply to
that admission model; they must not be presented as lower bounds derived solely from actual
traffic volume. The new formal volume theorem explicitly counts actual bits without padding.

Automatic inference for arbitrary callers, universal QEC compiler quantum correctness,
continuous protection policy, scheduling optimality and the three complete paper proofs remain
open. This checkpoint neither changes the OCaml compiler nor claims a complete paper workload.

The subsequent `qec_text_guard_control_refinement` checkpoint changes the direct QEC text
reader to admit explicit runtime guards and conditional frames. Its reusable source-control
rule composes exact local effects through branches, loops and opaque calls, including flat
selector-service prefixes. `Examples/CompiledTextGuards` has source-associated direct CLI
outputs for two machines and exact successful quantum execution of the whole program for
all loop counts, including both measurements and the decoder. The current checkpoint has
123 clean proof/import gates and 115 independent VM regressions. Local state/service
contracts now certify every loop count and every syntactic path without enumerating guard
choices. The final theorem links actual quantum outputs to those same resource/SSA
certificates without a success premise. The upper time formulas depend on the two authored
machines, and schedule-independent lower bounds carry decoder work and mandatory classical
traffic. The formulas agree with the printed numeric specifications at witness `n=2`.
Larger VM tests sample 32 paths, including 50000 iterations and 100006 executed instructions
on each machine; this sampling is separate from the universal Lean proof. The existing large
resource certificate is independently imported unchanged. Arbitrary caller synthesis,
parametric resource-clause emission and universal executable R2 correctness remain open.
See the example's `AUDIT.json` for exact scope and hashes.

The `symbolic_resource_specification` extension now carries authored scalar resource formulas
through the direct compiler into `CompiledTextGuards/*.symbolic.sysprog`. Lean proves both
written bounds at every count, binding the machine block from the same output file. The VM
changes only the witness, including 50000-iteration runs with 100006 instructions. Gadget
envelopes and all six service profiles resolve separately at each call's formal parameters.
The extension has 18 clean proof/import checks, six executable Lean parser controls, seven
OCaml test executables and 153 VM regressions. Formula inference, scheduling optimality,
universal compiler correctness and all complete paper proofs remain open. Exact artifacts,
test scopes and source hashes are in `CompiledTextGuards/SYMBOLIC_SPEC_AUDIT.json`.

The `parametric_call_scopes` extension removes the fixed numeric gadget-table restriction from
the new scalar call assembler. It evaluates clauses at each resolved call, composes canonical
local memory/service proofs, and reuses complete nested calls through the existing exact key
format. Two hand-authored system examples prove written time intervals of 2,000–2,400 ns and
7,000–8,050 ns with exactly two data qubits, including mixed caller measurement/decode.
Fresh validation has 43 clean proof/import checks and 160 VM regressions. All six reservation
axes are tested, including additive classical traffic and full-window ownership. This is not
universal compiler correctness or a paper result. Guards, general proof synthesis and continuous
idle protection remain open. See `Examples/ParametricCallScopes/AUDIT.json` for exact scope.

The `guarded_named_interfaces` extension derives guarded path languages from the actual gadget
table and reifies one potential inventory for fixed borrowed interfaces and SSA. Named clauses
are resolved at each actual call scope. The existing sense/batch proofs are sealed through this
interface without rerunning their bodies; a fresh parse also checks that the saved source is
still the current text. Two additional small programs have source-linked physical upper/lower
proofs on distinct machines. The all-skipped path still reserves both borrowed data ports.
The independent VM verifies full call ownership, rejecting caller use of those ports even when
the corresponding pulses are absent. The checkpoint has 50 clean proof/import checks and 167
VM regressions, with the large saved component imported unchanged. General guarded scheduling,
automatic universal contract synthesis, continuous idle protection, universal QEC compiler
correctness and complete paper proofs remain open. See `Examples/GuardedNamedPorts/AUDIT.json`.
