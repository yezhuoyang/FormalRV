# Final VM admission and local proof specialization

## Human-visible gadget interfaces

`resource_interface` extends a gadget's authored resource specification with borrowed/private/
returned qubit identities, private reservation size, record inputs and outputs, required decoded
controls, pending syndrome outputs, exact decoding effects, and the `routing: local` policy.
The syntax and field meanings are documented in
[PublicGadgetInterface](../Examples/PublicGadgetInterface/README.md).

`PublicGadgetContract.Certificate` binds that declaration to the canonical local resource proof,
all six service reservations, the protocol theorem, and routing encapsulation. Closing the call
uses the existing `SymbolicCallContract.closeProved`; callers do not rerun the local checker.
`PublicVMResources.Certificate` requires these interfaces recursively in addition to the existing
whole-program admission obligations and explicit scheduling-independent lower-bound evidence.

The legacy resource-only text reader rejects this clause rather than silently ignoring it.
The public import commands import checked syntax; they do not synthesize the missing proofs.
The concrete returned-ancilla call and generic decoder rule are checked examples. Full paper
instances and an automatic whole-file public-certificate command remain unfinished.

## Existing resource certificate commands

For resolved composite providers, arbitrary borrowed batch identities, the computed-argument
VM example, and the six complete direct-extraction input validators, see
[the caller-scope audit](CALLER_SCOPE_AUDIT.md). It records the distinction between completed
translation validation and the still-open universal compiler theorem.

`ResourceCertificateCommand` emits `vm_certificate` from every successful
`sys_certify_*` invocation. This bundles the existing physical execution certificate with
source ownership, opaque service/memory reservations, and full call-return deadlines.
The older generated `certificate` remains available for primitive-trace theorems.
Use **`vm_certificate` for the complete VM admission claim**.

`VMResources.Certificate` and `VMResources.ScheduledCertificate` fix the same parsed file,
machine fields, factory specifications, and program budget across these obligations.
Their `same_source` theorems prove that the service groups expand to the exact physical
source operations (before the scheduled variant's checked permutation).
No external VM result is a Lean premise. No new resource evaluator is introduced.

The bundle exposes both physical and opaque qubit bounds, machine qubit capacity, every
reserved service axis at every time, full-window quantum exclusion, and call completion.
Its physical component retains protocol/lifetime checks, primitive timing bounds, and
the existing lower-bound theorems. Service admission covers gates, factories, decoders,
classical bandwidth, routing bandwidth, and ancilla bandwidth. The existing machine
timing model supplies each operation's duration and readiness.

`Examples/GadgetServices/VMEnvelopeControls.lean` rejects three tempting incomplete proofs:

- A primitive trace fits one gate slot but overlapping opaque reservations need two.
- The last gate ends at 600 ns but a call remains reserved until 1,500 ns.
- Internal gates are disjoint in time but overlapping calls borrow the same data qubit.

These controls also accept the actual declared machine and derive bounds from its generated
`vm_certificate`. They show why a primitive-trace certificate alone is insufficient.

## Parametric local proofs

`WitnessProofs.Family` specializes an already proved family into proof-carrying results.
A recognizer proposes parameters, then the admission guard and exact complete binding list
are checked. Missing, additional, duplicate, or mismatching bindings cannot silently select
a different claim. The claim itself fixes its source, machine, and resource contracts.

`Examples/CallMemory/ParametricProofSynthesis.lean` instantiates the actual parsed `prepare`
gadget. A local proof includes physical execution, exact outgoing memory/protocol states,
all six service declarations, and source expansion at the requested address and timestamp.
`adjacent_calls` composes two such results using `ExecutionComposition.sequential`; the
caller does not reopen the gadget implementation proof. Indices 0 and 99,999 each took
18 elaborator heartbeats in the checked build. This is local proof specialization, not
simulation of 100,000 calls or a complete parametric whole-file VM certificate.

The independent Python audit executes fresh text instances at indices 0, 1, 7, and 99,999.
It checks the changing address/time, physical and reserved peaks, preparation bandwidth,
and explicit release. The same suite executes loops with 0, 1, 2, 3, 10, and 1,000 trips.

## Executable call families

Executable call-family integration is now available in `CallProofFamilies.lean`.
Each family supplies a canonical `SourceServices.Block` with its nested memory/service
registry. Recognition proposes an instance; the existing `CallProofRegistry.lookup`
checks its complete key. A list of families plugs directly into `compileUsing`.
No classical choice extracts executable data from a proposition, and caller assembly
does not re-run the callee's resource checker on a registry hit.

`Examples/GadgetServices/ParametricCalls.lean` proves the actual `pulse` gadget for every
natural qubit identity. Its `instantiate` rule reuses the same memory/service proofs
for closed literal or loop-variable arguments with the proved callee bindings.
`high_index` constructs caller-facing evidence at index 99,999 in 29 elaborator heartbeats.
This is a local identity theorem: it does not assert that every caller owns that identity.

`ParametricCaller.lean` and `ParametricLoop.lean` read `parametric_calls.sysprog` and
`parametric_loop.sysprog`, assemble their callers from these families, admit complete
opaque reservations, and package `vm_from_family` with the canonical physical certificate.
Assembly fuel two suffices for either the sequence or loop and its two call boundaries;
it cannot inspect a callee body. The zero-period loop intentionally runs two calls in
parallel on distinct data qubits. Both programs have physical peak 2, primitive completion
100 ns, and reservations through 1,000 ns. The authored program budget is 2 qubits / 1,500 ns.

Lean and the independent VM reject inadequate gate capacity, missing caller ownership,
and shared-data overlap despite individually valid local proofs. The VM also checks a
1,000 ns call against an invalid 999 ns program deadline and executes identity 99,999
with all 100,000 caller data qubits explicitly allocated. The positive observations match
between the loop-variable and literal-argument programs.

`ParametricCaller.every_call_schedule_lower` quantifies over arbitrary nonnegative start
times for the same two calls and proves a 1,000 ns completion floor. The concrete source
has a checked 1,000 ns completion certificate, so that floor is attained within its fixed
opaque-span contracts. The independent VM also checks four retimings, including reversed
source/time order. A discovered diagnostic bug is fixed: a missed opaque return deadline
now reports the occupied call horizon, rather than incorrectly saying that an earlier
primitive finish exceeded the deadline.

## Time-dependent local call proofs

`SingleGateCall` proves a single-H gadget uniformly in the data identity, positive machine
gate latency, declared span, caller bindings, start expression and unit, active stack, and
loop offset. Its `Context` binds the actual gadget declaration and named resource contracts;
it can be instantiated in different surrounding files without rewriting the local lifetime,
protocol, memory, or service proofs. The gate must fit inside the declared span. Caller
capacity and ownership still require the canonical whole-program admission check.

Its executable family recognizes a one-argument call and refuses unbound arguments or
timestamps and recursive stacks. The registry still checks the complete source key.
`assembled` proves reuse at every positive fuel; `compileUsing` never opens a missing callee.
The earlier `ParametricCalls.instantiate` now uses this rule, preserving its public signature.
This is a supplied implementation family, not automatic discovery of arbitrary gadget proofs.

`TimedParametricLoop.lean` certifies the actual `timed_parametric_loop.sysprog`: three calls
on the same data qubit in adjacent 1,000 ns intervals, with an explicit ancilla preparation
and release on each trip. The loop uses a positive period in microseconds. Both Lean and
the strict VM obtain 2 peak qubits and 3,000 ns completion, with one occupied gate slot and
1 ancilla qubit/us. The full `vm_from_family` includes all source and physical obligations.
Its lower-bound theorem quantifies over every independently admitted retiming/permutation
of the same instructions: 3,000 units of ancilla service work divided by capacity one
requires at least 3,000 ns. Thus this concrete schedule attains the time floor under this
machine. No scheduler-optimality assumption is used.

Additional local proofs instantiate a 250 ns machine gate at offset 700 ns plus a 2 µs
timestamp, yielding a reservation from 2,700 to 3,700 ns. Negative checks cover recursion,
an unbound timestamp, insufficient ancilla bandwidth, and a gate longer than the span.
The independent VM varies gate latency through 1, 250, 1,000 and invalid 1,100 ns, and rejects
insufficient qubit capacity and a 2,999 ns deadline for the mixed loop.

## Automatic finite composite assembly

`CompositeCall.assemble` tries supplied regions first and recursively constructs missing
composite parents through the existing `compileUsing` assembler. It checks the parent's
named service and memory contracts, full child reservation windows, physical lifetime,
returned leases, and nested opaque memory. These checks construct the canonical
`SourceServices.Layout.call`; there is no alternative resource evaluator. A registered
region bypasses the fallback completely (`assemble_hit`).
The fallback covers primitive operations, sequences, finite loops, and calls; guarded
regions still require a supplied proof rather than being silently accepted.

`CompositeCalls.lean` supplies only the symbolic pulse family. The assembler constructs
two levels of parent gadgets: an envelope contains a shifted batch, whose positive-period
loop mixes three pulse calls with explicit ancilla preparation and release. Two envelopes
run concurrently on disjoint data/private qubits. The complete scheduled VM certificate
checks the permutation from expanded source order into interleaved execution order.

Both Lean and the strict VM obtain physical peak 4 and primitive finish 3,500 ns, while
the opaque reservations remain occupied until 4,000 ns. The source theorem proves a
4,000 ns floor for every retiming of these same outer call contracts. The emitted schedule
attains that floor. All six service axes are admitted at every time. A completed envelope
is registered and reused at fuel one, which cannot inspect either child body.

Negative cases cover a parent understating its children's ancilla service demand, parent
qubit/gate budgets, insufficient machine ancilla bandwidth, a 3,999 ns deadline, and data
sharing during the outer idle tail. Removing releases is refused even when qubit budgets
are enlarged enough to accommodate the leaked allocations.

This closes automatic finite mixed nested source assembly around supplied proofs. Initial
parent construction still checks the flattened physical lifetime trace and enumerates
finite loop trips. Registry reuse is exact-key reuse; automatic reconstruction of a complete
source-indexed composite certificate at new parameters remains open. The clock transport
rules below cover execution, service reservations, and opaque memory events. The source/service
block alone is not a quantum or protocol theorem: the example's full VM certificate also
contains the independent physical/protocol and source-ownership obligations.

## Uniform clock transport for arbitrary finite composites

`ClockTranslation` proves interpreter equalities for arbitrary finite instruction lists
and arbitrary incoming lifetime/protocol states. A nonnegative clock offset moves operation
starts, lease readiness, route readiness, measurement readiness, decoder completion, and
the last-start clocks together. It preserves successful and refused runs. `execution`
transports an existing `ExecutionComposition.Certificate` without re-running either
interpreter, retaining the same peak bound. The machine and resource identities stay fixed.

`ClockServices` proves equality of every canonical service weight and peak under the same
translation, including declared factory traffic. `group` transports an arbitrary certified
composite profile. `reserved_all_times` preserves whole-program admission, including times
before the shifted epoch. Bandwidth counts and operation durations are never rescaled.

`ClockFrames` proves the matching transition/run equalities for opaque enter/leave events
and caller primitives. Borrowed/private identities and slot counts remain unchanged;
returned leases and complete call intervals move together. The reserved peak is preserved.
These are transport rules over mapped event lists, not a new call-memory interpreter.

`ClockProofs.lean` instantiates the symbolic execution, service, and opaque-memory rules
with the actual nested composite example. `composite_delayed.sysprog` adds 700 ns at the
program boundary. Independent full VM admission checks its exact text and the equality
of its physical operations and opaque event sequence with the translated originals.
Its physical finish is 4,200 ns, its outer return horizon is 4,700 ns, and both physical
and reserved qubit peaks are 4.

The strict VM also shifts the existing mixed protocol/factory workload by 1 ns, 700 ns,
and one second. Every service axis is exercised and its peak stays unchanged. Partial
translation is rejected: moving the callee but leaving a consumer at its old time violates
outer ownership, or decoder readiness when their data footprints are separated.

The symbolic rules take the translated incoming state explicitly. They do not claim any
resource is allocated/ready merely because a call time changed. Rebinding arbitrary scalar
parameters that change work or loop counts and transporting the entire indexed whole-file
certificate still need additional proofs. Indexed source layouts now transport under uniform
epoch changes, as described below. Identity transport for equal-work
instances is described below. The delayed
whole-file certificate is currently checked independently of the symbolic transport.

## Injective identity and equal-work parameter transport

`IdentityTransport.Renaming` gives separate injective maps for qubits and classical records,
preserving register tags. `OpImage` is a decidable, local relation between two instructions
under two scalar environments. It compares their evaluated operand lists, allocation/release
and workspace lists, record lists, validity flags, opcode payloads, and start times. It does
not ask for successful execution, a final ledger, or a resource bound. The opcode constructor
and payload syntax stay fixed; payload values must agree across the two environments.

`memory_run` and `protocol_run` prove equality of the existing interpreters under the
renamed incoming state. They preserve failures as well as successes. `execution` reuses an
arbitrary finite execution certificate with the same peak bound. `OpImage.comp` composes
local relocation equations, so nested rebasing need not re-prove interpreter correctness.

`IdentityServices` preserves all six service loads and peaks, including declared factory
traffic, and reuses a certified group's complete reservation. It also preserves the factory
implementation-contract admission check. `IdentityFrames` proves the opaque call-memory
transition/run equalities: private slots remain reserved until return, and every borrowed,
private, and returned identity uses the same injection. Neither module weakens encapsulation.

`MixedSystemCalls/IdentityProofs.lean` applies these rules to the actual mixed workload with
loops, nested calls, routing, decoding, magic production, explicit workspace release, and
frame updates. `mixed_renamed.sysprog` swaps data indices 0/1 and moves ancilla indices by
100, syndrome indices by 200, and ordinary record indices by 20. Virtual address bounds
increase; the machine's live-qubit budget stays 6. The strict VM observes 54 operations,
23,800 ns, and physical/reserved peaks of 6. Physical classical traffic peaks at 21 bits/us;
opaque caller reservations require 40 bits/us. A symbolic one-gate example also transports
the address parameter for every natural base and offset. The relocated program's concrete
upper bound is paired with a 10,000 ns factory-work lower bound for every admitted retiming
of the same instructions; the 23,800 ns schedule is not claimed optimal.

The target text receives independent full VM admission, and local instruction/action images
are kernel-checked against its actual expansion. Canonical event images follow from the
ordering transport rules below. This is not yet an automatic transformation
of every source-indexed whole-file certificate. General loop-count/work-changing parameters,
source-layout reconstruction, quantum denotation transport, and the OCaml executable refinement
remain separate obligations. The resource/protocol relation must not be used as a quantum
correctness relation: it intentionally compares the fields those existing checkers inspect.

## Canonical ordering transport from local actions

`OrderingTransport` preserves the existing stable time and time/rank sorts under a local
relation that preserves their keys. Equal-time events retain their relative order; distinct
timestamps are not assumed. The proof uses the canonical sort's existing specification.

`ActionTransport.events_images` derives the complete opaque event correspondence from
unsorted primitive/call action images, including the generated call identifiers. Its
`memoryCertificate` transports a complete `CallMemory.Certificate` to the renamed inputs,
preserving ownership, closure and the peak ledger without executing that ledger again.
`operations_ordered` similarly derives physical instruction correspondence after sorting.

`NestedOrderingTransport.schedule` handles mixed primitive/nested-call trees, preserving
scope paths and the hierarchical tie rule. A callee's final release precedes its return;
an inner return precedes the outer return; completed calls precede subsequent caller work.
This is not a global return-first sort, which the existing boundary counterexample rejects.
The relation requires the same call structure and intervals, with a local `OpImage` for
each primitive. It does not by itself reconstruct an indexed source layout or establish
that arbitrary OCaml output has this relation to its QEC input.

`MixedSystemCalls/OrderingProofs.lean` reuses the mixed program's opaque memory certificate
from its action images and derives physical and hierarchical event images for its actual
canonical source plans. A second fixture, `boundary_relocated.sysprog`, moves an ancilla
to index 37 with the physical budget still 2. Release, inner return, outer return and
caller reuse all occur at 1,000 ns in that order; the complete program finishes at
1,100 ns with peak 2. The Lean example also checks zero-span enter/leave ordering.
Independent VM tests accept the relocated and delayed boundary schedules and reject
caller reuse at 999 ns and an ancilla release after return. The concrete text still gets
independent full VM admission, including all machine-service checks.

## Source-indexed epoch transport

`MixedPlanDeterminism.layout_unique` proves uniqueness of the entire canonical nested plan,
including empty calls, return times and loop scopes. Equality of erased primitive traces
alone would not prove this: an empty call has no primitive instruction to compare.

`MixedPlanClock.block` transports a previously proved source plan from an arbitrary offset
to that offset plus any natural delta. It derives the indexed `MixedSourcePlan.Layout`
directly from the original proof. No new source expansion, closure computation or fuel
premise is needed. Loop origins, periods, arguments, local bindings and active call stacks
stay fixed. The proof shifts every nested call and every loop trip exactly once, after
conversion to nanoseconds. `agrees` identifies any independently constructed plan at that
new offset with this transported plan. `physical_order` and `schedule` transport the
canonical physical and hierarchical event orders without checking new sorted lists.

`ClockCompletion.completion` proves exact physical completion translation for nonempty
traces; an empty trace still completes at zero. `SourceClockCompletion.unshift` relates
every shifted source completion event to an original event, including empty-call returns.
Its `deadline` theorem transports a proved source upper bound without rerunning the
completion checker. These theorems concern uniform translations of concrete schedules.
They neither assert optimality nor turn an observed makespan into a retiming lower bound.

`GadgetServices/ScopedOffsetProofs.lean` applies the rules to `scoped_offset.sysprog`.
A zero-period caller loop invokes two disjoint envelopes concurrently; their inner loops
run from 2 through 4 with a 1 microsecond period and explicit ancilla allocation/release.
The base text receives full independent Lean VM admission: 18 physical instructions,
10 calls, peak 4 qubits, physical completion 3,500 ns and last return 4,000 ns. For every
natural delta, the translated source plan has physical completion exactly `3500 + delta`,
source completion at most `4000 + delta`, and the transported execution keeps peak 4.
All six whole-call service reservations remain within the original machine capacities.
The strict VM checks delays 0, 1, 700 and one billion nanoseconds and still rejects reduced
ancilla bandwidth (`SERVICE_CAPACITY`) and reduced qubit capacity (`QUBIT_CAPACITY`).
An existing empty nested-call fixture also confirms that shifted return horizons do not
change its zero physical completion time.

Execution transport continues to take its translated incoming state explicitly. This
source-layout result does not yet transport an arbitrary whole-file certificate from the
canonical initial state at time zero, nor arbitrary work-changing or identity parameters.

## Complete local lifetime contracts under identity rebinding

`IdentityCallContract.lifetimeContract` transports the entire canonical local lifetime
contract from local `OpImage` equations. It derives the target's borrowed inputs after
stable chronological ordering, preserves duplicate elimination, and reuses the lifetime
execution proof. Its obligations include input preservation, all instruction windows,
the peak budget, returned-ancilla count and return readiness. No target lifetime run is
an input to the rule. Register identities may change injectively; timing, work and authored
budget fields remain fixed.

`IdentitySourceSummary.localMemory` transports the nested opaque-memory certificate with
the newly derived borrowed inputs. `memorySummary_image` proves that combining it with
the transported physical contract produces exactly the renamed canonical caller summary.
The private reservation, private keys and returned leases follow from the contracts;
they are not independently guessed or replaced with zero values.

`CallStorage/IdentityContractProofs.lean` rebinds the actual `produceMagic` argument from
0 to 40, while its body still uses the same `base` formal. Local instruction images bind
the source and target expansions. The original lifetime and six-axis service certificates
are reused, and the canonical summary agrees with independent admission of the target
text. The gadget peaks at 3 qubits, releases its two factory-workspace qubits before
returning one output at ancilla 40, and finishes at 6,000 ns. The caller releases that
output explicitly. Its virtual address bound is 43; that bound is not its physical peak.

The same example module transports the `checkedPair` composite contract across the
existing mixed-program relocation. Its nested loop and repeated operand uses still
borrow exactly one data qubit (target index 1), peak at 2 qubits and return no ancillas.
The strict VM rejects a wrong returned identity, early caller release and unreleased
factory workspace. Separate mutations remove each of the six machine service capacities.

These local constructors do not yet automatically reconstruct every source-indexed
`SourceServices.Layout` or registry under arbitrary parameter changes. The demonstrated
target source expansion is checked independently; the local lifetime proof is transported.
They also do not establish quantum equivalence of the compiler's source and target.

## Whole loop callers from rebound local contracts

`CallContractAssembly.LocalProof` packages the existing local lifetime and opaque-memory
certificates, their peak bounds, and the exact returned-lease permutation. `withFields`
allows a different enclosing program budget only when the named gadget budget and return
count remain unchanged. `rebind` transports this package through injective local instruction
and action images, including factory workspace and returned outputs.

`CallContractAssembly.closeBody` binds the package to the actual source call, evaluated
arguments, call stack, start and finish. It checks closed span expressions and all six
parent service reservations, then constructs the canonical source layout and registry.
It does not call either callee lifetime or opaque-memory certifier. Child source/service
layouts are still supplied, and whole-caller ownership and capacity remain required.

`CallStorage/ReboundPairProofs.lean` reads `rebound_pair.sysprog`. Its zero-period loop calls
`produceMagic(40 + 3*i)` twice. One original local proof is rebound at both argument values;
the caller is assembled through the existing executable family registry and `compileUsing`.
The caller explicitly releases both returned outputs. The complete VM bundle retains the
independently checked physical execution, so this is not yet elimination of whole-trace
physical checking. Recognition and instruction images in this regression cover `Fin 2`,
not arbitrary loop sizes or automatic discovery of gadget proof families.

The concurrent schedule takes 6,000 ns, peaks at 6 qubits and reserves 2 units on every
service axis. Reducing any individual service capacity to 1 is rejected by the independent
VM; Lean also checks refusal at 5 qubits, 1 decoder and 1 qubit/us ancilla bandwidth.
Aliasing both call bases or omitting the caller's output releases is rejected.
Starting production at 999 ns is rejected with `QUBIT_BUSY`: preparation finishes at
1,000 ns. This mutation independently exercises the dependency used in the time-floor proof.

The lower bound has two separate proofs. The opaque-call proof quantifies arbitrary call
start times and cleanup under the fixed 6,000 ns contract. The stronger physical source
path proves that preparation of output 40 must finish before production uses it. The
existing `SourceScheduleBounds.path_lower` derives 1,000 + 5,000 ns for every legal retiming
that preserves source quantum/record streams, without using emitted starts or gadget spans.
`PersistentFootprint.every_schedule_floor` proves a 3-qubit floor from one output and its
two simultaneous workspace qubits. No minimum of 6 qubits is claimed across schedules.

`rebound_pair_sequential.sysprog` executes the same instructions sequentially: 3 qubits,
12,000 ns, and 1 unit on every service axis. The Lean comparison checks the same-instruction
relation and complete VM admission; the independent VM checks the same observations.
Thus these examples attain the time floor and space floor with different schedules.

## Automatic local templates and identity inference

`IdentityInference.propose` constructs register-preserving finite permutations from actual
operand, allocation, workspace, release, record and opaque-frame identities. The proposal
is then checked against the existing `OpImage` and `ActionImage` relations. It cannot
authorize aliasing, drop a release, alter a record dependency, change an instruction count,
or reuse a different timestamp. Successful inference supplies the equations to the existing
local proof transport; no handwritten renaming or target lifetime execution is required.

`CallTemplateSynthesis.seed` constructs a local template with the canonical lifetime and
opaque-memory certifiers, checking its named budget, returned identities and peak bounds
once. `instantiate` evaluates the actual source arguments, builds the target source/service
layout, infers its resource permutation, transports the seed proof, and closes the call
against the full parent service reservation. `assemble` applies these rules to finite mixed
call/loop structure. Missing templates and unsupported specializations are refused; there
is no hidden fallback to a target callee lifetime or opaque-memory interpreter.

`CallStorage/AutomaticTemplateProofs.lean` reconstructs the previous real loop caller without
its handwritten `Fin 2` recognizer or images. It also automatically infers the entire mixed
54-instruction relocation, including the data swap, syndrome/classical records and nested
frames, and reuses its execution proof. Refusal controls cover removed release instructions,
changed times and output/workspace aliasing.

`CallStorage/AutomaticNestedProofs.lean` reads `automatic_nested.sysprog`, checks one seed for
`produceMagic` and one for `envelope`, and specializes four nested invocations at descending
bases `100 - 3*i`. No per-instance bases, maps or image proofs are supplied to assembly.
The complete admitted caller has 16 primitive instructions, 12 peak qubits, a 6,000 ns
runtime, and physical/reserved peaks of 4 on every service axis. Independent VM tests also
check 0, 1, 2, 3, 5 and 8 loop trips against hand calculations and reject each capacity
reduction, shared factory workspace and leaked returned outputs.

Factory-capacity controls now update the redundant scheduling header consistently and
require `SERVICE_CAPACITY`. This fixes earlier tests that could stop at `HEADER_MISMATCH`
before exercising the intended resource invariant.

This is automatic specialization of a checked finite seed, not a theorem for arbitrary
work-changing parameters. Source/service reconstruction still visits the local body, and
the complete VM bundle still checks the physical trace. It is not yet a constant-cost
whole-paper proof generator. Identity images establish resource/protocol transport, not
quantum equivalence between QEC and SysProg.

## Remaining end-to-end obligations

This interface does not prove universal correctness of the OCaml QEC compiler. Finite seed
proofs and compatible identity specializations can now be synthesized with the canonical
checkers and transport rules. Synthesizing universally quantified work-changing families
and complete parametric whole-file source admission remain separate work. Uniform clock
and injective identity transport are proved at the execution, service, and opaque-event
layers. Uniform epoch changes also transport the indexed mixed source layout; integrating
arbitrary time/work parameter changes into automatic template specialization remains open.
The complete VM examples still check primitive physical
execution independently; they do not replace that check for arbitrary large programs.
The existing schedule-independent lower-bound theorems still require their same-instruction
or CFG premises; this bundle does not claim the concrete scheduler is globally optimal.

On 2026-09-09, `scripts/vm_audits/audit_system_paper_inputs.py` refused all three current paper artifacts
with `MISSING_SPEC`: their legacy text has no machine and program specification blocks.
The script records SHA-256 hashes of the exact byte snapshots sent to the strict parser.
It performs no execution and claims no paper resource theorem. These inputs must be
regenerated consistently with explicit machine/factory assumptions and resolved table
inputs before full physical paper certificates can be constructed. Prepending a default
machine to legacy schedules would not establish that consistency. Source-level paper
theorems elsewhere in the repository are distinct from this physical VM obligation.

Reproduce from the repository root:

```text
lake build FormalRV.Examples.GadgetServices.VMEnvelopeControls FormalRV.Examples.CallMemory.ParametricProofSynthesis FormalRV.Examples.LocalGadgetScaling.Bounds FormalRV.Examples.CallBoundary.Proofs FormalRV.Examples.CallCompletion.Proofs
lake build FormalRV.Examples.GadgetServices.ParametricLoop
lake build FormalRV.Examples.GadgetServices.TimedParametricLoop
lake build FormalRV.Examples.GadgetServices.CompositeCalls
lake build FormalRV.Examples.GadgetServices.ClockProofs
lake build FormalRV.Examples.MixedSystemCalls.IdentityProofs
lake build FormalRV.Examples.MixedSystemCalls.OrderingProofs
lake build FormalRV.Examples.GadgetServices.ScopedOffsetProofs
lake build FormalRV.Examples.CallStorage.IdentityContractProofs
lake build FormalRV.Examples.CallStorage.ReboundPairProofs
lake build FormalRV.Examples.CallStorage.AutomaticNestedProofs
python -m unittest discover -s ftq_vm -p "test_*.py"
python scripts/vm_audits/audit_local_system_resources.py --output compiler/_scratch/resource-review/VM_ENVELOPE_FRESH_AUDIT.json
python scripts/vm_audits/audit_system_paper_inputs.py --output compiler/_scratch/resource-review/PAPER_VM_READINESS.json
```

The final command intentionally exits with status 1 when an input is refused.

Validation on 2026-09-09: the listed Lean build completed successfully (2,104 jobs),
all 148 Python VM tests passed, and the independent audit passed 34 freshly compiled
fixtures with unchanged nested artifacts and both compiler-generated Lean exports.
The readiness script accepted `symbolic_prepare.sysprog` and refused the three paper
snapshots as described above. New proof declarations passed `#verify_clean` without
`sorry`, `native_decide`, or additional axioms.

The subsequent executable-family regression build passed 2,105 jobs, including complete
literal and loop callers. The added arbitrary-retiming lower bound is checked separately
with the same caller/loop targets. All 154 VM tests passed, and 34 freshly compiled fixtures
again matched their expected results and unchanged checked exports. The paper-readiness
check still refused all three unchanged legacy snapshots; no complete paper VM theorem
is claimed by these tests or certificates.

The time-dependent family build passed 2,090 jobs, including the mixed loop, previous
parametric callers, VM envelope controls, and parametric call-memory synthesis. All new
proofs passed `#verify_clean`. All 157 Python VM tests passed; the separate compiler audit
again passed 34 freshly compiled cases with unchanged nested artifacts and checked exports.
Logs: `compiler/_scratch/resource-review/timed-family-final-lean.log`,
`timed-family-final-python.log`, and `TIMED_FAMILIES_VM_AUDIT.json` in the same directory.

The composite assembly build passed 2,074 jobs; every new declaration checked with
`#verify_clean` passed. All 162 VM tests passed, and the separate compiler audit passed
34 freshly compiled cases. Logs in the same directory: `composite-examples-lean2.log`,
`composite-final-python.log`, and `COMPOSITE_FAMILIES_VM_AUDIT.json`.

The clock-transport build passed 2,081 jobs, including the symbolic opaque-memory proof
and the independently admitted delayed text. All new declarations checked with
`#verify_clean` passed. All 166 Python VM tests passed, and 34 freshly compiled cases
passed the separate audit. The three paper snapshots remain unchanged and are still
refused for missing specifications. Logs in the same directory: `clock-final-lean2.log`,
`clock-final-python.log`, `CLOCK_TRANSPORT_VM_AUDIT.json`, `CLOCK_DELAYED_VM.json`,
and `PAPER_VM_READINESS_CLOCK.json`.

The identity-transport final build passed 2,081 jobs, including the actual instruction/event
images, symbolic address-parameter rule, factory admission transport, and the arbitrary-retiming
lower bound. All new proof gates passed with only standard Lean axioms. All 170 Python VM
tests passed, and the compiler audit passed 34 freshly compiled fixtures with unchanged checked
exports. The three paper snapshots still fail strict readiness with `MISSING_SPEC`.
Logs in the same directory: `identity-final-lean.log`, `identity-final-python.log`,
`IDENTITY_TRANSPORT_VM_AUDIT.json`, `IDENTITY_RENAMED_VM.json`, and
`PAPER_VM_READINESS_IDENTITY.json`. The relocated text's SHA-256 is
`e54da824c3cb01bd62d1b734b2bd3cd0f5ed3d074cf184e54c1c259c97e1c4e4`.

The ordering-transport build passed 2,087 jobs, including the transported memory certificate,
mixed nested source plans and the complete relocated boundary certificate. All new proof
gates passed using only standard Lean axioms. All 174 Python VM tests passed; the independent
compiler audit passed 34 freshly compiled fixtures with unchanged checked exports. The
three paper snapshots remain unchanged and are refused with `MISSING_SPEC`.
Logs in the same directory: `order-examples-lean2.log`, `ordering-python.log`,
`ORDERING_TRANSPORT_VM_AUDIT.json`, and `PAPER_VM_READINESS_ORDERING.json`.

The source-offset final build passed 2,093 jobs, including the preceding ordering examples,
source-plan uniqueness, arbitrary-offset indexed layout and both completion rules. All new
proof gates passed with only standard Lean axioms. All 179 Python VM tests passed, and the
independent compiler audit passed 34 freshly compiled fixtures. The three unchanged paper
snapshots still fail strict parsing with `MISSING_SPEC`.
Logs in the same directory: `scoped-offset-final-lean.log`, `scoped-offset-final-python.log`,
`SCOPED_OFFSET_VM_AUDIT.json`, `SCOPED_OFFSET_VM.json`, and
`PAPER_VM_READINESS_SCOPED_OFFSET.json`. The new fixture's SHA-256 is
`dbe15d6b20516973c024bb01882c779c12c30820965af7995290bc373b80688c`.

The local-contract rebinding build passed 2,098 jobs, including the earlier source-offset
and ordering examples. All new proof gates passed with only standard Lean axioms. All 184
Python VM tests passed, and 34 freshly compiled fixtures passed the independent compiler
audit. The unchanged paper artifacts remain refused with `MISSING_SPEC`.
Logs in the same directory: `identity-contract-final-lean.log`, `identity-contract-python.log`,
`IDENTITY_CONTRACT_VM_AUDIT.json`, `IDENTITY_CONTRACT_VM.json`, and
`PAPER_VM_READINESS_IDENTITY_CONTRACT.json`. The rebound magic fixture's SHA-256 is
`3ef3975d318c2f436fd707ccb776e6a99f6aee64dd6ee326e5116df72b8356bd`.

The rebound whole-caller build passed 2,094 jobs. The local-contract constructor, reused
loop caller, both full VM certificates, causal 6,000 ns floor, 3-qubit storage floor and
same-instruction sequential comparison all passed their `#verify_clean` gates. All 191
Python VM tests passed; the separate compiler audit passed 34 fresh fixtures and unchanged
checked exports. All three unchanged paper snapshots still fail with `MISSING_SPEC`.
Logs in the same directory: `rebound-caller-final-lean3.log`, `rebound-caller-python.log`,
`REBOUND_CALLER_VM_AUDIT.json`, `REBOUND_CALLER_VM.json`, and
`PAPER_VM_READINESS_REBOUND_CALLER.json`. Fixture SHA-256 values:

- Concurrent: `6a9558d67a89212a5ee82013f6d6cef435051786b6f377abe6a8b64699793507`.
- Sequential: `3c1fbcb607b0e716361fa7d95568521399254663563d3f9298185cb8b3a98a17`.

The automatic-template final build passed 2,098 jobs. All new proof gates passed with
only standard Lean axioms. All 196 VM tests passed, including corrected runtime factory
capacity controls; the independent compiler audit passed 34 freshly generated fixtures.
The unchanged paper snapshots remain refused with `MISSING_SPEC`.
Logs in the same directory: `automatic-templates-final-lean.log`,
`automatic-templates-python.log`, `AUTOMATIC_TEMPLATES_VM_AUDIT.json`,
`AUTOMATIC_NESTED_VM.json`, `AUTOMATIC_TEMPLATES_FINAL_AUDIT.json`, and
`PAPER_VM_READINESS_AUTOMATIC_TEMPLATES.json`. The nested fixture's SHA-256 is
`64f52d91f35ba6976f62f03a0c375a625b001b8f45c4f01f3340713f72d65b4c`.

### Quantified pulse work and small scheduled code checks

`SourceLoopAssembly` constructs a canonical source block from an indexed local body proof,
without finite seed enumeration. `Examples/CallMemory/PulseFamily.lean` applies it at every
natural loop count and start epoch, composes physical execution with `IterationResources`,
and binds the result to the actual file's machine and budget. Its million-call application
does not evaluate a million-operation checker. The full opaque VM certificate is currently
checked for the concrete pulse witness; general composite memory/protocol synthesis remains open.

`Examples/ScheduledExtraction` adds LP2 and Steane source-code checks and complete VM resource
certificates, slower reset/decoder cases, parallel and serial opaque-call schedules, and a
nonzero record-frame producer/decoder. It proves explicit allocation/record SSA and per-check
observable correctness in execution order. The deliberately late-H fixture is refused by
both the existing named-dependency condition and the independent VM.

The small examples exposed and fixed a compiler scheduling defect: local-zero R2 gadget
frames were summarized before the renderer's address rebasing. Using the existing export
transformation removes false dependencies and restores real record dependencies. The actual
optimizer now obtains the verified LP2 parallel schedule at 17400 ns instead of 32800 ns.
The example README records exact bounds, reproduction commands, and remaining proof boundaries.
No paper program was changed or newly claimed verified in this work.

`QecInputs.lean` additionally checks the code sections of all six actual QEC input byte strings
with the independent Lean declaration reader. Their parsed stabilizers equal those used in the
execution-order circuit proofs. The subsequent `InputPrograms.lean` checks close direct-extract
program-body reading for all six fixtures; universal whole-compiler refinement remains open.

Validation: the resource/example build passed 3790 jobs and the additional input-association
target passed 3793 jobs including dependencies, with every new proof gate accepted using only
standard Lean axioms. All 204 VM tests passed. The fresh 37-case audit had the expected outcomes,
and all 29 regenerated artifacts matched the example bytes exactly. Logs and hashes are under
`compiler/_scratch/resource-review/`: `scheduled-extraction-final-lean2.log`,
`scheduled-extraction-qec-inputs-final.log`, `scheduled-extraction-vm-final.log`, and
`SCHEDULED_EXTRACTION_AUDIT.json`.

### Parameter-dependent contracts and complete small QEC inputs

`QuantifiedCallSynthesis` assembles arbitrary parameter-dependent local contract providers;
it does not require a fixed trace template. `SymbolicCallContract` provides a proof-driven
constructor that agrees with canonical call admission and proves iteration service admission
from local profiles. `SingleGateContractFamily` reuses the existing universal H implementation.
The actual mixed-loop certificate uses this new synthesis path, and a symbolic batch admits a
million iterations without evaluating its full service checker.

The nested two-batch examples have complete VM certificates, explicit-release and allocation-SSA
proofs, and all-six-axis machine admission. With launch delay 700 ns the result is 2 qubits /
5700 ns. The zero-delay file attains the independent all-retiming floors of 2 qubits / 5000 ns.
The complete wrapper's nested parents are still constructed once by the finite composite checker.
The subsequent batch-body development below replaces full-loop memory/protocol rechecking for
that body. Full QEC/SSA compiler refinement is not asserted. Details and boundaries are in
`QUANTIFIED_FAMILIES.md`.

Final validation passed 3828 Lean jobs and all 210 VM tests. A fresh OCaml build reproduced all
29 small extraction artifacts exactly; 12 independent positive artifact audits matched their
hand expectations. New negative tests cover leaks despite spare capacity, child-return spans,
preparation bandwidth and forbidden shared-data overlap. Logs in
`compiler/_scratch/resource-review/`: `quantified-families-final-lean2.log`,
`quantified-families-vm-final.log`, `quantified-input-fresh.log`, and
`QUANTIFIED_FAMILIES_AUDIT.json`.

### Symbolic mixed-batch bodies

`CallMemoryIterations` preserves global call IDs and canonical event ordering while composing
local memory proofs. `ReservationComposition` admits mixed child groups through local envelopes,
including overlapping envelopes when their complete profiles fit. Both reuse the existing
memory and service definitions.

`Examples/GadgetServices/BatchSourceFamily.lean` binds arbitrary-count memory and physical traces
to the actual parsed batch gadget. `BatchSourceServices.lean` admits its six service profiles.
`BatchExecutionFamily.lean` supplies protocol execution, allocation SSA, upper time
`epoch + 1000*n`, and independent retiming floors `1000*n` ns and two qubits for nonempty batches.
The million-trip memory corollary reuses the universal proof. Closing the complete parametric
gadget contract still requires borrowed-input/return inference, runtime budget conditions, and
caller-scope transport; these body theorems do not claim a full universal wrapper certificate.

The independent VM audit covers seven count/epoch combinations through 1002 iterations.
All 212 VM tests pass, including early-release and slower-preparation refusals. Evidence:
`compiler/_scratch/resource-review/BATCH_FAMILY_AUDIT.json` and `batch-family-vm-full.log`.

September 9 follow-up: `BorrowedInference` and `BatchStorageFamily` infer and prove the batch's
canonical lifetime interface, including zero iterations. `BatchLocalContract.source_proof`
combines it with the opaque-memory proof for the actual source body, at arbitrary count/base/epoch
on the original machine with data input zero, subject to the authored runtime budget.
This removes the batch's local input/return/physical-memory assembly gap described above;
general automatic scope reconstruction and universal compiler correctness are still open.

Three additional nested `.sysprog` fixtures vary preparation latency, gate latency, and ancilla
bandwidth. Their certified final times are 2000, 4500, and 8750 ns with two qubits. Each has a
matching lower bound for every admitted same-instruction retiming. `MachineBatchFamily` proves
symbolic batch admission and time bounds over machine parameters. See
`Examples/GadgetServices/MACHINE_VARIANTS.md`. The updated full VM suite passes 214 tests.
