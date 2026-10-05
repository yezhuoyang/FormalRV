# Guarded instruments and local gadget proofs

These hand-authored SysProg fixtures test ideal quantum/control execution of the actual parsed
syntax. They are not OCaml compiler outputs and do not establish universal QEC lowering correctness.
Every fixture has explicit unit-bearing machine and program specifications; both gadgets in
`calls.sysprog` have resource specifications. These resource specifications are **not certified**:
guard selector traffic has no agreed charging implementation yet. The production resource VM
deliberately rejects retained guards with `UNSUPPORTED_CONTROL`.

`branching.sysprog` measures data wire 0. Its false outcome skips the entire guarded body and
contributes one branch. Its true outcome measures wire 1 and conditionally applies X to wire 2,
then applies H regardless of that second outcome. There are three branches, not four. The
declarations propose 3 physical qubits and 800 ns; this time excludes unresolved guard-read costs.

`calls.sysprog` measures wire 0 and, on its true outcome, loops over indices 2 and 3 with a 500 ns
period. Each iteration calls `wrapper`, which calls `pulse` 50 ns later. Global `g = 2` gives H
on wires 2 and 3 at 350 ns and 850 ns. The program declares 4 qubits and 1000 ns, again subject
to guard-read admission. A wrapper reserves 200 ns although its pulse finishes after 150 ns.
That declared call boundary remains part of the resource contract; the quantum interpreter does
not derive resource admission from the last executed gate.

## Lean guarantees

- `SystemInstrument` reuses the existing branch state, error type, branch collector and loop
  executor. It interprets SysProg sequencing, grouped XOR guards, loops and actual gadget lookup.
  Guards snapshot their selector once on entry. Calls evaluate actual arguments before entering
  a scope consisting of callee formals and global bindings. Call fuel bounds nesting only.
- `SystemInstrumentConservation.Conserves` requires successful execution, preserved branch
  invariants and conserved additive weight. Errors cannot satisfy it for a valid input.
- Its `Requirements` and `execute_conserves_scoped` require contracts only for actual syntactic
  occurrences. Loop proofs quantify over their indices. `dispatch_conserves` exports a proved
  gadget body through the real lookup/arity/argument dispatcher, keeping internals opaque.
- `SystemInstrumentQuantum` instantiates this contract with matrix positivity and quantum
  trace, reusing the existing projective measurement and Kraus positivity laws. It also proves
  that duplicating a skipped trace-one branch breaks normalization.
- `Controls.lean` kernel-checks observations of both parsed files, grouped parity semantics,
  call fuel, loop offsets, and scope isolation. Its leaf logs control flow, not quantum states.
  Two deliberately non-SSA control tests overwrite a guard selector to distinguish the enclosing
  entry snapshot from a fresh nested read; they are not machine-admissible programs.
- `Quantum.lean` interprets the actual H/X/Z-measurement leaves with padded physical matrices,
  rejects unsupported registers/addresses/opcodes, and proves successful, positive, total-trace
  preserving execution for both parsed files. The pulse family is proved uniformly in its input
  address and start time. The wrapper and caller consume its exported contract without unfolding
  the child's quantum body. The branching proof includes an untouched reference wire.

Decoder effects here are noiseless identities on already recorded measurement bits. These proofs
do not establish a noisy decoder, machine admission, source QEC observable correctness, or universal
compiler SSA preservation. Those remain separate obligations. A proof of equal executions alone
can permit matching errors; the conservation theorem supplies the explicit successful execution.

## Independent audit

`ftq_vm/test_guarded_instrument.py` interprets this limited control subset independently, using
the real text parser and dense complex-vector primitives. It compares complete physical branches
against manually constructed operator sequences on entangled inputs and checks total probability.
It also tests snapshot/re-read mutations, parity grouping, call fuel, missing skipped calls and
continued resource refusal. It does not modify or bypass the production resource checker.

Run `python -X utf8 scripts/vm_audits/audit_guarded_instrument.py
FormalRV/Examples/GuardedInstrument/VM_AUDIT.json` as one command to regenerate the hash-linked
audit. Its JSON explicitly records `resource_admitted: false`; it is testing evidence, not a Lean
premise. The targeted Lean modules and the complete 291-test VM suite pass at this checkpoint.

## Branch traces and reusable physical summaries (2026-09-11)

`SystemInstrumentTrace` observes the existing executor by wrapping its physical leaf. Each event
retains the actual instruction, lexical environment and absolute call/loop offset. Projection
recovers every original quantum state and record, in the same outcome order, with the same errors.
The proof covers every control constructor and arbitrary call depth; successful original execution
also gives successful traced execution. It does not discard zero-weight measurement outcomes.

A gadget proves a fresh local trace summary once. The history-extension theorem appends that delta
to any caller history. The summary exports directly through `SystemInstrumentSummary` and the
existing `SystemGadgetRegistry`; no second caller-composition interpreter is introduced. Guarded
summaries use the actual selector at entry and preserve the single untouched skipped state.
An execution error cannot satisfy a successful local summary.

`Traces.lean` checks both parsed files' precise event starts, evaluated qubit addresses, record
reads/writes, call fuel and guard snapshots. `TraceContracts.lean` proves the parsed pulse's matrix
action and trace uniformly in the admitted address and arbitrary start, input matrix, records and
caller history. The wrapper consumes that contract without unfolding the pulse body. The registry
then automatically replaces the guarded caller's loop calls by those summaries; projecting the
result recovers the original physical execution. Missing contracts and out-of-range or wrong-arity
instances are rejected. This is a proof for the fixtures, not universal compiler correctness.

The independent audit checks the same exact start sequences:

* Branching: `[0,100]`, `[0,100,300,400,700]`, `[0,100,300,400,600,700]` ns.
* Nested calls: `[0,100]`, `[0,100,350,850]` ns.

Additional controls retain zero-weight outcomes and prepend an independent caller operation before
the cached-call example. Primitive traces do not include guard-evaluation events or opaque-call
reservations. Their final event is therefore **not** a certified program completion time. Selector
costs, conditional ownership/protocol returns and machine admission remain explicit open work;
the production VM continues refusing both guarded files.

Validation at this checkpoint: all 34 new trace/summary proof gates pass; the complete VM suite
passes 412 tests. Direct production VM runs also reproduce 6000 ns / four qubits for
`IdleMaintenance/atomic_decode.sysprog` and 4000 ns / four qubits for its scheduled counterpart.

## Compiler-emitted selector service (2026-09-11)

`guard_read.sysprog` is exported by `compiler/test/guard_read.ml` from the actual R2 guard helper.
Two measurements finish at 1000 and 2000 ns. Decoding the selector occupies `[2000,4000)`.
The explicit, targetless frame service reads it during `[4000,4500)`, before the guard. The taken
body decodes a second record during `[4500,6500)`; the skipped body performs no further work.
The machine declares a 500 ns frame latency and 2 bits/us classical bandwidth. The service reads
one bit and requires exactly `ceil(1000/500) = 2` bits/us even on the skipped branch.

`guard_read_taken.sysprog` and `guard_read_skipped.sysprog` are explicit path specializations
exported alongside that guarded source. `GuardRead.lean` proves both canonical resource
certificates: two qubits / 6500 ns and two qubits / 4500 ns. It also checks the source selector,
its identical presence on both paths, arbitrary-input quantum identity, the symbolic
latency/bandwidth inequality, and rejection of an early selector or missing decoder.

`SystemGuardRead` proves the general classical-only read rule using the existing physical leaf,
protocol checker and machine bandwidth model. Charging the read preserves the source's grouped
parity and entry-snapshot quantum semantics; a skipped trace still contains the charged read.
No new machine field or opcode is introduced. The existing frame latency is a provisional choice
for this classical evaluation, pending any user revision of that choice.

The independent VM checks both path files and compares their events with actual quantum branches
of the guarded file, including an entangled spectator. It varies the selector latency through
100, 500, 1000 and 1500 ns and changes bandwidth accordingly. The retained guarded file itself
still needs combined source admission, including selector-to-body dependency and conditional
ownership; the two path certificates alone do not establish that general rule. These helper
fixtures are not a complete paper program or universal QEC compiler certificate.

A negative control moves the conditional decoder to 4000 ns and raises classical bandwidth to
3 bits/us. The flat path passes resource admission and finishes at 6000 ns, despite preceding
selector completion at 4500 ns. This confirms that capacity admission alone cannot prove the
guard dependency. The production VM still refuses the retained guarded source.

Validation: 35 new proof gates, the broader affected Lean targets, the full OCaml regression
suite and all 417 VM tests pass. All three example files match freshly regenerated compiler
output byte for byte. The empty-parity regression preserves the false predicate without
inventing a transferred record.

## Selector-to-body dependencies (2026-09-11)

`SystemScheduleFloor` reuses the existing source audit and executor to check that every primitive
and opaque call entry in a body starts after a supplied completion time. Its general call theorem
proves that nested nonnegative timestamps cannot precede the call's absolute start. Consequently
the caller checks only the call start, without opening the gadget body. A symbolic origin rule
handles arbitrary loop counts and nested bodies without enumerating their instruction instances.

The checker is proved to leave the original quantum execution and errors unchanged when it
accepts. A separate theorem requires successful physical execution and produces the actual local
trace with every event after the dependency floor. Earlier caller history is preserved outside
that local delta; it is not incorrectly required to occur after a later guard's selector.

`DependencyFloor.lean` links the parsed compiler example to its conditional body, checks the
4500 ns dependency, rejects a 4000 ns body and a 1500 ns selector-latency mutation, and proves the
actual physical trace respects the boundary. An opaque call starting too early is rejected even
if its first internal gate could start late enough.

The independent audit is runnable as:

```text
python -X utf8 -m ftq_vm.guard_dependencies FormalRV/Examples/GuardedInstrument/guard_read.sysprog
```

It checks the emitted selector service and body/call starts, reporting `GUARD_NOT_READY` with the
offending start and required completion. Callee guard checks are cached by argument instance;
1000 repeated wrapper calls require only two distinct local gadget checks. Missing selector
services, wrong selector records, latency changes and early opaque-call entries have regression
tests. Its report explicitly keeps `resource_admitted: false`: dependency checking must still be
combined with conditional ownership/protocol returns and the canonical machine certificate.

Validation: all 18 new dependency proof gates and the full 423-test VM suite pass. The standalone
dependency audit accepts the compiler's original guarded fixture; direct resource execution of
its explicit path artifacts remains 4500 ns / two qubits and 6500 ns / two qubits.

`SystemInstrumentPaths.lean` now connects actual successful traced execution to a conservative
source path language. The structural proof covers sequencing, guards, arbitrary loop lengths,
lexical environments and opaque calls. A guard contributes its complete body or an empty delta.
Paths retain full instructions and environments; `Reifies` uses the existing closure check and
`Materialize.instantiateOp`, including absolute scope offsets. Existing verified gadget summaries
export path contracts without re-opening the callee. The local continuation constructor consumes
the selected branch's exact lifetime and protocol returns using `ExecutionComposition.sequential`.

`BranchResources.lean` connects the original retained `guard_read.sysprog` AST to the two canonical
path certificates. Physical success is proved for every input matrix and classical record state;
the final theorem does not assume success or select one measurement outcome. Each actual branch
has a canonical machine certificate, peak at most two qubits, and completion by 6500 ns for the
concrete authored schedule. The original source's machine, budget and register declarations are
checked against those proof inputs. Selector cost and its 4500 ns dependency floor remain explicit.
This is a resource theorem for the physical helper output, not universal QEC lowering correctness.

`guard_allocate.sysprog` is a hand-authored conditional preparation/retirement regression. Its
explicit path snapshots have Lean certificates in `BranchReturnSafety.lean`: skipped is 4500 ns
and two qubits; taken is 5600 ns and three qubits. Separate kernel-checked counterexamples reject
missing allocation, missing retirement, zero preparation bandwidth, a caller relying on skipped
decoding, and overwriting a record written only in the taken branch. This last example shows why
intersecting ready records cannot replace exact branch returns: it would forget SSA write history.

The bounded independent audit combines selector dependency checking with full VM execution of
every syntactic path, preserving each path's own returned state:

```text
python -X utf8 -m ftq_vm.guard_paths FormalRV/Examples/GuardedInstrument/guard_read.sysprog
python -X utf8 -m ftq_vm.guard_paths FormalRV/Examples/GuardedInstrument/guard_allocate.sysprog
```

This reference audit deliberately over-approximates branch choices and has an explicit path limit.
It now traverses guards inside loops and callees using the canonical VM expansion and lexical
scope rules. Each reached occurrence consumes a separate decision; inactive subtrees consume none.
Calls retain their original identities, nesting, contracts and full-window checks. Admission is
returned only after every path passes; a single path report is not a reusable gadget contract.
The ordinary VM entry point remains fail-closed for retained guards. Predicate-based local Lean
contracts, rather than global path enumeration, are the intended scalable proof interface.

Remaining work includes automatic assembly of these guarded local resource families with opaque
service envelopes, scalable dynamic-occurrence audit contracts, guarded scheduling, and the
unproved QEC lowering/SSA branches. No paper resource theorem is claimed here, and the smallest
observed branch completion is not a schedule-independent lower bound.

Validation for this extension: 55 new Lean gates pass; the full VM suite passes 434 tests.
The two standalone path audits reproduce all four hand-calculated resource results above.

`guard_loop.sysprog` changes gate/measurement/decoder/selector latencies to 150/500/1500/250 ns,
classical bandwidth to four bits/us, and routing bandwidth to three qubits/us. Two loop iterations
use distinct decoded records, so all four choices are physically possible. The path completions
are 3750, 3900, 3750 and 3900 ns, each with two qubits. `DynamicPaths.lean` links the original loop
syntax and declarations to all four canonical path certificates. Its complete resource theorem
proves physical success for arbitrary input matrices and the two-qubit/3900-ns bound for every
output. The reusable success checker uses the existing source walk and actual leaf/call contracts.

`guard_loop_calls.sysprog` places each guard inside a wrapper, which conditionally calls a pulse.
The audit checks four independently chosen dynamic paths while retaining the caller's loop scope
and the callee's separate formal scope. Physical completion is again 3750 or 3900 ns; **every path
reserves the final wrapper through 4000 ns**. The report includes both primitive completion and
reserved completion/peak. Mutations reject shared borrowed qubits even with spare gate capacity,
and reject classical traffic in a skipped wrapper's still-reserved service window. Independent
quantum execution on an entangled spectator matches each path's actual scoped instruction trace.

`SystemPathChoices.trips_iff` decomposes an arbitrary loop path into separate occurrence choices;
`trips_selected` composes local choices for arbitrary loop lengths without enumerating assignments.
`reifies_flatten` composes their canonical scoped reifications. Repeated occurrences of the same
index are explicitly allowed to choose differently. The finite audit remains bounded and may
reject infeasible syntactic paths; it is not a scalable replacement for these local contracts.

Validation of dynamic occurrences: all 53 new Lean gates pass, including the four path snapshots
and the complete loop resource theorem. The full VM suite passes 438 tests.

## Fixed gadget interfaces across branches

`GuardedCallInterface.lean` gives every alternative the same borrowed quantum ports, private
identities/slot count and full service reservation. Each implementation proves its actual scoped
operations using the canonical lifetime and protocol execution. Its exact returned leases and
record state remain branch-specific. Generic prefix and return theorems produce the existing
caller-memory snapshots; the service family uses those same implementation operations.

`FixedInterfaces.lean` links the local wrappers to the parsed gadget bodies and authored resource
contracts. It proves that skipped branches still borrow their declared data ports and reserve
private slots. Shared borrowed ports and premature private reuse are rejected. Disjoint gadgets
can overlap for every branch choice, with canonical machine admission at 8 bits/us; their full
service reservations fail admission at 4 bits/us. This is local gadget composition, not yet an
automatically synthesized resource certificate for the entire guarded caller.

The bounded VM audit now makes two passes. It first collects borrowed/private identities across
all alternatives of each dynamic call, then executes every path against that fixed interface.
Private capacity is the authored gadget qubit budget minus the complete borrowed-port count.
Only interface identities are unioned; returned quantum leases and SSA/protocol states are never
unioned. A skipped branch cannot lend its unused reservation to another caller operation.

`guard_private_calls.sysprog` adds conditional ancilla preparation and release. On the all-skipped
path, physical execution uses two qubits and finishes at 4750 ns, while reservations still require
three qubits and extend through 6000 ns. The longest physical path is 5750 ns and three qubits.
Every path has the same three-qubit reserved peak and 6000 ns reserved horizon. The audit also
rejects caller allocation into a skipped gadget's private capacity and shared borrowed-port use
on the all-skipped path.

Validation: all 24 new Lean proof gates pass, with no proof holes or custom axioms; the full VM
suite passes 440 tests. Both loop/call fixtures pass the standalone path audit. Path enumeration
remains explicitly bounded; scalable whole-caller synthesis, guarded scheduling and universal
QEC/SSA compiler correctness remain open.

## Symbolic composition of exact caller states

`GuardedStateAssembly.lean` adds source-indexed proof plans for primitives, sequences, guards,
opaque calls and arbitrary counted loops. Each local contract produces the existing
`LocalImplementation`, including successful canonical lifetime/protocol runs and their exact
returned states. Assertions describe those complete states. The sequence rule passes the actual
return into the continuation; the guard rule must also prove its skipped case. The counted-loop
rule uses one universally quantified iteration proof and a boundary invariant, without building
a list of whole-program branch assignments. Existing local implementations can be imported
directly. Root closure reuses `ExecutionComposition.verified` and still requires all machine,
supported-operation, factory and final-state obligations.

`SymbolicStateLoop.lean` applies this infrastructure to the complete parsed
`symbolic_state_loop.sysprog`: measurement, decoding, and a parameterized loop of selector reads
and conditional H gates. Its 700 ns iteration period differs from the earlier examples. The
invariant retains the sole data lease's readiness, both execution clocks, and the exact record
produced at 500 ns and decoded at 2000 ns. For every natural loop count, the source plan yields
successful lifetime/protocol runs, a one-qubit bound, and closed returned states. Actual physical
execution is also proved successful for every input matrix, including an entangled spectator;
every resulting trace receives the composed canonical execution certificate. This theorem does
not assume successful execution and does not enumerate the loop's Boolean assignments.

The independent VM checks counts 0, 1, 3 and 6 against hand calculations. For three iterations,
the all-skipped path finishes at 3650 ns and the longest path at 3800 ns, both with one qubit.
Changing gate latency from 150 to 300 ns changes the longest path to 3950 ns. A 2 bits/us machine
rejects the 250 ns selector; widening it to 500 ns and adjusting gate starts and loop period
admits the revised schedule at 4450 ns. Increasing decoder latency from 1500 to 1600 ns rejects
the first selector, even on the all-skipped path.

Validation of the state-composition stage: 29 new Lean gates and the full 444-test VM suite pass.
The following extension supplies the previously missing arbitrary-count service and runtime
proofs for this example. Automatic invariant inference, general opaque caller composition and
universal QEC compiler refinement still need further work.

## Complete symbolic resource certificates and independent scheduling floors

`SystemPathReification.lean` proves that two canonical reifications of the same scoped source
trace produce exactly the same operations. It handles different finite presentations of the same
lexical environment and checks closure on both sides. The proof covers every indexed field,
including opcode payloads, workspace, consumed qubits and read/write record ranges. Separate
state and service proofs therefore cannot silently certify different instruction lists.

`GuardedServiceAssembly.lean` attaches canonical service checks, support, factory and timing
obligations to those same source events. Sequential composition reuses full service reservations
over disjoint windows. Root certification joins this evidence to `LocalImplementation` using
reification uniqueness, then invokes `ExecutionComposition.verified`. Completion is bounded by
the checked service window. No new lifetime, protocol, bandwidth or peak-resource interpreter
is introduced.

`GuardedServiceContracts.lean` lifts these implementations to quantified path contracts. The
general range rule accepts arbitrary monotone iteration boundaries and retains an assertion
about the exact operations, so nested callers can reuse a local service contract and its
mandatory-work evidence. Sequential calls reuse capacities only across disjoint full windows.
A guard must prove the same assertion for its empty path; optional work cannot silently become
a mandatory lower bound. This is a proof-composition rule, not automatic invariant inference.
The existing `range_service_counted` theorem now delegates to this rule. All seven core and 18
example proof gates pass, including the final resource theorem and the every-schedule lower
bound; the focused independent VM run passes 36 tests. Logs are recorded in
`Audit/SystemPaperInputs/components/SCALABILITY_AUDIT.json`.

`SymbolicServiceLoop.lean` completes the parsed example's resource proof for every natural loop
count, without enumerating Boolean assignments. Each iteration reuses one local service proof
via the existing clock-translation theorem. Its canonical certificate establishes a one-qubit
upper bound, every machine service capacity, and completion by `2000 + 700*n` ns. The actual
three-iteration file has a final theorem tying its authored machine and one-qubit/4100-ns program
specification to every successful physical output. Success is proved for arbitrary input matrices.

The same construction proves that every branch transfers exactly `n + 2` classical bits: one
measurement write, one decoder read and one selector read per iteration. The independent lower
bound quantifies over every admitted retiming/reordering and permits a different capacity supply:
`(n + 2)*1000 <= classical_bandwidth * finish_ns`. Every such execution also needs at least one
data qubit. This bandwidth floor is valid but is not claimed to be the tight critical-path bound.
The upper bound belongs to the concrete authored schedule and is not an optimality claim.

VM audits accept periods 700, 400 and 250 ns at the same machine point, with maximum completion
3800, 3200 and 2900 ns respectively for three iterations. All paths of all three schedules retain
five transferred bits. Kernel-checked negative cases refuse zero decoder capacity, zero gate
capacity and insufficient classical bandwidth. Validation: all 32 new Lean gates pass, and the
full VM suite passes 445 tests. General overlapping opaque-call assembly, automatic invariant
and schedule synthesis, and universal QEC/SSA compiler correctness remain open.

## Overlapping opaque guarded calls

`parallel_calls.sysprog` contains two disjoint calls to `probe`, starting at 0 ns. Each call
measures its own data qubit for 500 ns, decodes for 1500 ns, reads its decoded selector for
250 ns, then optionally applies a 150 ns H gate. The caller reserves both complete interfaces
until 2400 ns, including on skipped branches. The machine supplies two qubits, two decoders,
two gate slots and 8 bits/us; each gadget reserves one qubit, one decoder, one gate slot and
4 bits/us. Other service capacities and all latencies are explicit in the file.

`ParallelCalls.lean` proves each local branch once and constructs the global lifetime and
protocol runs through `ExecutionComposition.parallel`. The global final leases, records and
routes are permutations of the exact local returns. The root does not evaluate either global
interpreter. `GuardedScheduledResources` joins the scheduled state proof with source-ordered
service proofs through exact scoped reification and an immutable occurrence permutation.
Every service axis, factory obligation, duration and final-state check remains required.

`InterleavingMerge` proves that the existing executable stable merge preserves every occurrence
and each child's order, and produces a chronological plan from chronological children. The
example's indexed schedule is proved equal to this automatically merged plan. The merge uses
existing timestamps; it does not infer new timestamps or claim scheduling optimality. The
example also proves named quantum/record order, declared operand bounds and whole-trace SSA.

`actual_source_resources` proves successful physical execution of the original parsed file and
assigns every resulting scoped path its scheduled canonical resource certificate: at most two
qubits and 2400 ns. The machine, gadget and program declarations are separately kernel-linked
to the authored text. Opaque call-memory admission and refusal of caller use of data[0] at
800 ns prove the full-window borrowing rule, even while only the decoder is physically busy.

The independent VM observes physical completion 2250/2400/2400/2400 ns for FF/FT/TF/TT, with
two physical and reserved qubits and a 2400 ns reserved horizon on every path. Lowering decoder,
gate, bandwidth or qubit capacity rejects the relevant obligation. Serializing the calls admits
one decoder, one gate slot and 4 bits/us, with a 4800 ns maximum. An independent dense-state
audit matches the reordered primitive execution to source execution on all four outcomes with
an entangled spectator. This audit is not a general Lean quantum-commutation proof.

For every independently admitted retiming, even on another machine supply, Lean proves
`2 <= peak_qubits`, `3000 <= decoders * finish_ns`, and
`6000 <= classical_bits_per_us * finish_ns`. The last inequality counts six actual transferred
bits; the decoder inequality counts two 1500 ns jobs. These are work floors, not tight
critical-path bounds. All 36 new Lean proof gates and the full 450-test VM suite pass.
General quantum reordering for
guarded call composition, automatic invariant/timestamp synthesis and universal QEC/SSA
compiler correctness remain open; this example is hand-authored, not an OCaml compiler proof.

## Full-outcome guarded commutation and the parallel quantum proof

`SystemGuardCommutation.lean` supplies the previously missing full-outcome guard rule. A
computation can cross a guard only if it preserves the selector's decision on every actual
outcome and commutes with the body. Two guarded computations require both stability obligations.
The theorem preserves complete output states and multiplicities, including zero-weight branches;
it never duplicates a skipped measuring body. Exact-order variants are provided when the
underlying swap preserves outcome enumeration order.

The generic `run_independent` and `execute_independent` rules lift local contracts through every
SysProg constructor, with evaluated call arguments, lexical loop environments and original guard
selectors. Sequential/loop composition requires successful local execution to avoid changing
which error is reported first. Opaque callees export their own contracts. These rules do not
enumerate Boolean paths or assume that disjoint quantum operands establish classical stability.

`SystemGuardLocality.lean` derives that stability from actual preserved record footprints,
including multi-band conjunctions of XOR selectors. Physical measurement and channel rules
reuse the existing projective/Kraus semantics. The file also proves a counterexample: moving a
measurement writing c[0] across a c[0]-guarded measurement changes two retained outcomes into
three, even when the unguarded observables commute. Equality of total mass would miss this error.

`ParallelQuantum.lean` closes the concrete quantum reordering gap from the preceding section.
The original `parallel_calls.sysprog` and new `parallel_inlined.sysprog` have exactly equal
physical executor results for arbitrary input records and two-qubit matrices. The proof uses
actual padded H and Pauli-Z operators and the selector stability theorem. It preserves the
entire outcome list, not only reduced density matrices or total probability. Both parsed files
receive the same canonical two-qubit/2400-ns resource certificate: every inlined path is reified
and its scheduled operations are proved identical, field-for-field, to the prior certificate.
Original opaque-call reservations continue to be justified by `ParallelCalls`.

The independent VM admits all four inlined paths at 2250/2400/2400/2400 ns and two qubits. It
requires a selector service immediately before each guard; the inlined text obeys this rule.
Dense-state audits compare both complete source executions on 2/3/4-wire inputs, including
spectators, and reproduce the two-versus-three-outcome counterexample. The counterexample texts
are deliberately not resource-admissible, and the tests also verify their selector-service
rejection. General automatic synthesis of the local commutation/selector contracts, scheduling
timestamps and invariants, and universal QEC/SSA compiler correctness remain unfinished.

Validation of this extension: 47 new Lean proof gates pass, the targeted build succeeds, and
all 452 independent VM tests pass. No new proof holes or custom axioms are introduced.

### Source-linked selector validation, empty groups and completion fences

`Compile/SystemGuardValidation.lean` checks the actual R2 selector boundary. Predicate
bands and transferred bands need not be textually identical: an empty parity group remains
in the predicate, but transfers no bit. Acceptance checks exact ordered source groups,
exact transferred record keys, the complete classical-only instruction shape, valid reads,
and decoded-input obligations. The ideal execution theorem preserves every quantum outcome,
record and error. `body_contract` composes an independently proved body without reopening it.

`scheduledCheck` additionally checks positive selector duration and the existing earliest-start
fence through the body. Its trace theorem covers nested loops and opaque calls: successful
body events cannot precede selector completion. These checks complement the canonical machine,
protocol, lifetime and SSA checks; they do not replace them.

`guard_read_empty_group.sysprog` is actual `Rules2.lower` helper output. The accompanying
`GuardValidationInput.lean` is the exact QEC AST serialized by the existing exporter, with
whitespace wrapping only. `GuardValidation.lean` extracts its selectors and child instruction
from that artifact, validates both against the parsed SysProg, and proves successful physical
execution and the printed 2-qubit/6500-ns budget using the existing local path certificates.
The child decode is independently checked even though the empty group makes it unreachable.
The exporter and its association of source and target artifacts remain trusted.

The VM conservatively admits both syntactic paths, at 4500 and 6500 ns. Its independent quantum
interpreter confirms that every physical outcome follows the 4500-ns path, including tests with
spectator wires. Removing the empty predicate group leaves resource admission unchanged but
changes the executed traces; Lean source validation rejects that mutation. Other controls reject
missing selector transfers, hidden quantum effects, incomplete decoding, insufficient bandwidth,
zero selector duration, slower-than-scheduled selectors and early opaque calls. Authored selector
latencies 125/400/800/2000 ns are audited with different classical bandwidths.

Validation: 35 new Lean proof gates; targeted build passes; all 456 VM tests and the compiler
regression suite pass. Final exported SysProg bytes match the fixture and the exported QEC AST
matches modulo whitespace. This closes this guard-boundary validation gap, not universal R2/SSA
correctness, automatic invariant inference or complete compiler-output acceptance.

### One potential history certifies every guarded SSA path

`QParamSpecSys/SystemPotentialSSA.lean` connects the existing historical SSA checker to
successful execution of the actual SysProg tree. Its inventory visits every guard body once.
`paths_sublist` proves that each selected runtime path is an ordered sublist of that inventory;
`reifies_sublist` retains exact scalar closure, operation fields, namespace and time offsets.
Existing WholeTraceSSA/CompositionalSSA/CursorSSA certificates then transfer to each selected
history. Potential histories are static name reservations, never executable resource schedules.

`executionInventory` and `execution_covers` assemble nested calls automatically from the actual
gadget table, using evaluated arguments, lexical globals/formals and the executor's call fuel.
No caller-supplied child expansion or call-language hypotheses are required on this path. The
separate local-contract entry point still supports opaque gadget summaries. Missing/recursive/
wrong-arity calls cannot supply a successful output; SSA alone does not establish success.

`nested_ssa.sysprog` has an outer n-trip loop of batch calls, each containing a two-trip loop of
sense calls. Each sense measures, decodes, reads its selector and optionally applies H. The
source machine deliberately changes gate/reset/routing/decoder timings and bandwidths from the
preceding examples. `PotentialSSA.complete_ssa` proves successful physical execution for every
natural n and arbitrary input matrices/records, and proves every output's complete fresh-name
history. The proof reuses one quantified two-record frame. The potential history has exactly
8*n operations and 2*n record writes; it covers 2^(2*n) conservative guard choices without
enumerating those choices. This theorem concerns SSA, not a new universal machine-resource bound.

The independent `ftq_vm.potential_ssa` audit uses the VM's strict parser and lexical expansion,
visits every potential write and retains retired allocations/factory workspace. It explicitly
reports resource_admitted=false. Tests audit 100,000 operations and 25,000 guards without branch
enumeration. Separate full resource audits for n=0/1/2/3 agree with hand counts; n=3 has 64 paths,
peak 1 qubit, physical finish at most 11875 ns and fixed reservation through 12000 ns. Duplicate
call frames, retired names, leaked caller loop binders, missing/recursive calls and hidden writes
under false guards are rejected. Lower machine bandwidth can pass SSA and still fail resources.

Validation: 22 new Lean proof gates and the targeted build pass; all 465 VM tests pass. There
are no new proof holes/custom axioms. This closes automatic guarded/nested-call SSA coverage and
one arbitrary-count example. It does not prove that every OCaml lowering always allocates valid
frames, that every resource schedule is admissible, or universal QEC quantum correctness.

### Quantified nested physical resources and declared lower bounds

`NestedState.lean`, `NestedServices.lean`, and `NestedResources.lean` extend that same parsed
`nested_ssa.sysprog` example with physical resource admission for every natural n and every
actual output. The sense contract preserves the full preceding record history using
`ProtocolFrameExecution.run_framed`; the history is not executed again at each call. The batch
contract composes two sense contracts, and the caller composes n batch contracts. Both loops
use the general quantified rules, without enumerating 2^(2*n) guard assignments.

The service proof reuses a single local implementation through injective record renaming and
clock translation. It exports exactly 2*n decoder jobs of 1000 ns and 6*n classical bits. The
canonical physical certificate has peak at most one qubit and completion at most 4000*n ns.
Every independently admitted retiming/reordering of the same instructions satisfies
`2000*n <= decoders*finish_ns` and `6000*n <= classical_bits_per_us*finish_ns`, and requires at
least one qubit. These floors depend on mandatory work, not observed time or a gadget's upper
duration. They are valid lower bounds, not assertions of optimality.

The file now explicitly declares qubit and time minima as well as maxima for sense, batch and
program. At its n=3 witness, the program interval is 6000–12000 ns and exactly one qubit.
The Lean declarations bind the freshly parsed machine, gadget profiles, spans and budgets;
`declared_upper_bound` constructs successful physical outputs and their SSA/resource evidence,
and `declared_lower_bound` covers every admitted candidate schedule on the declared machine.
The sense and batch service proofs also inhabit `GadgetServiceSpec.AuthoredGroup`.

The independent bounded VM audit checks all paths for n=0/1/2/3/4. It observes at most
4000*n−125 ns for positive n (zero for n=0), with full calls reserved until 4000*n ns. Guarded
lower claims are checked on every path, and the reported evidence is their minimum. A single
path, optional work or an observed completion time cannot justify a program lower bound.
Controls reject insufficient decoders/bandwidth, late decoding, insufficient parent profiles,
and overlapping full call windows even when physical gates would fit. A 250 ns gate reaches
the existing 12000 ns upper bound; the baseline 125 ns gate completes in 11875 ns.

Validation: 35 new Lean proof gates and 98 focused VM tests pass. The latter include the older
machine, call-memory and guarded-instrument regressions. This establishes a physical resource
family plus historical SSA and named local service contracts. The quantified opaque boundary
extension is described below; automatic admission of arbitrary guarded source families is separate.
Upstream QEC/compiler correctness and automatic synthesis of arbitrary invariants remain open.

### Quantified opaque calls and released private blocks

`QParamSpecSys/GuardedCallContracts.lean` packages the existing local state and service proofs
as `GuardedCallInterface.Implementation`. Exact source-event reification connects the two proofs;
the wrapper retains all touched identities, forbids borrowed-qubit releases, and checks the
actual returned ledger. `collect_trips` gathers one such proof per dynamic occurrence without
enumerating branch combinations. `consecutive_reservations` proves the original `parentFits`
check for arbitrary monotone iteration boundaries, including all six service axes.

`NestedCalls.lean` uses these rules on the same parsed `nested_ssa.sysprog`. For every n and
every actual physical output, `actual_source_admission` supplies the root batch interfaces,
their full service reservations, SSA, and the existing physical resource certificate.
`BatchChildren` attaches each batch's two sense contracts, exact operation-list equality,
child service admission and child memory bound to that particular exported batch. No parent
counts its grandchildren again. Root and child memory proofs retain the borrowed data port
for each whole declared call span. Lean rejects both a gate in physical slack before return
and a next call starting one ns early. The prior every-schedule decoder/classical lower
bounds and authored machine/gadget/program bindings remain unchanged.

`QParamSpecSys/CallMemoryClosedCalls.lean` supplies a separate reusable canonical memory rule:
one borrowed port, a declared private block, no private outputs, any positive period, entry
epoch, private identities, and loop count. A nonempty loop peaks at one plus the private slots;
an empty loop uses only its borrowed input. Each local implementation must separately prove
that it actually releases its private allocations. The memory rule can reuse identities after
return, but historical SSA is still an independent requirement; our source example uses fresh IDs.

`closed_private_calls.sysprog` tests that rule against the standard full resource command.
Its machine uses 137 ns gates, 900 ns preparation and an ancilla bandwidth of 3 qubits/us.
Four calls each prepare and explicitly release two ancillas while borrowing data[0]. Lean and
the VM agree on three qubits, physical finish 6554 ns and opaque return horizon 7217 ns.
The authored lower bounds, one qubit and 900 ns, are conservative every-schedule floors,
not optimality claims. The complete four-call source certificate's actions and final memory
equal the quantified memory family's actions and result exactly. Only the memory theorem,
not this source's full resource theorem, is quantified over every n.

Validation: 49 proof gates across the two new core modules and two example modules pass at
4000 MB with standard axioms only. The focused independent VM suite passes 106 tests; eight
new tests cover counts 0/1/4/31, missing and early releases, insufficient qubits, call overlap,
post-gate borrowed-port use, and the bandwidth difference between preparing two and three
ancillas in the same 900 ns. The final canonical-format listing also passes those eight tests.

This closes the explicit two-level nested example's opaque-boundary proof gap. It does not
yet make `SourceServices.compile` accept arbitrary guards or synthesize arbitrary local
invariants, and it does not establish universal QEC compiler correctness or paper resource proofs.

`QParamSpecSys/CallMemoryClosedFamily.lean` now generalizes the canonical memory argument to
arbitrary retained input lists, changing borrowed subsets, private-block sizes and positive
separated call windows. All 19 proof gates pass at 4000 MB with standard axioms only. Its
entry/return equation preserves untouched lease readiness, historical peaks and exact caller
input identities. Callee release, service admission and SSA remain separate obligations.
The older singleton `local_run` proof now invokes this rule; its public statements are unchanged.
Both `NestedCalls` and `ClosedPrivateCalls` pass after this consolidation.

`multiport_private_calls.sysprog` retains four data inputs. Call i borrows data[i%3] and
data[i%3+1], prepares and releases 1+i%3 fresh ancillas, and runs two 211 ns gates in parallel.
Preparation takes 1100 ns at 3 qubits/us. The full four-call source proof in
`MultiportPrivateCalls.lean` passes 24 gates, including exact equality with the generalized
memory actions and final state, SSA, all service axes, seven qubits, physical finish 7328 ns
and full return horizon 8017 ns. The authored 1100 ns and four-qubit lower bounds hold for every
independently admitted reordering/retiming preserving the instruction payloads and multiplicities.
They are conservative bounds, not optimality claims. The memory bound and retained-input theorem
cover every loop count; the complete source resource certificate is for the printed n=4 witness.

The independent VM agrees on all these concrete results. Eleven new tests cover counts
0/1/2/3/4/31, private blocks of one/two/three qubits, retained spectators, both borrowed-port
locks, preparation latency, bandwidth, explicit release and full-window gate reservations.
An untouched port may run during a call's physical slack only if a third gate slot is supplied.
The combined VM suite passes 117 tests. Logs are in `compiler/_scratch/resource-review/`
as `multiport-private-lean.log`, `multiport-private-audit.json` and
`multiport-nested-vm-regression.log`.

`QParamSpecSys/GuardedClosedCallAssembly.lean` combines exact per-occurrence local implementation
evidence, source-path reification, full-window service admission and the generalized memory rule
in one assembly theorem. It supports every loop count and per-occurrence branch choice, changing
borrowed subsets/private blocks, arbitrary strictly increasing boundaries, and a common
conservative service profile. The caller supplies local contracts and interval/space facts;
it does not supply a successful whole-loop memory-checker result.

`NestedCalls` now uses this assembler at both immediate-call boundaries. Its 17 gates, including
the actual parsed-source admission theorem, still pass (`nested-closed-assembly-final.log`).
The generic assembly theorem's clean check passes (`guarded-closed-call-assembly.log`).
Physical protocol composition and SSA are separate proofs, already provided for this nested
example; the new theorem alone does not infer arbitrary source languages or local invariants.

`mixed_suffix.sysprog` adds caller frame-update loops after the existing nested guarded batches.
Batch i starts at `4000*i+250*(i+i/2)` ns and occupies 4000 ns. Its caller then performs
`1+i%2` frame updates of 250 ns each, using the decoded records exported by that batch.
The three-batch witness occupies these intervals:

| Batch | Opaque call (ns) | Caller frame updates (ns) |
| --- | --- | --- |
| 0 | 0 to 4000 | 4000 to 4250 |
| 1 | 4250 to 8250 | 8250 to 8500; 8500 to 8750 |
| 2 | 8750 to 12750 | 12750 to 13000 |

Its printed machine and program contracts are checked by `MixedSuffixAssembly.authored_machine`.
The program uses one retained data qubit, declares a 13000 ns upper bound and a 6000 ns lower
bound, and has six independent runtime guards. The VM checks all 64 syntactic guard paths:
each has a one-qubit physical/reserved peak and finishes at 13000 ns. The example is hand-authored;
it is not a compiler optimality claim or a QEC correctness theorem.

The Lean proof quantifies every loop count and every local guard choice, without enumerating
whole-program Boolean assignments. `GuardedMixedCallAssembly` selects local callee implementations,
retains their original interleaving with caller suffixes, derives canonical memory order/run and
admits every service axis from the interval/profile contracts. `GuardedStateBoundedRange` requires
body contracts only for executed indices. The `MixedSuffixState` callee contract now exports
decoded-record readiness; caller frame updates use that public contract without reopening the body.

`MixedSuffixResources.certified_path` constructs canonical physical resource certificates for
every permitted path, and `MixedSuffixSSA.checked_path` establishes whole-trace SSA. The final
`MixedSuffixSSA.successful_source_resources` theorem connects these results to successful
executions of the actual parsed source. `nonempty_certificate_domain` supplies an admitted path
for every count, so the resource family is not vacuous. Opaque memory and reservation admission
are supplied by `MixedSuffixSource.successful_source_assembly` for the same source paths.

The general time envelope is `4000*n+250*(n+n/2)` ns. Every path has `2000*n` ns of mandatory
decoder work and `7*n+n/2` actual classical bits. For any independently admitted rescheduling,
`2000*n <= decoders*finish` and `(7*n+n/2)*1000 <= classicalBitsPerUs*finish`. At n=3 on one
decoder, the decoder bound gives the authored 6000 ns lower bound. Scheduling optimality is not proved.

Eight new VM tests cover counts 0/1/2/3, all guard choices, decoder count and latency, classical
bandwidth, full-call gate reservations on skipped branches, frame latency and unavailable caller
records. The faster-decoder test explicitly records the current integral-rate model: a 750 ns
one-bit decoder reserves 2 bits/us, increasing the rounded classical-work floor despite reducing
decoder work. The formal actual-traffic bound counts 22 bits at n=3 and does not charge that padding.
Rounded reservation floors must not be described as physical traffic-volume floors.

The saved checkpoint has 77 clean Lean checks including the independent import check, and 105
passing VM tests. Evidence and hashes are under `guarded_mixed_source_resource_family` in
`Audit/SystemPaperInputs/components/SCALABILITY_AUDIT.json`. Arbitrary caller-invariant inference,
overlapping mixed-call synthesis, universal QEC compiler correctness and continuous protection
coverage remain separate open requirements.
