# Signed encoded preparation and machine sensitivity

The actual QEC input declares a two-qubit code with stabilizer Z0 Z1, logical X0 X1,
and logical Z0. Its encoded Y+ state has stabilizers Y0 X1 and Z0 Z1. The compiler
prepares it with H0, S0, CNOT(0,1), then extracts the declared check into a fresh
ancilla, measures, decodes, and explicitly releases all three physical qubits.

`Correctness.lean` proves the preparation has both required eigenvalues, norm one,
and is nonzero. Replacing S with S-dagger flips the Y0 X1 eigenvalue. The proof uses
the existing physical matrices and chronological product. `Resources.lean` binds
the QEC text and declared code, recognizes the emitted preparation word, excludes
hidden gates in the baseline prefix, and proves the four complete resource certificates.
The prefix proof concerns the state before maintenance and final discards, not a live
encoded output at program return.

| Input machine | Runtime | Peak qubits | Changed parameter |
|---|---:|---:|---|
| baseline | 3100 ns | 3 | routing 500 ns, decoding 200 ns, ancilla 14 qubits/us |
| slow_route | 4100 ns | 3 | routing 1000 ns |
| slow_decode | 3800 ns | 3 | decoding 900 ns |
| slow_prepare | 3200 ns | 3 | ancilla 2 qubits/us |

Each `.machine` file is an explicit unit-bearing compiler input with its authored
program bound. Values are illustrative assumptions, not paper estimates. There
are no gadget calls or magic factories used here, so no gadget/factory contract is
needed. Factory resource sensitivity is covered separately by `DeliveryPorts`.

Hand calculation: baseline prepares the two data qubits and one check qubit in
parallel during 0–1000 ns. H and S take 200 ns, the encoder route takes 500 ns,
and its CNOT takes 200 ns. The check route takes 500 ns, two CNOTs take 400 ns,
measurement takes 100 ns, and decoding takes 200 ns: 3100 ns total. Doubling both
routes adds 1000 ns. Increasing decoder latency adds 700 ns. At ancilla bandwidth
2, the separate check-qubit preparation starts at 1000 ns and finishes at 2000 ns;
the encoder is ready at 1900 ns, so maintenance waits an extra 100 ns.

Routing the three-qubit check footprint in 500 ns requires 6 qubits/us. Measurement
traffic of one bit in 100 ns requires 10 bits/us. These are charged by request size,
not a fixed cost per syscall. The compiler overlaps independent preparation requests;
the resource bounds above are concrete upper bounds, not optimality theorems.

Reproduce from `compiler`, with the existing OCaml environment configured:

```text
dune exec --build-dir _build_allocation_extents test/css_prep_validation.exe -- --export ../FormalRV/Examples/EncoderPhase ../FormalRV/Examples/DeliveryPorts/t_serial.sysprog
```

From the repository root:

```text
lake build FormalRV.Examples.EncoderPhase.Strict
python -m unittest ftq_vm.test_encoder_phase
python scripts/vm_audits/audit_encoder_phase.py FormalRV/Examples/EncoderPhase/VM_AUDIT.json
```

Use `LEAN_NUM_THREADS=2` for Lake. The audit hashes the twelve input/output artifacts
and records complete independent VM executions. The VM checks resources and protocols,
not amplitudes. Independent statevector tests in `compiler/test/surgery_semantics.ml`
continue to check other encoded preparations; the new compiler validation test includes
25 controls and a 625-qubit code, without constructing a dense statevector.

## Scope still open

The compiler now validates every synthesized Y+ gate word by backwards signed observable
propagation. The Lean primitives prove all local H/S/Sdg/X/CNOT sign rules, and the
composition lemmas preserve spectators, embeddings, eigenstates and normalization.
The executable OCaml validator's arbitrary-width array updates and full CSS synthesis
algorithm are not yet universally refined to these Lean laws. The new preparation
prefix proof and full resource certificate do not by themselves prove the complete
maintenance channel, arbitrary source lowering, or universal compiler SSA preservation.


## Strict physical encoder certificates

`Strict.lean` reads the complete four-operation encoder segment of each real listing
(after the two allocations, before maintenance). Every H, S, route and CNOT must tokenize;
there is no filter that discards unknown instructions. `SystemEncoder.validate_sound`
proves exact token correspondence and all code-directed observables on a normalized
state, using the existing addressed physical gate operators. The surrounding allocation,
service timing and retirement obligations remain in the full resource certificate.

Kernel checks refuse 22 malformed operations, including adaptive flags, records, hidden
workspace/consumption, unsupported gates, wrong registers, out-of-range addresses,
contradictory Pauli annotations, aliased CNOTs, empty/duplicate/malformed routes, and
unexpected allocation, release, measurement or decode inside the encoder segment.
Separate checks reject reversed phase and swapped CNOT operands. A block-offset check
covers register identity and both sides of the physical extent. `wire_injective` proves
that accepted local addresses cannot merge different physical keys; it is not a universal
SSA-generation theorem. `tokenize_reject` applies to a rejected operation at any position.

Routing has identity ideal quantum action here. It still consumes latency and bandwidth
and must precede the CNOT under the separately checked system protocol. Omitting a route
cannot be diagnosed by quantum matrix equality alone; the VM/protocol checks reject it.


## Encoder-to-maintenance composition and branch audit

`EncoderMaintenance` derives both-sided code invariants for the actual encoder output,
using its signed vector eigenstate certificate. The density is positive semidefinite and
has trace one. Its `maintained` theorem composes with the existing checked maintenance
instrument: the zero-syndrome branch preserves that density, and every branch containing
a nonzero syndrome has zero weight. No input codespace assumption is supplied by the caller.

`Maintained.lean` applies this bridge to PhasePair. It explicitly reconstructs a canonical
data/check role view from the six relevant actual operations and checks that all six exist
in each of the four listings. This role view is not yet a complete physical-register
renaming or whole-schedule replay proof. The original block is eventually released, so the
program does not return an encoded quantum state. `EncoderChannels.word_reset_commute`
separately proves that a reset on a disjoint wire crosses an arbitrary encoder word, even
on entangled input; the example instantiates it for the early preparation of ancilla[2].

The independent `scripts/vm_audits/audit_encoder_maintenance.py` now executes the actual listings'
gates, measurement branches, reset preparations and partial traces on release, alongside
resource VM admission. All four have trace one, zero nonzero-syndrome probability, and
correct stabilizer and logical-Y expectation before maintenance. Reversing S leaves the
syndrome zero but changes logical Y to -1; dropping a maintenance CNOT gives syndrome 1
with probability 1/2. Moving the disjoint check reset through the encoder preserves the
quantum result; this comparison does not re-admit changed timestamps. The separate
entangled-input test passes for a disjoint reset and fails for a reset on an encoder wire.

Reproduce these additions from the root:

```text
lake build FormalRV.Examples.EncoderPhase.Maintained
python scripts/vm_audits/audit_encoder_maintenance.py FormalRV/Examples/EncoderPhase/MAINTENANCE_QUANTUM_AUDIT.json
python -m unittest discover -s ftq_vm -p "test_*.py"
```

The last run passed 22 new Lean proof gates and all 337 VM/quantum tests. The generated
quantum audit hashes the four exact SysProg inputs. It is numerical evidence, not a
replacement for Lean or a noise-correction claim about the decoder implementation.


## Automatic source-bound region reconstruction

`PreparationRegion.discover` infers the carrier register and base from allocation operands
and consumes the complete operation list. `SourceAutomatic.lean` also binds the actual
QEC allocate/prepare spine and code declaration, taking the required maintenance rounds
from `code.d`, as the OCaml compiler does. No gate range, maintenance indices, register,
physical base or round count is supplied to this entry point. All four machine profiles
pass. The original QEC text binding remains in `Resources.source_text`.

Each of the 13 operations receives exactly one role: carrier allocation (1), encoder (4),
maintenance (6), decoder (1), and carrier retirement (1). `tag_exact` preserves the full
input list; `grouped_perm` preserves each occurrence even if instructions look identical.
The role map preserves every expanded site and Pauli annotation and has a general
injectivity theorem. Check allocations and releases must be unique and match exactly.
Decoder records must equal the complete measured record list, without duplication, and
the decoder must start after the check work finishes. Carrier retirement follows its
last physical use. The encoder/maintenance boundary permits early disjoint preparation
but refuses interleaved use of the carrier.

`Automatic.every_service` and `allocation_and_record_ssa` tie the reconstructed original
trace to the existing machine-service and SSA proofs. This is not a second resource
model: latency/capacity/bandwidth admission and the 3-qubit program bounds remain in the
canonical certificate generated from each actual SysProg file.

The kernel controls include 23 malformed target traces, three latency perturbations,
physical-role offsets, and five malformed source variants (different bands, multiple
blocks, an extra source statement, missing code, and an insufficient maintenance-round
count). Seven focused VM/quantum tests and the four-listing independent branch audit
were rerun successfully. Build all these proofs with:

```text
lake build FormalRV.Examples.EncoderPhase.SourceAutomatic
```

This replaces the manually selected role view as the reconstruction path for these
complete one-block allocate/Y-prepare programs. The older explicit view remains a useful
regression example. General physical execution equivalence for role changes and retirement,
arbitrary source/control-flow regions, and universal compiler SSA preservation are still
separate open obligations. The source reader intentionally refuses other QEC program shapes.


## Physical register-role transport

`PreparationRolePermutation.Layout` checks two equal-width physical/canonical registries
and matches every physical key through the injective role map. Its permutation is derived
from that matching, rather than supplied as an unexplained quantum-equivalence premise.
`SystemSinglePermutation` proves transport for an arbitrary complex 2x2 matrix, including
nonunitary reset and measurement Kraus terms. Controlled X/Y/Z transport reuses the existing
controlled-gate theorem. `SystemChannelPermutation` transports whole encoder words, arbitrary
Kraus sequences and partial trace on arbitrary input matrices, including entangled inputs.

`RoleTransport.lean` binds its physical registry to all actual allocations in the listing.
The carrier-first ordering [ancilla0, ancilla1, ancilla2] changes to the canonical check-low-bit
ordering [ancilla2, data0, data1]. The derived wire mapping is 0→1, 1→2, 2→0. Explicit basis-bit
checks and a tensor-index equality connect this mapping to the canonical check instrument.
The actual automatically reconstructed encoder is transported exactly, and partial-trace
identities cover both check release and two-wire carrier release. Release is never assigned
identity semantics.

The independent role-transport tests exercise arbitrary complex non-Hermitian local matrices,
CNOT operand order, and partial traces retaining off-diagonal correlations. Reversed control
and wrong-port discard controls fail as expected. The full suite now passes 340 tests; the
new Lean modules and concrete application have 26 clean proof gates. Reproduce with:

```text
lake build FormalRV.Examples.EncoderPhase.RoleTransport
python -m unittest discover -s ftq_vm -p "test_*.py"
```

### Full physical execution and record transport (2026-09-10)

`PhysicalExecution.lean` now applies a strict physical leaf adapter to each entire parsed
program body. All 13 instructions in all four profiles are recognized. The proof establishes
successful execution, positive output densities and preservation of total quantum trace on
every positive input. `PhysicalControls.lean` additionally proves that normalized execution
cannot return an empty branch list. Fifteen malformed or unsupported instruction variants
are rejected, including missing measurement records, malformed allocation counts, unsupported
magic/implicit idle operations, and invalid decoder shape.

`SystemPhysicalInstrument.lean` uses the existing encoder matrices, projective measurement
instrument and reset Kraus terms. Requests replace the named subsystem with zero, without a
clean-input assumption. Releases discard its correlations and represent the inactive coordinate
by zero. `SystemPhysicalChannels.retirement_partial_trace` proves this representation equals
partial trace followed by zero embedding; it does not add a physical reset or reset cost to a
release. Decoder and route services have identity ideal quantum action. Decoder computation,
correction frames, protocol readiness and resource admission remain separate obligations.

`SystemInstrumentTransport.lean` transports the quantum payload through the existing executor,
including sequence, guards, parameter loops, opaque calls and actual lexical gadget dispatch.
It retains branch order, zero-weight measurement outcomes, records, and errors exactly. Its
scoped rule consumes local call contracts. The concrete `baseline_successful_transport` theorem
combines this with successful physical execution using the previously derived registry
permutation 0→1, 1→2, 2→0; matching failures alone cannot establish its conclusion.

The new independent VM test replays every instruction in all four actual files and compares
record-indexed density matrices after every step under this permutation. It separately admits
each original machine/schedule, checks trace conservation, retains the zero-weight syndrome
branch, detects an incorrectly mapped reset before final disposal, and rejects changing the
measurement's record namespace. The full suite passes **343 tests**. These additions have
**40 clean Lean proof gates**. Reproduce with:

```text
lake build FormalRV.Examples.EncoderPhase.PhysicalControls
python -m unittest ftq_vm.test_physical_instrument_transport
python -m unittest discover -s ftq_vm -p "test_*.py"
```

### Source-correct live output — 2026-09-10

`LivePreparation.live_source_correct` now proves the original QEC logical-state specification
at the actual live boundary. The first nine emitted instructions include both allocations,
the preparation gates, routing, and the two maintenance CNOTs. Their physical execution produces
a trace-one positive density satisfying the original code's stabilizer and its declared
logical Y+ observable. The check ancilla satisfies Z+. No incoming cleanliness or separability
assumption is used. All four differently timed prefixes produce exactly the same density and
retain the incoming classical records.

`SystemPhysicalWord` reads the complete seven-instruction gate/service suffix of this prefix
through the existing strict physical reader. Its execution theorem connects the original
SysProg executor to the chronological gate product. The signed encoder checker proves the
state of the actual complete word, including maintenance; gates are not copied into a separate
handwritten circuit. `PhysicalInitialization` proves both actual allocations initialize the
arena using `ResetComposition`, whose general fusion laws retain arbitrary entangled spectator
states and unnormalized branch weights.

The new `SystemInstrumentSequence` composition laws explicitly require successful preceding
stages. Unconditional regrouping is false: batching across branches can change which failure
is reported. `failure_order_counterexample` proves the two different errors, and the admitted
composition rule retains the success premise. This does not alter the executor's behavior.

`LiveControls` checks that reversing S and omitting a maintenance entangling gate remain
recognizable circuits but fail the source-linked quantum contract. The independent audit
compares the actual live density with (|000> + i|011>)/sqrt(2), before any release, for all four
machine profiles. General reset-fusion tests also cover a three-dimensional entangled spectator
and non-normalized complex resource vectors. **41 additional clean Lean proof gates and all
346 VM tests pass.** Reproduce with:

```text
lake build FormalRV.Examples.EncoderPhase.LiveControls
python -m unittest ftq_vm.test_reset_composition ftq_vm.test_physical_instrument_transport
python -m unittest discover -s ftq_vm -p "test_*.py"
```

The live-prefix theorem is joined to exact final execution below. Generalizing the assembly
to arbitrary codes, arena layouts, caller scopes and control flow, remaining QEC lowering
branches, universal compiler SSA preservation, and guarded resource admission remain open.
Full-program resource certificates remain 3 qubits at 3100/4100/3800/3200 ns; these are
admitted upper bounds, not optimality claims.

### Exact final execution — 2026-09-10

`FinalExecution.all_programs_complete` executes the original parsed bodies of all four
profiles through all thirteen instructions. For any input matrix and incoming record store,
the ordered final branches are:

- syndrome[0] = false: input trace times the all-zero inactive-arena density;
- syndrome[0] = true: zero density, with the branch and its record retained.

All other incoming records are preserved. The zero representation of released coordinates
does not imply live qubits or a physical reset charge; the separate lifetime certificate
requires every allocation to be returned. Decoder service preserves the ideal quantum state;
this does not prove a noisy decoder or a correction algorithm.

`FinalExecution.source_to_final` collects the QEC text correspondence, source-region receipt,
actual live logical Y+ state and code stabilizer, complete final execution, exact weights,
executed-trace SSA check and the machine-bound resource certificate. Keeping the live
conclusion is essential: final disposal alone would conceal a wrong preparation.

The reusable `SystemReadoutRetirement` rules prove that measurement commutes with retirement
of disjoint wires on arbitrary inputs, retaining each outcome, weight and classical record.
They do not authorize moving timestamps or borrowing an overlapping gadget footprint.
`SystemInstrumentFlatten` connects a strict flattened trace to the original parsed body.
Its regrouping theorem requires successful leaves, preserving the previously identified
first-error ordering restriction; a separate call-irrelevance rule needs no success premise.

Validation: **22 new clean Lean proof gates; all 349 VM tests pass.** The independent audit
checks complete final outputs at input masses 0, 1 and 3.75, with preexisting records, for
every machine profile. X/Y/Z readout tests use entangled inputs. A negative control shows
overlapping retirement can change the public outcome even when the final summed density
is unchanged. Existing tests still reject insufficient decoder/gate capacities, every used
bandwidth, latency violations, missing routes/decodes and missing returns.

```text
lake build FormalRV.Examples.EncoderPhase.FinalExecution
python -m unittest ftq_vm.test_readout_retirement ftq_vm.test_physical_instrument_transport
python -m unittest discover -s ftq_vm -p "test_*.py"
```

This closes the concrete source-to-final execution connection. The following extension
removes the manually selected live boundary for the supported straight-line shape. Arbitrary
arena charts, general assembly, remaining QEC lowering branches and universal compiler SSA
preservation remain unproved. No new optimality or paper resource claim is made.

### Reader-inferred preparation plans — 2026-09-10

`AutomaticExecution.lean` is the entry point for complete execution with an automatically
reconstructed live boundary. `SystemPreparationPlan.read` scans the initial allocation block,
then the contiguous gate/route block, and retains the complete continuation. Every instruction
is recognized through the same physical reader used by execution. Its certificate proves
the exact split; no instruction indices or prefix lengths are supplied by the application.

The general `allocations_run` theorem composes any number of actual allocation requests into
their reset channel. `Plan.live_run` and `Plan.run` connect the inferred word and continuation
to the existing executor at arbitrary supported arena width. `SystemPreparationContract`
separates two local obligations: initialize the full arena, and pass the existing signed
code-row checker. It proves exact live execution and composes the continuation without
reopening the prefix. Source-region binding and machine/SSA certificates remain separate.

The four original profiles now use these rules without manually cutting at instruction 9.
`SplitAllocation.lean` additionally proves a hand-authored allocation-partition audit listing,
`split_allocations.sysprog`: three parallel one-qubit requests replace the original two
requests, so the reader infers a different live boundary, after instruction 10. Its actual
parsed body has the same source-correct live density and exact final branches, plus a new
machine-bound certificate for **3 qubits and 3100 ns**. This fixture is not claimed to be a
fresh OCaml compiler output.

Its preparation bandwidth is **3 qubits/us**, exactly the sum of three one-qubit requests
lasting 1000 ns. The VM rejects reducing capacity to 2 qubits/us with the same schedule.
A separately tested schedule delays the third request, retains the same quantum result,
and finishes at **3200 ns** under the lower capacity. The missing-allocation test retains
the identical gate word yet produces the wrong live density and a use-before-allocation error.
`PreparationPlanControls` also rejects unsupported continuation instructions and exposes
the incomplete allocation inventory of that mutation. Structural scanning alone cannot
establish initialization or machine admission.

Validation: **353 VM tests pass**, with 31 explicit new Lean proof gates and the generated
resource/SSA certificate checks. Reproduce with:

```text
lake build FormalRV.Examples.EncoderPhase.PreparationPlanControls
python -m unittest ftq_vm.test_preparation_plan
python -m unittest discover -s ftq_vm -p "test_*.py"
```

The contiguous plan remains available; the extension below handles interleaved allocations
and gates. Full arena initialization is proved locally for these examples. Arbitrary-layout
synthesis, guarded/caller-region assembly, remaining QEC branches, universal compiler SSA
preservation and guarded resource admission remain open.

### Interleaved allocation and gate plans — 2026-09-10

`SystemInterleavedPreparation` reads a mixed prefix of allocations, physical Clifford gates
and ideal service leaves. It gathers the reset inventory and exact gate word while proving
their equality to the original instrument execution. Each gate checks the pending allocation
wires: moving a later preparation earlier in the mathematical proof requires disjoint operands.
The check iterates only over those pending wires, not the entire ambient arena at every gate.

`SystemPreparationCommutation` supplies the physical reset/word commutation laws using the
existing Kraus padding proofs. They hold on arbitrary incoming matrices, retaining entanglement
and input mass. `SystemInterleavedPlan` finds the mixed live boundary, retains the continuation,
and composes its execution with a locally proved complete-initialization contract. The final
reset-to-pure-state step is shared with `SystemPreparationContract`; no second quantum
interpreter or resource checker is introduced.

`interleaved_allocation.sysprog` is a hand-authored audit fixture. The two carrier qubits are
requested at 0 ns; H and S start at 1000 and 1100 ns. The check ancilla is requested at 1100 ns,
after those gates in the listing, and becomes ready at 2100 ns. Its routing starts at 2100 ns.
The original physical schedule uses **2 qubits/us** preparation bandwidth and is certified for
**3 qubits and 3300 ns**. `InterleavedAllocation.complete` proves the original parsed execution
has the exact final branches. Its inferred live state equals the previously source-correct
logical Y+ density. No fresh OCaml compilation or optimality is claimed for this fixture.

`InterleavedControls` accepts all six current listings, rejects a recognizable late preparation
on an overlapping gate wire, and rejects an unsupported continuation instruction. It also
shows why the earlier contiguous cut is insufficient for this listing: it sees only the first
two initialized wires, while the mixed plan correctly retains all three.

Validation: **31 new clean proof gates including generated resource/SSA checks; all 356 VM
tests pass.** The independent audit compares original and mathematically grouped prefixes on
unnormalized entangled inputs with incoming records. Its overlap counterexample changes the
state when the disjointness check is bypassed. Resource admission always runs on the original
listing and timestamps, never on the mathematical grouping.

```text
lake build FormalRV.Examples.EncoderPhase.InterleavedControls
python -m unittest ftq_vm.test_interleaved_preparation
python -m unittest discover -s ftq_vm -p "test_*.py"
```

This closes disjoint interleaved allocation/gate reconstruction for the supported physical
subset, at arbitrary arena width and prefix length. The following extension supplies automatic
arena initialization. Source binding across arbitrary caller/control scopes, remaining QEC
lowering branches, universal compiler SSA preservation, and guarded resource admission remain open.

### General reset coverage and automatic initialization — 2026-09-10

`SystemZeroSpace` proves that all positive single-wire Z constraints determine the zero
density, with the surviving coefficient equal to the original trace. `SystemResetCoverage`
connects that characterization to the actual physical reset Kraus operators. Resetting every
wire in a declared arena yields `trace(input) • |0…0⟩⟨0…0|`, for every arena width and every
complex input matrix. No positivity, normalization, separability, fixed reset order or
duplicate-free reset inventory is assumed by this quantum theorem.

The proof first shows that each reset establishes its own Z constraint and preserves previously
established constraints. It then uses trace preservation. Thus one general proof replaces the
example-specific tensor-chart calculation in `PhysicalInitialization.arena_reset` and the
initialization obligations of both preparation-plan readers. Existing statement signatures and
the exact instrument, branch records and physical timestamps are preserved.

`SystemInitializedPlan.readContiguous` and `readMixed` check finite wire coverage and return a
plan together with its initialization proof. They reject an incomplete reset inventory; callers
cannot obtain this proof merely from structural parsing or an accepted signed encoder word.
The mixed reader accepts all six current listings. The contiguous reader rejects the interleaved
listing's incomplete early cut. `ResetCoverageControls` also proves the reverse-order rule at
every width, permits redundant quantum resets, and checks widths 0, 1, 5 and 6 in Lean.

This check works on the local wire inventory, not on an explicitly expanded density matrix.
The current implementation scans that inventory for each arena wire; it does not claim linear
checking time. Full arena coverage is appropriate for fresh preparation gadgets. Borrowed-data
gadgets still need their separate frame/ownership contracts and must not reset caller data.

The independent audit checks arbitrary unnormalized entangled vectors at widths 0–6, general
complex operators at widths 0–4, reverse and shuffled orders, repeated resets, and every missing
wire. New generated VM inputs use these hand-calculated preparation points:

| Qubits | Reset latency | Ancilla bandwidth | Final time | Peak qubits |
| --- | --- | --- | --- | --- |
| 1 | 1000 ns | 1 qubit/us | 1000 ns | 1 |
| 2 | 2000 ns | 1 qubit/us | 2000 ns | 2 |
| 4 | 1000 ns | 4 qubits/us | 1000 ns | 4 |
| 6 | 2000 ns | 3 qubits/us | 2000 ns | 6 |

All four points saturate preparation bandwidth. Reducing bandwidth or increasing reset latency
without delaying release is rejected. Duplicate live allocations are rejected even though the
quantum reset channel permits repetition. These audit inputs are not new OCaml compiler outputs.
Validation: **26 new clean proof gates; all 361 VM tests pass.**

```text
lake build FormalRV.Examples.EncoderPhase.ResetCoverageControls
python -m unittest ftq_vm.test_reset_coverage
python -m unittest discover -s ftq_vm -p "test_*.py"
```

Closed here: automatic complete initialization for the supported contiguous and disjoint mixed
preparation plans, at arbitrary local arena width. Remaining: general source/caller/control
binding and borrowed-data framing, remaining QEC lowering branches, universal compiler SSA
preservation, noisy decoder/correction semantics and guarded resource admission. No universal
compiler correctness, optimality or paper resource theorem is claimed.

### Entangled caller frames — 2026-09-11

`SystemChannelFrame` lifts a local equation between the existing finite Kraus channels to an
arbitrary entangled caller. It applies the local channel to every spectator matrix block and
proves that this calculation is exactly Kraus execution with identity spectator operators.
Off-diagonal blocks need not be positive, Hermitian or normalized: the local contract must hold
on all complex matrices. A proof only on selected basis states is insufficient for this rule.

Local channel equality and composition therefore lift without inspecting the gadget again.
Local trace preservation implies preservation of every entry of the caller's reduced density,
not merely preservation of total probability. A local reset/encoder contract of the form
`F(input) = trace(input) • prepared` becomes `callerMarginal ⊗ prepared` on a joint input.

`SystemPhysicalKraus` packages the actual physical reset terms and preparation word into the
existing `ObservedPreparationExecution.Kraus` representation. Its bridge proves equality with
`SystemPhysicalInstrument.resetWires` and the actual chronological gate operator. Composition
is symbolic; these proofs never enumerate the exponentially many discarded reset outcomes.
`SystemPreparationFrame` connects this package to both original live-prefix executions, with
the same records and timestamps. `SystemChannelFrameLayout` reuses the existing Kraus transport
to prove the rule under any explicit bijective caller/port coordinate chart.

`borrowed_caller.sysprog` is a new hand-authored audit fixture with an actual `preparePhase()`
call and two caller data qubits. It includes an explicit machine, program specification, gadget
specification and service reservation. Its gadget body is proved equal to the prior interleaved
listing, and the materialized call retains exactly those operations. The declared call service
bound is proved for every machine service axis and time. The program resource certificate and
independent VM agree on **5 peak qubits and 3300 ns**; a four-qubit machine is rejected.

`BorrowedCaller` proves exact local live execution, the corresponding entangled-caller channel,
preservation of the caller marginal, and arbitrary-chart placement. These quantum conclusions
cover the preparation prefix. They do **not** yet claim full framed quantum execution of the
gadget's readout/retirement/decoder continuation or automatic caller-to-physical address binding.
The whole program's resource certificate is separate and covers the complete call.

The independent audit checks all seven preparation listings under two port layouts on a joint
five-qubit entangled input, retaining off-diagonal caller coherence and incoming classical
records. It also compares equivalent local Kraus families with different discarded-outcome
counts. A wrong port map erases caller coherence while preserving total probability; the audit
detects this, demonstrating why a trace-only contract would be inadequate.

Validation: **44 new clean proof gates including generated resource checks; all 365 VM tests pass.**

```text
lake build FormalRV.Examples.EncoderPhase.BorrowedCaller
python -m unittest ftq_vm.test_caller_frame
python -m unittest discover -s ftq_vm -p "test_*.py"
```

Still open: full framed branch/continuation execution and automatic physical address binding,
general source/caller/control assembly, remaining QEC lowering branches, universal compiler SSA
preservation, noisy decoder/correction semantics and guarded resource admission. The explicit
caller-frame channel rule is reusable infrastructure, not universal compiler correctness.

### Complete framed instruments and actual call execution — 2026-09-11

`SystemInstrumentJoint` proves that a jointly faithful family of payload observations determines
the entire instrument result. A nonempty observation family also determines records, list
length, outcome order and exact errors. `SystemInstrumentBlock` applies that rule to all caller
matrix blocks and proves that unitary, Kraus and both retained measurement outcomes commute
with those block observations. No positivity assumption is made on off-diagonal blocks.

`SystemFramedInstrument` adds identity caller spectators to the strict physical leaf adapter.
It uses the original reader and the original `SystemInstrument.run/execute`; it does not
introduce a separate control interpreter. Its transport proof covers every SysProg constructor,
including guards, loops and actual lexical call dispatch. Unsupported physical instructions
remain errors. The opaque-call variant needs only local call contracts, allowing a caller to
reuse the complete gadget result without revisiting its implementation.

`CompleteCaller.local_complete` proves that the actual `preparePhase()` lookup and dispatch
execute the original complete interleaved listing. The general block transport and joint-result
rule then establish `execute_complete` for every entangled caller input. The result is exactly
two ordered branches: syndrome false carries `callerMarginal ⊗ |000⟩⟨000|`, and syndrome true
carries the zero matrix. Both retain unrelated incoming classical records. Output weights are
exactly `[trace(input), 0]`; the retained caller matrix is unchanged in the successful branch.

`CompleteCaller.complete` combines the complete quantum result for a two-data-qubit caller
with the existing complete-call resource certificate: **5 peak qubits and 3300 ns**. This closes
the previous readout/retirement continuation gap for the framed physical subset. The earlier
live source-correct density theorem remains essential: final disposal alone could conceal an
incorrect preparation. Decoder service still has identity ideal quantum action; its resource
and record obligations are checked separately, and no noisy decoder implementation is proved.

`FramedControls` proves that reversing the outcomes or dropping the impossible outcome changes
the specified result. Exhausted call fuel, wrong arity and a missing callee retain their exact
errors. These control-semantic results do not imply resource admission for guarded programs.

The independent audit replays all thirteen operations of all seven listings, using two port
layouts and zero, unit and larger input scales. It compares both final record-indexed matrices,
including nonzero caller coherence. Retained measurement tests explicitly exercise
non-Hermitian off-diagonal caller blocks. A decoder read that is in range but lacks a producer
fails both the resource VM and the quantum replay.

Validation: **29 new clean proof gates; all 368 VM tests pass.**

```text
lake build FormalRV.Examples.EncoderPhase.FramedControls
python -m unittest ftq_vm.test_complete_caller
python -m unittest discover -s ftq_vm -p "test_*.py"
```

Remaining: automatic source/caller-to-physical address binding, general source/control assembly,
remaining QEC lowering branches and universal compiler SSA preservation, noisy decoder/correction
semantics, and guarded resource admission. Full framed execution is now proved in the explicit
caller/port coordinates of this adapter; it is not a proof of every OCaml lowering branch.

### Declaration-derived contiguous caller charts (2026-09-11)

`SystemPhysicalArena` checks a selected contiguous encoder block against the caller's declared
ancilla/data identity bounds. Its arithmetic chart places ancilla identities first and data
identities afterward, with distinct namespaces and checked offsets. Address recovery is
injective; every operand accepted by `SystemEncoder.wire` resolves to precisely its chart port.
The chart's selected-bit and global Pauli-axis laws reuse the existing partition proofs.
Neither chart construction nor bound certification enumerates permutations or basis states.

`SystemPhysicalBinding.read_addresses` connects this result to every expanded operand of the
actual strict physical reader, including count-sized allocation/release spans. Its framing
rule reuses the existing local-channel theorem under the generated chart, including arbitrary
caller coherence. Program identity bounds are not machine qubit capacity: inactive coordinates
are part of this mathematical representation, and the existing lifetime/scheduling certificate
still determines live storage. Callee register widths describe its footprint, not absolute
caller address ceilings; use caller/program totals to construct the ambient space.

`DeclaredCaller` derives the chart from the real caller's parsed totals and covers all thirteen
accepted instructions. It tests both namespaces, nonzero offsets, unsupported namespaces,
out-of-range blocks, and a 200,000-identity space without expanding quantum matrices.

`declared_offset.sysprog` is a hand-authored parametric `preparePhase(2)` call. Its gadget
footprint is three ancillas; its program declares five ancilla identities and two data qubits.
`DeclaredOffset` proves the inferred live state, complete expanded listing, actual call dispatch,
and complete framed call by reusing the existing local gadget contracts. The generated chart
also transports the live preparation contract into declared coordinates. The resource
certificate proves **5 peak live qubits and 3300 ns**, despite seven ambient identity coordinates.
This fixture is not presented as a newly compiled OCaml output.

Validation: **39 new clean proof gates** (31 explicit and eight generated resource gates),
and **372 passing VM tests**. The independent audit tests bases 0, 1, 2 and 100,000, caller
overflow, insufficient gadget footprint, reduced qubit/decoder/bandwidth capacities, increased
decoder latency, and complete record-sensitive quantum replay with nonzero caller coherence.

```text
lake build FormalRV.Examples.EncoderPhase.DeclaredOffset
python -m unittest ftq_vm.test_declared_arena
python -m unittest discover -s ftq_vm -p "test_*.py"
```

Closed here: the supplied-chart obligation for an already selected contiguous physical block,
and complete local/framed execution of a relocated parameterized call. Still open: inferring
block ownership from arbitrary source/caller regions, connecting every native physical gate
to its generated global-coordinate action, remaining QEC lowering branches, universal SSA
preservation, noisy decoder/correction semantics, and guarded resource admission. The general
address theorem accepts data blocks too; the concrete quantum preparation fixtures use ancillas.

### Native physical operators and complete execution (2026-09-11)

`WireObservationNative` closes the operator part of the preceding chart obligation. It proves
that the existing native padded matrix on a selected physical wire becomes the same local
matrix with identity spectators. The local matrix is arbitrary, covering nonunitary reset
Kraus terms as well as gates. Controlled Pauli operators and the existing native CNOT matrix
obey the same law, preserving control/target order and exact complex phase.

`SystemNativeChannels` applies these generic laws to actual encoder instructions and to each
native reset term. The reset-list proof composes channels symbolically, retaining coherence
between caller blocks and avoiding enumeration of combined reset outcomes. Retirement uses
the existing partial-trace/inactive-zero representation; it does not charge a physical reset.

`SystemNativeInstrument` uses the unchanged strict leaf reader with gates, resets and
measurements applied directly at the declared numeric addresses. Its chart theorem relates
that native execution to the existing framed executor for all control constructors and lexical
calls, preserving records, both measurement outcomes and exact failures. The coordinate map
and its result map are injective, with a proved inverse round trip. This is a full-state
equivalence, not a test of a selected marginal or total probability.

`NativeCaller.complete` proves the actual parsed `preparePhase(2)` call's complete result in
native coordinates. `complete_with_resources` pairs it with the existing machine certificate:
**5 peak live qubits and 3300 ns**. As before, the ambient seven identity coordinates include
inactive coordinates; their count is not the physical storage bound. The earlier live
code-state theorem remains necessary alongside final disposal.

Validation: **17 new clean proof gates and all 376 VM tests pass**. Independent numerical
checks exercise arbitrary complex one-site matrices, reset terms, both CNOT directions,
contiguous and permuted layouts, and entangled inputs. Omitting the base offset or reversing
the CNOT operands gives a detectable wrong result. The previous complete relocated replay
and machine-sensitivity tests remain part of the passing suite.

```text
lake build FormalRV.Examples.EncoderPhase.NativeCaller
python -m unittest ftq_vm.test_native_chart
python -m unittest discover -s ftq_vm -p "test_*.py"
```

Closed here: the native gate/channel-to-chart gap for the strict physical subset and complete
native execution of the relocated call. This does not extend the reader to unsupported
lowerings, infer arbitrary source block ownership, prove universal SSA preservation, implement
noisy decoding/correction, or admit guarded resource costs. The quantum control theorem cannot
substitute for the outstanding scheduling/resource obligations.

### Local gadget proofs under a shared native reader (2026-09-11)

`SystemNativeIdentity` decodes a common physical identity from the existing local readers,
even when their arena widths differ. It retains real operands, gate phase, allocation order,
measurement destination and release kind. The unused synthetic partner in a one-site tableau
instruction is omitted. Its native step is proved equal to the original native adapter's step.
No second instruction parser is introduced. The agreement check requires successful local
decoding and an identical caller decoding; two failures cannot certify an operation.

`SystemInstrumentAudit` checks source occurrences and derives the existing scoped transport
requirements. It preserves loop bounds, bindings, absolute call times and evaluated actuals.
Call queries require supplied opaque transport contracts. `SystemNativeAgreement.run_eq`
specializes this to local versus shared native readers with the same opaque call handler.
It does not expand those nested calls or invent their outputs. The executable source walk
enumerates instantiated loop iterations; symbolic caller proofs can continue using the existing
quantified `Requirements` rule directly. General automatic symbolic contract synthesis remains open.

`SharedArena.complete` reuses the already proved three-wire preparation gadget under a common
five-wire ancilla interpreter. It proves the complete actual call result and retains the
**5-qubit/3300-ns** resource certificate, without repeating the quantum calculation. Additional
checks cover three local address scopes and an arena at base 100,000 within a 100,003-ancilla
identity namespace. They inspect addresses/opcodes and do not enumerate quantum basis states.

Validation adds **23 clean proof gates; all 380 VM tests pass**. Lean controls check exact call
times/arguments, nested loop shadowing, out-of-scope operands, unsupported guarded bodies and
distinctions between gate direction, phase, measurement destinations and release/allocation.

The independent audit also constructs two simultaneous disjoint preparation calls with full
machine, gadget and program specifications. They finish in **3300 ns with 8 peak qubits**.
Reduced qubit, decoder, gate or bandwidth capacities fail; overlapping qubit footprints and
reused record destinations fail. Full quantum replay compares call order with chronological
interleaving on an entangled input and retains all four public outcome combinations. This
two-call reordering result is audit evidence, not yet a general Lean scheduling theorem.

```text
lake build FormalRV.Examples.EncoderPhase.SharedArenaControls
python -m unittest ftq_vm.test_shared_gadgets
python -m unittest discover -s ftq_vm -p "test_*.py"
```

Closed: checked transfer of local native body proofs to a wider shared reader, with a complete
actual-call example. Still open: automatic arbitrary caller/gadget-family assembly, the general
quantum schedule-reordering bridge, remaining QEC/SSA compiler correctness, and outstanding
symbolic/guarded scheduling and maintenance admission. Agreement alone does not prove resource
admission, lifetime validity, SSA or source QEC correctness; those obligations remain separate.

## 2026-09-11: branch-sensitive scheduling and source-record lower bounds

`SystemInstrumentScheduled.scheduled` now instantiates the existing indexed commutation theorem
with the actual instrument executor. It retains each original operation ID, requires successful
leaves, and needs a local commutation proof only for pairs inverted by the chosen ordering.
The new `SystemInstrumentOutcomes.unordered` comparison is equality of multisets of complete
states: quantum matrices, records, multiplicities and zero-weight outcomes all remain present.
Independent measurements may enumerate those states in different orders. Existing exact-list
execution theorems and their controls have not been weakened. Errors retain their identity;
the success premise prevents silently reordering distinct failures.

`SystemInstrumentCommutation` supplies channel/channel, channel/readout and readout/readout laws.
`SystemNativeCommutation` connects successful strict physical reads to the scheduling rule and
provides physical readout separation, disjoint retirement/readout, and ideal service laws.
Quantum commutation alone does not permit violating record dependencies, ownership or capacity.
Automatic discharge for every supported native operation pair is still unfinished.

`parallel_readout.sysprog` is a small hand-authored example with complete machine/program inputs:
two data measurements occupy 250 ns and two decoders occupy the following 700 ns. The Lean
`ParallelReadout.complete` theorem combines quantum scheduling equivalence with the canonical
**2-qubit/950-ns** certificate. A second chronological ordering reverses the measurement branch
enumeration; its named dependencies, protocol and service admission are checked separately.

`ProtocolCausalBounds` derives record readiness from an actual measurement, proves that it
survives arbitrary intervening accepted protocol steps, and derives the decoder deadline from
the same record. Its source theorem uses immutable occurrence IDs and source record streams.
`ParallelReadout.lower_bound` therefore proves **950 ns for every legal retiming**, without
using printed starts or loop periods as lower-bound assumptions. Together these give matching
time bounds for this example. The general rule remains parameterized by machine timing.

The independent VM audit checks 950 ns, a slower-decoder variant at 1150 ns, and a slower-readout
variant at 1100 ns. Insufficient decoder count, classical bandwidth or qubits, premature decoding,
record aliasing and inconsistent measurement latency all fail. Full quantum replay retains all
four public outcomes and detects their changed enumeration. The bandwidth model reserves
`ceil(units * 1000 / duration_ns)` per job, summed over overlapping jobs; it can conservatively
exceed a single rounding of pooled traffic. For example, two 400-ns single-bit jobs reserve
6 bits/us in total. This rounding assumption is explicit in the audit.

Validation: **50 clean proof gates (42 explicit, 8 generated); all 384 VM tests pass**.

```text
lake build FormalRV.Examples.EncoderPhase.ParallelReadout
python -m unittest ftq_vm.test_parallel_readout
python -m unittest discover -s ftq_vm -p "test_*.py"
```

Remaining: automatic full native-pair commutation and opaque multi-call assembly, universal
remaining QEC/SSA lowering correctness, and the outstanding symbolic/guarded scheduling and
maintenance obligations. This readout fixture is not a proof of an arbitrary compiled QEC
program. The earlier two-preparation-call quantum audit still needs its complete Lean assembly.

## 2026-09-11: automatic native reordering for simultaneous calls

`SystemNativeLocality` extends the exact physical commutation laws to arbitrary single-qubit
operators, CNOTs, preparation/reset lists, retirement and retained measurements. It reuses the
existing padded operators, CNOT projector identity and Kraus channels, uniformly over arbitrary
incoming matrices. No product-state, normalized-state or clean-ancilla assumption is introduced.

`SystemNativePairs.sound` proves the operand/record checker sound for every pair in the current
native identity alphabet: H, S, Sdg, X, CNOT, preparation, retirement, Z readout and ideal services.
It rejects overlapping physical operands even where the quantum operators happen to commute.
Two readouts also need distinct record destinations, and coincident CNOT operands are refused.
This alphabet remains narrower than all QEC/SysProg instructions; unsupported native reads fail.

`SystemNativeOrdering.scheduled` automatically discharges the global inversion obligations from
the existing named-order certificate and a per-occurrence audit. The audit obtains each action
from the strict native reader and ties its quantum and record footprint to the actual source
operation. The generic named-stream theorem then supplies separation for every inverted pair.
No per-pair matrix calculation or separately stored quadratic table is required. Global protocol,
resource and opaque call-ownership admission remain independent required certificates.

The large-address control exposed and fixed a real checker scalability problem: Lean's generic
decision procedure for a bounded-looking `Fin` quantifier enumerated the entire address namespace.
The checkers now explicitly traverse the touched-wire/record lists. Both the pair checker and
strict native reader pass at addresses above 100,000 without increasing recursion limits or
constructing Hilbert-space matrices. Cost still depends on explicit instruction/operand lists;
this is not a claim of constant-time admission for enormous expanded loops.

`parallel_calls.sysprog` persists the independently audited two-call fixture with complete machine,
gadget and program specifications. `ParallelGadgetOrdering.ordered_quantum` proves the quantum
reordering of all 26 actual expanded operations, including allocation and release, and the
canonical certificate checks **8 peak qubits / 3300 ns**. These calls are simultaneous, not
serialized into a 6600-ns schedule. The theorem compares original expanded call order against
the emitted chronological order. Deriving the complete functional output directly from opaque
source-call contracts remains a separate composition step.

Validation: **36 clean gates (28 explicit, 8 generated); all 388 VM tests pass**. Lean checks
100 representative native pairs plus shared-control, shared-record, invalid-CNOT, wrong-address,
unsupported-opcode and large-address controls. Independent Python replay covers 121 disjoint
operation pairs on an entangled input, plus counterexamples where shared wires or overwritten
records change the result. The persisted call fixture is also run by `ftq_vm`.

```text
lake build FormalRV.Examples.EncoderPhase.NativeOrderingControls
python -m unittest ftq_vm.test_native_pairs
python -m unittest discover -s ftq_vm -p "test_*.py"
```

Closed here: automatic native-leaf commutation and complete expanded-trace reordering for the
two-call example. Still open: general opaque source-call functional assembly, remaining universal
QEC/SSA compiler branches, and outstanding symbolic/guarded scheduling and maintenance admission.

## 2026-09-11: structured execution reaches the admitted chronological trace

`SystemInstrumentExpansion.expanded` proves correspondence between the existing structured
executor and the existing canonical finite materializer. It handles sequences, loops, nested
calls, simultaneous argument evaluation, lexical shadowing and absolute offsets. Materialization
decrements syntax depth at sequences and loops, whereas execution decrements fuel only at calls;
the theorem relates those limits explicitly. Neither interpreter was replaced. Success of actual
expanded leaves is required because reassociating failing branch computations could otherwise
change which error is returned. Guards remain refused by the materializer, not silently erased.

`SystemScalarSubstitution` and `SystemNativeSubstitution` discharge the primitive compatibility
law universally for the existing strict native reader. Inclusive endpoints, implicit count-sized
ancilla operands, record namespaces, Pauli annotations and malformed/unsupported reads are
preserved by the actual `instantiateOp`/`substOp` definitions. This is not an assumption that an
entire gadget already compiles correctly. `SystemNativeExpansion.scheduled` then combines this
law, the actual per-leaf read audit and the previous named-stream ordering theorem. Equality
retains complete quantum matrices, public records, zero outcomes and multiplicities, up to
branch enumeration order.

`StructuredParallelExecution.complete` closes the structured-to-scheduled gap for the prior
26-operation, simultaneous preparation-call example (8 qubits / 3300 ns). The new
`NestedReadoutExecution.complete` exercises caller and callee loops that both bind `lane`, two
nested call levels, count-valued operands, fresh records, releases and simultaneous opaque
batch reservations. Its source contains seven leaf instructions in two gadget definitions;
the canonical materialization has 28 actual instructions. Existing generated certificates also
check source completion, ownership, service envelopes, SSA, retirement and machine admission.

The new `nested_readout.sysprog` uses these deliberately different timings:

| Service | Duration per sample |
| --- | ---: |
| Prepare two ancillas | 600 ns |
| H | 75 ns |
| Route two ancillas | 400 ns |
| CNOT | 125 ns |
| Z measurement | 250 ns |
| Decode | 850 ns |

The critical chain sums to **2300 ns**. Retirement occurs alongside decoding after measurement.
Two samples per batch yield the concrete **4600 ns** schedule; two batches run simultaneously,
reserving two ancillas each alongside one caller data qubit: **5 peak qubits**. The current integer
rate model rounds each request upward: preparation reserves 4 qubits/us, routing 5 qubits/us and
measurement traffic 4 bits/us per sample. The two concurrent batch contracts reserve twice those
rates. Factory capacity is declared but unused in this example.

`lower_bound` proves **2300 ns for every legal retiming** using actual source quantum dependencies
followed by the measurement-to-decoder record dependency. It uses neither printed timestamps nor
loop periods. It is a lower bound for a relaxation to the flat graph, not a claim that 4600 ns is
optimal under opaque batch scheduling. `capacity_controls` proves rejection after lowering each
used machine capacity. VM mutations also cover all six latencies, missing releases/routes,
premature decoding, wrong allocation counts, call aliases and reused output records. The VM
caught a real error in the initial handwritten schedule (routing overlapping H on the same wire);
the corrected timing and the rejected variant are both retained in the regression tests.

Validation: **34 new clean gates (26 explicit, 8 generated); all 393 VM tests pass**. Numerical
replay checks all sixteen record combinations and the full final density on a coherent caller
input, in both source and chronological order. This numerical density audit does not substitute
for the Lean theorem's stronger preservation of zero outcomes and branch multiplicity.

```text
lake build FormalRV.Examples.EncoderPhase.StructuredParallelExecution
lake build FormalRV.Examples.EncoderPhase.NestedReadoutExecution
python -m unittest ftq_vm.test_nested_readout
python -m unittest discover -s ftq_vm -p "test_*.py"
```

Closed here: native structured execution through canonical expansion and quantum scheduling,
including the two tested nested/parallel call patterns. Still open: automatic complete functional
output assembly from opaque local contracts without whole-trace expansion, unsupported native
quantum branches, remaining universal QEC/source-code and SSA compiler correctness, and general
symbolic/guarded scheduling and positive idle-maintenance admission. The finite expansion theorem
does not by itself establish scalable parametric paper proofs; no OCaml production change or
paper resource conclusion is claimed in this update.

## 2026-09-11: complete opaque outputs and automatic contract lookup

`SystemInstrumentSummary.Realizes` is a successful complete-output contract: every input state
must produce the stated branch list. Equal errors cannot satisfy it. The dispatcher rule ties a
proved local body to actual gadget lookup, evaluated arguments, arity and fuel; the caller rule
reuses the existing scoped executor transport for sequences, loops and record guards.

`SystemPreparationReadout.suffix` generalizes the previous local readout/retirement calculation
to arbitrary return register/index, environment, offset and physical arena. It consumes exact
reads of all four continuation instructions, together with the local quantum branch theorem.
`SystemGadgetSummary` lifts arbitrary local output contracts through coherent caller blocks,
native address placement and agreement with the shared physical reader. Every matrix entry and
public record is retained; callers need no product-state or clean-spectator assumption.

`ParallelPreparationContracts` proves each actual preparation instance locally. Its checked
interleaved prefix has the same source-correct density as `LivePreparation`, and its full
continuation returns the appropriate syndrome index after explicit retirement. Thus a final
vacant arena is not the sole preparation-correctness obligation. The complete contract is
uniform over input matrices, time offsets and executable fuel; only the two address/record
instances in this fixture are instantiated here.

`OpaqueParallelCaller.source_complete` composes those local contracts without opening either
thirteen-instruction body in the caller proof. Its output is the explicit composition of the
two local branch summaries. There are four public outcomes in order `(false,false)`,
`(false,true)`, `(true,false)`, `(true,true)`, with weights `[input trace, 0, 0, 0]`. All four remain,
including a zero-trace input's four zero-weight outcomes. The full matrix-valued output is
expressed using the local address charts and partial traces, not merely these weights.

`SystemGadgetRegistry` makes call-contract lookup automatic. Each entry contains its name,
argument/start acceptance predicate, output family, and a proof for every accepted instance.
The existing source audit walks the caller and resolves its calls without walking callee bodies.
Missing entries and wrong arguments/arity are rejected; exhausted executable fuel cannot carry a
successful contract. `AutomaticGadgetSummaries.complete` uses the lookup result to prove the real
parallel caller's complete output and **8-qubit / 3300-ns** chronological resource certificate.
The same table also proves the quantum semantics of an optional record guard, including the
unchanged false branch. This guard example does not claim guarded resource admission.

Validation: **35 new explicit clean proof gates; all 395 VM tests pass**. The new independent
numerical audit compares composed opaque outputs against every actual instruction in source and
chronological order. Inputs contain caller coherence and entanglement with both private arenas;
input masses 0, 1 and 2.75 are covered. Wrong return records and omitted retirement alter the
contract and are detected. Numerical zero-Kraus coalescing retains every public outcome; Lean
proves the exact branch-list contract without this numerical simplification.

```text
lake build FormalRV.Examples.EncoderPhase.AutomaticGadgetSummaries
python -m unittest ftq_vm.test_opaque_call_summaries
python -m unittest discover -s ftq_vm -p "test_*.py"
```

Closed here: reusable complete-output lifting and automatic opaque contract composition for the
parallel preparation caller. The registry supports proofs of argument families, but this example
does not synthesize such proofs for arbitrary QEC gadgets. Its Boolean source walk still visits
concrete loop instances; the existing quantified scoped rule remains available for symbolic
loops. Whole-trace expansion is still used by the chronological resource/ordering certificates.
Remaining: scalable symbolic resource/ordering assembly, arbitrary gadget-family proof synthesis,
remaining universal QEC/source-code and SSA compiler correctness, unsupported quantum branches,
and general guarded resource scheduling and positive idle-maintenance admission. No paper
resource conclusion or whole-OCaml-compiler correctness claim follows from this update.
