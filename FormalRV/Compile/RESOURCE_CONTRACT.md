# QEC lowering and the virtual-machine resource contract

The production R2 interface now requires an explicit machine (`Rules2.compile ~m`). The CLI
rejects missing/incomplete machine input and carries selected capacities into the output.
An earlier inventory found 29 example files with machine/factory/program contracts, 313 named
gadget budgets, and 24 compiled listings with matching `.machine` inputs. These are historical
counts, not a current repository-wide admission result. See
[the input convention and proof boundary](../Examples/SYSTEM_SPECIFICATIONS.md).
Coverage and readable targets do not establish resource admission for every example.
Public system budgets now use named blocks: `spec gadgetName:` followed by an indented
`resource { qubits: N total, runtime: T ns }`. `program` and `factory` are reserved scopes.
Named clauses normalize into the existing budget fields; the same ledger and `Budget.sound`
theorem remain the proof path. Nested budget clauses are excluded from top-level resource reports.
Machine values now require explicit units as specified in `MachineSpectable.md`:
`total`, `ns`/`us`, `bits/us`, or `qubits/us`. OCaml and Lean validate dimensions before
normalizing durations to ns. Malformed unit declarations fail the checked entry points;
exact microsecond conversion never changes the compiled instruction schedule.

This review follows the current OCaml R2 lowerer and the Lean nanosecond system model.
The integration entry points are `QParamSpecSys/VerifiedResources.lean` for flat regions and
`StructuredResources.lean` for bounded loops/calls using the same resource interpreters. The existing
`#sys_resource` reporting path is not a complete lifetime or protocol certificate.
`HeaderTiming.certifyFile` derives the timing table from the parsed header and invokes that same
structured checker.
`ScheduledResources.certifyFromHeader` adds a checked indexed ordering of the original materialized
instructions, preserves every named quantum and record stream, and invokes the same strict checker.
Its resource certificate alone does not establish quantum equivalence of reordered instructions.

Current checked coverage includes emitted stabilizer extraction, a retained-carrier single-parent
lattice-surgery region and its adaptive consumer, and source-bound magic preparation/disposal.
Their certificates combine source/code recognition with the same named lifetime, route, record,
decoder and service checks. Persistent pool realization identifies the exact minimum homogeneous
qubit capacity. A complete T fixture now retains the actual guarded correction and exposes a parent
stream chronology gap. Complete T correctness, actual multiple-parent schedule certification,
opaque protection operations, raw physical execution and a universal executable/compiler theorem
remain open.

## What exists

The executable path is `.qppm` text → `Qppm_parse` → `Rules1.compile` → in-memory
`Qec_ast.file` → `Rules2.compile` → `Sys_ast.render`. The driver emits the intermediate
`.qec` text alongside `.sysprog`. It does not reparse arbitrary edited `.qec` text before
R2. A claim about a user-edited `.qec` file therefore needs a faithful QEC parser/export
bridge in addition to a theorem about the in-memory lowerer.

`Compile/ValidatedSurgery`, `ValidatedAdaptive`, and `ValidatedSequence` connect supported
actual QPPM→QEC certificates to ideal measurement/channel results. They do not certify the
complete OCaml QEC→system executable. `QEC` extraction proofs describe Lean-built circuits.
`Compile/SystemExtraction` also recognizes actual emitted CSS check circuits against the source
code. The new [CompiledMaintenance fixtures](../Examples/CompiledMaintenance/README.md) apply
that recognition to requested and compiler-inserted rounds. Universal R2 refinement remains open.
Commuting checks and the requested ideal measurement do not alone establish distance,
hook-error suppression, decoder performance, or noisy fault tolerance.

## The resource boundary

Use physical qubit identities in the system layer. A code declaration determines data-block
width, syndrome-check supports, logical representatives, and required extraction rounds.
The machine determines capacity and service timing. Virtual indices are names, not physical
positions; the maximum number of simultaneously owned names is the pool requirement.
An implementation still needs to realize that pool and the declared routing service.

`PoolRealization` now constructs a persistent injection into fixed physical slots across
the same checked allocation and release transitions. Every retained name keeps its slot;
fresh allocations use slots unoccupied by retained names. For canonical initial ownership,
the existing ledger peak is exactly the smallest homogeneous pool admitting such a history.
This leaves geometric routing and contiguous factory packing to implementation contracts.

| Instruction | Required state | Time | Space and services |
|---|---|---|---|
| `request_ancilla count=N` | Named range unallocated, count matches width | `reset_ns` | Own N physical qubits from request start; usable after reset finishes; reserve `ceil(1000*N/reset_ns)` qubits/µs of ancilla preparation bandwidth |
| H, S, Sdg, X, Z | Operands allocated and ready | `gate1q_ns` | Hold operands; one gate-control slot |
| CX, CZ, CY | Both operands allocated and ready; completed covering route | `gate2q_ns` | Hold operands; one gate-control slot |
| `measure` | Operand allocated and ready; declared record destination | `measure_ns` | Hold operand through measurement; produce record at completion; ownership continues |
| `route` | Named operands allocated and ready | `route_latency_ns` | Hold all named operands; charge routed **qubits per microsecond**, distinct from corridor count |
| `decode_syndrome` | Referenced measurement records produced and ready | `decoder_latency_ns` | One decoder slot and explicit classical input traffic; verdict available after completion |
| `pauli_frame_update` | Referenced syndrome records decoded | Declared frame latency; machine-block convention currently uses `gate1q_ns` | Explicit record traffic; frame representation/quantum interpretation is a separate contract |
| `request_magic` | Output port already allocated; fresh `work` range; unique species contract | `magic_state_latency_ns`, at least the contract's positive minimum | One virtual factory slot, output port, entire workspace, and explicit internal gate/decoder/bandwidth reservations |
| `release_ancilla count=N` | Exact owned range; all uses complete | Zero: an ownership event | Return that range; no reset and no implicit return of unrelated allocations |
| `ppm_rotate` | A synthesis/channel contract is required | Current aggregate magic-plus-decode timing | Aggregate declared demand is not a proof of internal gates, workspace, traffic, or state fidelity |
| Legacy `idle_extract` | Rejected by strict physical admission | No admitted primitive duration | R2 now emits code-derived check circuits with explicit allocation, routing, measurement, decoding, and release |

The factory service slot is occupied on its half-open request interval. Its workspace has
an independent ownership lifetime and needs explicit `release_ancilla`. The delivered magic
state's output port remains allocated until its consumer and eventual release. Releasing
workspace does not release the delivered state. A measured syndrome ancilla likewise remains
allocated until release; its classical record can outlive it.

`factory_tiles` and `cycle_ns` are forbidden machine fields. R2 uses the selected species'
explicit factory contract to allocate its declared physical workspace; it no longer invents
a workspace from 91 tiles times code width. State species may need different output width,
workspace, latency, decoding, and failure contracts. A factory count and output latency alone
do not determine these quantities. Maintenance round duration is derived from the actual
code's primitive check circuits and the machine's service latencies.

`QEC/Kernel/FactoryModel.FactorySpec` already separates assumed internal syndrome and
decoder demand from factory space. Its bank-level checks/cycle values cannot be copied
directly into per-request decoder counts or bits/µs. The strict physical trace's
`FactoryFootprint` now requires output and workspace sizes, a positive minimum latency,
and four internal reservations: gate-control slots, decoder slots, classical bits/µs,
and routed qubits/µs. All fields are authored; zero is an explicit assumption. These are
upper bounds on concurrent activity throughout one request, not total work or average rates.
The machine hold must meet the minimum latency; it is not extended a second time.

The internal reservations are added to the ordinary instruction weight in the existing
`MachineContract` check. Overlapping jobs and surrounding explicit operations therefore
compete for the same supply. The primitive request already charges one factory slot, and
the lifetime ledger already charges output and workspace, so neither is added again.
Internal preparation, protection, traffic and cleanup that are absent from the printed
trace belong in the factory contract. Separately printed output allocation and later
injection operations are charged directly and must not also be included there.

This remains an implementation assumption until a factory circuit or hardware contract
proves the declared envelope and completion. It is not a proof of distillation fidelity.
Current R2 requests produce one T or CCZ state; a count becomes serial requests with one
global latency. The strict contract does not model a pipelined factory, a batch's multiple
outputs, or phases that return parts of the workspace early. Output storage and workspace
remain distinct leases, and workspace still needs an explicit return after service.

## Your two machines

Keep the supplied numbers as hardware assumptions. The user confirmed that the omitted
bandwidths and factory workspace are research questions: infer the provision needed to
sustain the authors' schedules, or introduce clearly identified engineering assumptions.
Both declarations still need these quantities before establishing a full physical resource bound.

These are user-supplied assumptions, not yet faithful paper profiles. Cain et al.'s
space-efficient RSA point uses 11,033 qubits; 9,739 is the smaller ECC architecture.
Their `P=1160` counts parallel CCZ outputs, not physical gates or decoders. Five factory
code blocks form a batched distiller: the serial resource zone uses 2,565 qubits for ten
CCZ outputs per 120 cycles. The RSA parallel design uses two cultivation batches, hence
240 ms at the assumed 1 ms cycle. It also reuses freed factory qubits for later operations.
These distinctions prevent assigning logical parallelism or batch latency directly to VM
service fields. See [the primary paper, Appendices C, E and F](https://arxiv.org/html/2603.28627v1).

| Machine field | Space-efficient | Time-efficient |
|---|---:|---:|
| `qubits` (physical) | 9,739 | 102,000 |
| `factories` | 5 | 5 |
| `max_parallel_gates` | 1 | 1,160 |
| `decoders` | 5 | 1,160 |
| `classical_data_bandwidth` (bits/µs) | Unspecified | Unspecified |
| `qubit_routing_bandwidth` (qubits/µs) | Unspecified | Unspecified |
| `ancilla_bandwidth` (qubits/µs) | Unspecified | Unspecified |
| `gate1q_ns` | 25,000 | 25,000 |
| `gate2q_ns` | 50,000 | 50,000 |
| `measure_ns` | 550,000 | 550,000 |
| `reset_ns` | 250,000 | 250,000 |
| `route_latency_ns` | 1,000,000 | 1,000,000 |
| `decoder_latency_ns` | 1,000,000 | 1,000,000 |
| `magic_state_latency_ns` | 120,000,000 | 120,000,000 |

The strict machine reader requires all seven supply fields, including three bandwidths; an
unspecified value is not zero or infinite capacity. Classical **storage** is another resource:
`c` and `syndrome` widths name virtual storage, but the supplied machines contain no storage
capacity or buffer-lifetime contract. No classical-memory capacity theorem is claimed.

Reset and measurement also have hardware assumptions beyond these fields. A request for
N ancillas holds all N qubits for one `reset_ns` and reserves their preparation rate against
`ancilla_bandwidth`; it normally has no classical traffic and uses no gate-control slot. Measurement
holds its qubit and charges its output bit, but no independent detector or readout-channel
capacity is declared. The classical bandwidth check alone does not prove those capacities.
Factory service contracts do not close these primitive reset/readout assumptions.

Do not copy the legacy `System.Machine` bandwidth values into these fields: its
`syndromeBandwidth` uses checks/cycle and `routingBandwidth` counts concurrent corridors.
Neither is already a physical transfer rate. The current three paper-audit `.sysprog`
headers also still select distance three, one factory, and the default timings; they are
compiler examples, not emitted implementations of the two proposed machine profiles.

`MachineContract.requiredSupply` inverts the service check for a fixed, certified schedule.
Its reuse theorems prove that the inferred per-axis provision suffices and that every
accepted provision meets it. Record three different statuses in paper audits: **reported**
parameters, **inferred requirements under this model**, and **engineering assumptions**.
The inferred provision is not a claim that an author explicitly used that hardware, and it
is not a globally minimal architecture across all possible reschedulings. An inference from
an incomplete operation trace is only an incomplete-resource requirement.

The current service checker reserves integral units per microsecond separately for each
operation. Thus its inferred capacities are the smallest accepted by **that reservation
model**, and can overprovision a device supporting fractional or burst service. For example,
moving five qubits in one millisecond averages 0.005 qubits/µs but rounds to one reserved
qubit/µs. Paper-level necessary bandwidth bounds should also retain unrounded work/time
ratios; these must not be confused with sufficient, rounded schedule reservations.

For explicit traffic, the new service certificate reserves
`ceil(1000 * transferred_units / duration_ns)` for the whole operation window. Reads and
writes both contribute to classical transfers. This is a declared uniform service model;
burst transfer and buffering require additional contracts. Factory-internal traffic uses
the separately authored reservation envelope above; it is not inferred from the request's
empty read/write list.

## One proof route

1. Preserve and parse the actual emitted system instruction sequence. Reject malformed
   workspace/operand syntax rather than silently dropping resource-bearing fields.
2. Check named ownership with `Lifetimes`: allocations, busy intervals, explicit returns,
   factory workspace, and a peak over all live identities, including idle allocations.
3. Check `Protocol` on the same sequence: route before a two-qubit gate, measurement before
   decode, decoded records before feed-forward, and no undecoded syndrome left at exit.
4. Check machine service capacities on the same timed sequence and its certified qubit peak.
   `MachineContract.check_service_bound` reuses the existing proved `Laws.peakSpec` and
   `loadAt_le_peakSpec`, so acceptance bounds service load at every instant. The strict
   certificate always supplies the resolved factory demand to that same check; a missing
   or duplicate species contract is refused before capacity checking.
5. Separately attach the quantum circuit/measurement certificate and implementation contracts.
   A resource certificate alone cannot establish computation or fault tolerance.

The base checker still checks straight-line regions. `StructuredResources` now feeds it an
exactly expanded verification trace for bounded loops and calls at a declared witness;
the source file keeps its structured syntax. Runtime guards and recursion require further
composition rules. This does not yet certify large parametric paper programs. The existing
fast `peakOf` implementation still lacks its general equality proof against `peakSpec`;
the strict service checker uses the proved specification and is quadratic in trace size.

The reusable extension should carry one boundary state per region: live qubits and their
readiness, available route capabilities, produced/decoded records, and resource peaks.
Sequential composition carries that state forward. A loop theorem must prove an invariant
for every iteration, including substituted indices and disjoint/reused resources. A call
theorem must validate actual argument substitution and all resource bases. Branches must
join ownership and record provenance soundly; a conditional free cannot release a resource
on the other branch. These should extend the same checked transition relation.

## Findings that prevent a stronger claim today

- The old `machineFits` compares only qubits, factories, and gate control. Its success does
  not imply that the declared decoder or either requested bandwidth limit was checked.
- The old `peakLive` uses anonymous counts, implicit closes, and representative loop
  traversal. It is not an identity-based proof of the maximum concurrent qubit allocation.
- The old scheduler compares only the first index of some ranges and does not establish
  route capability existence. Dependency ordering cannot prove a missing route exists.
- A round-trip check establishes syntax retention, not that every gate implements the
  declared stabilizer. The complete emitted-circuit/channel bridge is still open.
- Aggregate `idle_extract` and `ppm_rotate` need code-specific implementation contracts;
  they must not make gate, ancilla, decoder, magic, or communication costs disappear.
- A real factory contract must account for its internal protected storage and decoding,
  state quality, and whether throughput overlaps requests. One global latency and tile
  count is currently an abstract sequential-service model.
- Readiness after an explicit magic request does not prove that a later injection consumes
  the correct state species. An allocated ordinary ancilla can still be passed through the
  same primitive gate pattern. The
  QEC preparation witness supplies a code/port binding. A source-authorized complete injection
  recognizer and its channel proof are still required.
- `syndrome` records require decoding; `c` records are directly readable after production.
  The circuit bridge must justify that classification for encoded logical readout.

The legacy `System.Compile.opHold` cycle scheduler and `QParamSpecSys.opHoldNsAt` are different
models. In particular the former has a positive release hold while the actual nanosecond
model uses an instantaneous ownership event. Existing theorems about the former are not
timing-equivalence theorems for R2 output.

## Reproducible checks

The separate `compiler/test/stabilizer_extraction.ml` regression checks actual R2 gates using
exact Pauli conjugation: 84 readout pullbacks, 1,568 preserved stabilizer/logical observables,
and 252 rejected dropped-CNOT, reversed-CNOT, and wrong-basis mutations. It covers surface
d3/d5, Steane, and LP2, including nonzero data and encoded-ancilla placements. This is exact
finite executable regression evidence, not a universal Lean theorem about R2.

## Connecting actual extraction instructions to the source code

`Compile/SystemExtraction.lean` recognizes the actual reset/H/route/CNOT/measure/release
sequence and checks its complete normalized instruction list against the existing CSS
extraction representation. CNOT direction, support order, measurement basis, and syndrome
record association are retained. Extra quantum instructions and unrecognized side effects
are refused. Timing and ownership are checked by the existing resource certificate on the
same trace; the circuit recognizer does not establish these again.

`Examples/CompilerExport/SystemCode.lean` exports the exact OCaml code declaration used to
construct the system fixture, through the existing AST exporter. The extraction certificate
derives its CSS matrices from those supports and separately checks that their signed
stabilizers equal the interpreted source declaration.

The resulting semantic statement reuses `CircuitSemantics.extractionRound_measures_code`:
each actual check block's data observable is its source stabilizer, in the declared order.
This is a per-check ideal Heisenberg statement. It does not prove the joint full-round
measurement channel, noisy error suppression, or distance-preserving circuit scheduling.
The interpretation of reset followed by H as preparation in the X basis, and routing as
preserving virtual qubit identities, are explicit VM implementation contracts. There is
no physical placement or SWAP-network proof hidden in the normalization step.

The source connection matters for syscall completeness. A physical measurement written to
`c` is directly readable in the generic protocol model; syndrome output requires decoding.
Relabeling extraction output as `c` can therefore bypass a resource-only decoder check.
The extraction recognizer requires the source-associated syndrome register and indices,
while the whole-trace protocol requires a decoder for those outputs. Both checks are needed.

Remaining quantum work includes full-round CSS composition,
multiple-parent layouts, complete injection and raw system execution. The same trace model
still needs scalable call/branch summaries, applications of loop invariants to the paper
programs, source-authorized magic consumption and classical-storage capacity/lifetime rules.

## Bounded loops, calls, and reusable invariants

`Materialize.lean` interprets the printed system program at a complete scalar witness. A
successful expansion has a declarative `Expands`/`Trips` derivation: every executed call body
and every loop iteration contributes its operations exactly once. A loop binds `lo+j` and
adds `j*period` to its clock. Call arguments are evaluated simultaneously in the caller;
the callee receives its formals and the global witness, without capturing caller-local
loop variables. All time offsets are converted to nanoseconds before addition. Proven
substitution rules retain values in every indexed field, including range endpoints,
factory workspace, consumed sites, record bands, and opcode arguments.

`StructuredResources.FileCertificate` binds this expansion to the existing allocation,
protocol and machine service certificate. It checks global materialized addresses against
the program's declared widths. Gadget widths describe local extents and are not interpreted
as absolute upper addresses. Uncalled gadget bodies may contain unsupported constructs;
executed guards, recursive calls, unresolved arrays/names, ambiguous declarations and fuel
exhaustion are refused. Operations are not sorted: overlapping iterations that produce a
nonchronological traversal are currently refused. Declared gadget spans are not trusted for
admission and are not certified by this wrapper.

The compiler's extraction builders retain their local-zero OCaml frame convention. The
executable printer now exposes those existing bases: local ancillas use `abase+i`, syndrome
records use `cbase+i`, and a caller-owned encoded ancilla retains `dbase+i`. This occurs
before the OCaml `RAnc`/`RAncPatch` tags lose their distinction in text. The Lean checker
therefore follows ordinary explicit argument substitution; it does not invent an implicit
calling convention. This changes regenerated extraction gadget text. Other custom gadget
calling conventions still need the same export audit; old corpus files were not bulk
regenerated by this change.

Closure checks now cover workspace and all site upper endpoints on both sides of the
export boundary. The old free-variable walk missed these resource-bearing positions.
Controls require undeclared names there to be refused and fully declared values to work.

## Charging factory-internal services

The strict certificate now requires each requested species to resolve to exactly one
`FactoryFootprint` with all four internal service fields and a positive minimum latency.
These contracts are supplied explicitly to the Lean certificate. The current OCaml machine
syntax does not yet serialize the internal service fields; they are not reconstructed from
the emitted factory count, latency, or `factory_tiles` comment. Missing or ambiguous contracts,
undersized workspace/output ports, and a request shorter than the contract permits are refused.

`MachineContract.weight`, `check`, and `requiredSupply` have one additional reservation
argument. Their primitive-only default remains available to existing generic callers, but
both strict file-certificate paths always supply `factoryDemand` from the same contracts
they validate. There is one lifetime ledger, one operation-window list, and one semantic
service maximum. The new monotonicity rules show that stronger internal reservations cannot
reduce the demand or required provision. `VerifiedResources.request_contract` exposes the
resolved contract, latency and footprint obligations for each actual emitted request.

`VerifiedResources.implementation_services_fit` is the reusable link to an implementation:
the implementation's demand must stay below each operation's complete reservation while
the window is active, and be zero outside that window. The theorem then bounds the total
demand over every operation instance by the certified machine supply. The outside-window
condition prevents late cleanup from being silently filtered out. Proving that a physical
factory realizes this contract, partitioning all physical activity into these operations,
and proving output quality remain separate obligations.

## Actual lattice-surgery instructions and signed check instruments

This audit corrected two production R2 omissions. Canonical seam controlled gates now have
named, deduplicated routes, with their latency included in the schedule. The split measurement
now writes a fresh raw-classical result instead of dropping its record. Its internal `CScratch`
tag prints as `c`, shares SSA identity with authored `CRec`, and relocates with compiler-owned
records through loops and the explicit gadget classical base. It adds no new public opcode.

Scratch freshness required more than reserving the latest seam. R2 now scans the complete
relevant subtree for explicit record reads and writes, including future bands, decode inputs,
conditional selectors and loop bounds. It keeps a separate reservation floor and applies it
when allocating compiler-owned records, so extraction-only loops do not acquire phantom
storage. Private, unplaced `PpmRot.rbits` is excluded. Loop bodies clear inherited seam state;
an outer open merge's selector or split is refused inside a loop until its scope can be
represented faithfully. Twenty-one focused regression controls cover these cases, including
public direct-lowering entry points. The existing 33 Choi-channel cases caught and now guard
against the initial split scratch overwriting a measurement result.

The new proof route reuses the existing signed Pauli algebra and canonical check instrument:

| Module | Checked obligation |
|---|---|
| `PauliWordMatrix` | Signed Pauli multiplication equals matrix multiplication, including overlapping supports and all four phases; chronological words retain their order. |
| `SystemControlled` | Controlled word composition, the explicit Z sign correction, reset/H preparation, and both X-check and reversed-CNOT Z-check projector instruments. |
| `SystemSurgery` | Every actual operation tokenizes; only routes and releases leave the quantum spine. The retained spine matches the source's signed merge and parent observables, fresh check addresses, measurement destinations, exact decoder bands/rounds, and split. |
| `SystemSurgeryQuantum` | Each retained word has the full ideal density-matrix branch, with proven width/index bounds. Exactly aligned lists compose those existing canonical instruments in execution order. |

The source's logical Y is `−Y₀Y₁Y₂`, so its controlled Z phase is essential. The recognizer
uses the system gate table (`Z` is gate1q 3; gate1q 4 is `Sdg`) and accepts redundant target
Pauli annotations only when they agree with the controlled gate. It never treats those
annotations as permission to change the gate axis or erase an unknown operation.

This is not yet a full physical system-program channel theorem. The word interpretation
needs a proved correspondence to the physical gate address convention. Discarding a measured check in the reduced
quantum description does not release its physical lease; that remains an explicit resource
operation. Routing, reset, readout, decoder correction and physical noise contracts remain
implementation obligations. Concurrent parent blocks and arbitrary nested user-gadget frames
also remain outside this checked single-parent layout.

The subsequent large-corpus run exposed a performance regression in repeatedly joining the
same symbolic reservation floor with the allocation cursor. R2 now records that the cursor
already satisfies an applied floor and caches the explicit endpoints it has reserved. Only
a new floor invalidates that fact; advancing the cursor preserves it. Loop subcontexts reset
the cursor, floor and cache together. This retains the existing conservative, monotone record
bound syntax instead of inserting new subtraction expressions into loop bounds. Six more
controls bring the reservation tests to twenty-seven: 200 repeated symbolic allocations keep
constant cursor-tree size, advance by exactly one per allocation, and preserve freshness;
new floors and exponential loop bounds are covered too.

## Retaining the surgery carrier and checking a real consumer

`SystemSurgeryTensor` proves the missing coordinate conversion explicitly. In the existing
little-endian Pauli interpreter, appending a Pauli places it at the highest wire index.
The equivalence maps `(data, carrier)` to `data + 2^n * carrier`; it preserves all four signed
phases and simultaneously reindexes input states and operators. It does not insert a physical
SWAP or equate two incompatible tensor orders by assumption.

## Persistent physical pool and primitive CNOT correspondence

`PoolEmbedding` extends any incoming finite placement while keeping all retained names in
their slots. `PoolRealization` applies that construction to the existing checked lifetime
transitions. Its `Realizes` witness threads one intermediate placement through every step;
append and split rules preserve that same boundary placement. Opened workspace cannot alias
a surviving output port, and only an explicit return removes a name. Release followed by a
later allocation may reuse a slot without pretending that its old quantum state was reset.

The pool theorem proves both directions: for canonical initial ownership, a persistent
homogeneous placement exists exactly when the capacity meets the same ledger's peak.

`SystemPrimitive` connects both CNOT directions to the repository's existing Boolean
`Gate.applyNat` matrix. It cancels the common proved rotation phase, transports both indices
through the explicit high-bit equivalence, and obtains the exact controlled-X or reversed
Z-check primitive. The theorem requires distinct, in-range control and target wires.
The Boolean gate type has no CZ or CY constructor, so their phase-aware correspondence
is supplied by `SystemPhasePrimitive` below. Pool cardinality does not
supply geometric packing, reset, readout, routing or factory implementation proofs.

The subsequent magic-preparation audit found two production defects. Encoded-Y preparation
emitted encoder CNOTs without named routes, and both its growth extraction and logical-data
re-encoding advanced the clock by measurement time alone. R2 now routes every encoder CNOT
before starting it and charges all extraction clocks, completion bounds and release endpoints
using the existing machine interpretation: `max(1, rounds) * (4*gate2q + measure + reset)`.
The symbolic expression uses only natural subtraction by the constant one, preserving the
existing conservative loop-bound calculation. Decoder latency is charged separately.

The new `y_encoder_routing` controls cover four code configurations, concrete preparation and
re-encoding schedules, symbolic and zero-round durations, calls, loops, record freshness,
decoder readiness and releases. The full isolated OCaml suite passes. This repairs the
generated schedule; opaque `IdleExtract` still needs an implementation contract and remains
refused by strict physical resource admission. It does not acquire free extraction ancillas
or an implicit typed magic-state consumption proof from this timing repair.

The timing audit also identified a legacy reader limitation: `Rules2.machine_block` omits the
authored `decode_syndrome` alias and explicit frame timing, while `Spec.paramsOf` assigns frame
time from gate1q. The emitted `#holds` header retains both actual values. Strict file admission
compares all eight timing fields with that header, so an incomplete or underpriced legacy
interpretation cannot pass that check. The legacy machine-block conversion remains a separate
repair; current strict certificates use their explicit, checked header timing.

## Signed primitive correspondence for the same surgery checks

`SystemPhasePrimitive` gives an addressed controlled-X/Y/Z dictionary in the existing complex
rotation semantics. Its nine clean rules preserve the exact normalization of the controlled
gate and the relative control-sector sign of an emitted check-Z. The X case agrees with the
independent Boolean CNOT matrix. The rotations are a mathematical refinement of the virtual
gate contract; they are not additional emitted instructions or additional machine charges.

## Header-derived timing and source-bound magic provenance

`HeaderTiming` reads all eight required `#holds` values without defaults. Its inverse theorem
proves that it recovers exactly the table admitted by the existing `timingMatchesHeader`
predicate, including the independent frame-update latency. Missing or duplicate required
fields fail. The wrapper's soundness and completeness rules preserve the exact result of
`StructuredResources.certifyFile`; capacities and factory contracts remain explicit inputs.

`SystemMagicPreparation` binds a scoped QEC allocation/preparation pair to an adjacent system
allocation/request pair. It checks the explicit code, logical extent, single delivery count,
species, physical width and full ordered distinct ancilla port. It does not guess a code
from a width. Its nine generic rules include exact source/system boundaries and indexed
operations.

The test exporter serializes the very QEC nodes passed to the current R2 builders and the
code used by them. It derives and checks the operation boundary against the actual prefix.

The next full T-injection boundary is now explicit. Current R1 lowers even singleton-X
measurement through nondestructive lattice surgery; spending the token must not implicitly
release its qubits. Joint data/magic measurements need a checked multiple-parent address
mapping, and the current parallel parent streams need a justified chronological interleaving
before strict resource admission. Merely permuting operations does not preserve this ledger:
start-time checks and even equal-time allocation/release peaks can change. Preserve each
stream's dependencies, check the resulting schedule with the same resource interpreter, and
prove its quantum/record correspondence. Guarded quarter corrections, encoded-Y extraction,
raw record execution and physical factory/protection contracts remain open as well.

## Lifetime rules for the scheduling boundary

`LifetimeFrame` proves four reusable rules over the existing `validStep`, `advance` and
`step`. A locally accepted operation is globally accepted when the two states agree on
opened-key presence and used/released-key readiness, and the global clock permits its start.
An operation leaves the complete ordered leases of a disjoint footprint unchanged, including
their `busyUntil` values. Allocations, factory workspace, ordinary uses and explicit returns
all participate in that footprint. The theorem imposes no equality on peaks or clocks and
does not introduce a parallel execution interpreter.

The indexed wrapper described below now retains the
original materialization, exact multiplicity, named dependencies and the existing resource
certificate on its ordered operations. Actual addressed quantum equivalence remains separate.

## Exact indexed schedules and the complete T boundary

`IndexedSchedule.Witness` identifies every instruction by its original finite index. Its
permutation check includes every ID exactly once, even when instructions have identical
contents. It proves operation multiplicity, an invertible original/scheduled index mapping,
exact lookup transport and stream projection rules. Timestamps and operations are unchanged.
Chronological start times are required; the caller supplies an explicit equal-time ordering.

`ScheduledResources` derives dependency streams from the actual instructions: allocation,
factory workspace, ordinary use and release for every quantum key, plus every record read
or write. In particular, decode and a later consumer must retain their shared record order
even if both only read it. Each stream must retain its original instruction-ID projection.
The wrapper invokes the unchanged whole-region checker after ordering. This global check
is essential: rerouting one member of a three-qubit route can invalidate a gate capability
on its other two members, although the per-key projections still agree.

The resulting certificate connects the original call/loop materialization to the exact
selected trace, checks the same header timing and declared widths, and reuses the existing
lifetime, protocol, factory and capacity proofs. Every prefix fits the chosen qubit supply.
Service-window load is invariant under this exact permutation, so the same all-time bound
also accounts for every original operation's charge. Qubit peaks are checked in the selected
event order and are not equated across permutations. No quantum commutation theorem or
magic-consumer authorization follows from this resource certificate. Magic provenance must
be checked on the selected trace with correctly transported producer/use boundaries.

`compiler/test/system_injection.ml` now calls public `Ppmc.rot_to_ppm` for a positive exponent-3
rotation about Z(data0), then the full current `Rules1.compile` and `Rules2.compile` on Steane.
This tests that public gadget path; it does not assert a
general `Prog.compile` theorem or prove the exporter faithful. The small nanosecond timings
and two-code-block factory workspace are explicit artificial test assumptions.

## Actual joint-prefix chronology and shared quantum coordinates

`SystemTensorPermutation` and `SystemTensorEmbedding` prove little-endian basis transport,
identity spectator padding, and preservation of matrix products, adjoints and scalar phases.
They use the surgery dictionary's convention explicitly; the older padding library has a
different basis order. Operator padding is valid on arbitrary ambient states. It does not
assume that an ambient density matrix factors as a local state tensor spectator identity.

## Check reset and readout in the shared physical coordinates

The complete reset/primitive/readout/record interleaving theorem, encoded T/Y
preparation, temporal magic consumption, later `IdleExtract`, guarded correction and full
injection remain open. Physical reset/readout implementations are still backend contracts.

## Visible machine, gadget and program specifications

`FormalRV/Examples/FTQVM/README.md` is the entry point for two explicit reference listings,
`space_efficient.sysprog` and `time_efficient.sysprog`. Their machine blocks contain the
user's 9,739- and 102,000-qubit profiles and supplied instruction latencies. The additional
64-bit/us classical bandwidth, 16-qubit/us routing bandwidth, 1-ms frame latency and factory
implementation reservations are explicitly provisional engineering assumptions. No number is
attributed to a paper, fitted to an RSA runtime, or inferred from the trace's required supply.

These are hand-authored resource-contract examples, not new OCaml exports, a complete
fault-tolerant implementation, or RSA performance claims. They do not consume the delivered
magic state. The current machine schema also lacks a classical memory-capacity field and
separate measurement/reset controller limits; record addresses and ordering are checked, but
a physical classical-memory bound is not implied. Full compiler and quantum proof obligations
listed above remain open.

## Specifications in the existing DJ system artifact

The user's requested `FormalRV/Examples/DJ/DJ.sysprog` now directly contains the machine,
factory, whole-program and all fourteen named gadget specifications. It also states the
small witness `theta=0, phaseNum=0, phaseDen=1, n=2, a=1`. The machine retains the actual
compiler-default test timings in the existing schedule, rather than attaching incompatible
RSA-profile latencies. Its capacities are provisional: 9,739 physical qubits, one factory,
one gate, five decoders, 64 bits/us and 16 qubits/us. Factory workspace is the emitted 91 tiles
of nine physical qubits, with a separate nine-qubit output and assumed internal reservations.

The whole-program target of 9,739 qubits and one second, and thirteen gadget targets of
9,739 qubits and 100 ms,
are authored obligations, not proven bounds. No instructions,
timestamps, or quantum semantics were changed to insert specifications. See SYSTEM_SPEC.md
in the DJ folder.

## Compiled resource corpus

`ResourceCertificateCommand` generates ordinary proof declarations using the existing
`VerifiedResources`, `StructuredResources` and `ProgramResourceBounds` framework. It adds no
resource interpreter or trusted admission oracle. The protocol now requires completed decoding
for frame inputs in both classical registers, and the compiler accounts for empty idle work and
aliased extraction parents. Fresh compiler and kernel regression checks cover those repairs.


## Primitive machine inputs and separate factory requirements

The compiler and QParamSpecSys machine grammar reject `cycle_ns` and `factory_tiles`.
Current system output has no independent cycle header. `machineBinds` additionally rejects legacy
cycle metadata and either removed field, including direct typed declarations that bypass parsing.
QEC cycle time is a derived property of the implemented schedule, primitive timings and service
constraints. The removal does not by itself complete the positive idle-maintenance implementation.

Factory physical workspace is read from the separate `spec factory` contract in the input
configuration and passed explicitly to R2. A magic request without that contract is refused.
Workspace allocation and release remain in the output. The retained factory contract must agree
with the compilation input during regeneration. This keeps implementation requirements separate
from the machine's physical supply and allows the future gadget call rule to reserve them.

Confirmed gadget design: call frames own private resources; overlapping calls cannot borrow the
same data qubit at any internal phase. Contracts may expose resource demand profiles, but callers
never inspect implementations to relax that ownership boundary. Upper bounds use admitted witness
schedules; universal lower bounds require independently justified mandatory work and durations,
not merely upper resource reservations. Maintenance responsibility follows ownership through calls.

## Permanent retirement from admitted execution

`LifetimeRetirement` now derives absence from every later full lifetime footprint from the
existing lifetime execution and historical SSA proofs, including released factory workspace.
The resource-certificate command exports `executed_trace_ssa_checked` and
`retired_ancilla_names` for both ordinary and reordered traces.

Physical slots can be reused under fresh names; historical name intervals are not physical
reservations. Exact scope, counterexamples, actual machine variants, and independent audits
are recorded in [LifetimeRetirement](../Examples/LifetimeRetirement/README.md).
Universal lowering correctness and automatic quantum locality construction remain required.

## Exact counted physical spans

`SystemSites` transports raw compiler ranges to the canonical lifetime checker's exact physical
keys, for arbitrary parameter environments. The range arithmetic is shared with selector transport
through `QParamSpecSys.RangeEncoding`. Allocation and release name the same span, reached empty
requests are refused, and separated name intervals compose without reopening either child's proof.

The production examples in [PhysicalRanges](../Examples/PhysicalRanges/README.md) have
matching VM observations, and matching lower/upper bounds on two different
preparation latency/bandwidth profiles. This does not prove the compiler's expression simplifier,
arbitrary loop declaration inference, or universal lowering/SSA preservation.

## Lexical loop declaration ceilings

`DeclarationCeiling` reuses the existing certified interval walk for every reached loop iteration.
Temporary renaming separates body variables from outer endpoint references. The compiler now bounds
each lexical body's four register ceilings before joining its parent instead of assuming that the
last iteration reaches the largest address. Literal empty loops contribute no declaration.

[DeclarationLoops](../Examples/DeclarationLoops/README.md) checks actual inferred symbolic outputs
for all valuations and audits optimized schedules under two gate latency/capacity profiles. The
whole declaration traversal, unsupported exponent families, and call-summary transport are not
certified by this local bound rule. No witness-dependent fallback claims an unjustified bound.

## Opaque call declaration transport

`DeclarationCall` transports each of the four public register extents through simultaneous formal
argument binding. `Sys_ast.call_totals` now uses the renderer's public declaration and the declared
formal order, replacing guesses about trailing private-frame positions. Malformed or unresolved
calls are explicit refusals. The proof transports the callee's local bound without reopening its
body; correctness of the callee's public declaration remains a separate obligation.

[DeclarationCalls](../Examples/DeclarationCalls/README.md) checks actual compiler substitutions for
all environments and four machine-sensitive opaque-call schedules. Private memory uses the proved
invocation peak for the entire call; services reserve the full declared profile. Both interpretations
are checked independently in the VM.

## Source-linked system selectors

An empty half-open band starting at zero became the inclusive singleton `c[0:0]` in the OCaml printer.
`Sys_ast.band_endpoints` now preserves the empty key list for every parameter value. The existing
resource admission boundary remains unchanged; empty ordinary operands are not newly admitted.

[SelectorTransport](../Examples/SelectorTransport/README.md) exports an actual QEC input and its
production R2 output under an explicit machine, proves selector agreement for all parameter
environments, and audits physical guard execution against independent source parity calculation.
The exported source AST association and general OCaml simplifier correctness are still trust
boundaries; body lowering and whole-compiler SSA induction remain required separately.

## Uniform public gadget frames

`PublicFrame` constructs the existing `IdentityTransport.OpImage` for arbitrary uniform
per-register offsets. It proves exact inclusive-range, record-group, allocation/release/workspace,
consumption and Pauli preservation. Canonical memory/protocol execution and complete service load
curves then transport without replaying a child proof. Historical allocation and record uniqueness
are preserved in both directions, including factory workspace and released identities.

[PublicFrames](../Examples/PublicFrames/README.md) tests actual public-frame/declaration/scheduler
passes with a preparation, routing, CNOT, measurement, decoding and release protocol. Three machine
profiles vary decoder capacity and latency. Independent VM
simulation agrees; reducing each used capacity is refused in the VM. The VM additionally
tests changed latencies, missing protocol steps and aliased frames.

Uniform public offsets do not justify merging internal namespaces that receive different offsets,
nor prove arbitrary nested argument/binder traversal. These require the existing checked identity
witness or additional universal compiler lemmas. The fixtures start from physical gadget ASTs;
they do not establish universal QEC/SSA lowering correctness or guarded resource admission.

## Checked nested public call arguments

`PublicCall` shares normalized simultaneous substitution with `CallSubstitution`: a frame offset
and its original argument are evaluated in the caller before any child formal is installed.
`gadget_body_for_export` now checks unique resolution, unique formals, exact arity, and canonical
extraction-helper signatures instead of silently rebasing malformed calls by position.

[PublicCalls](../Examples/PublicCalls/README.md) checks actual symbolic argument exports for all
caller valuations and certifies three nested wrapper/loop/protocol fixtures. Independent VM audits
verify local peaks, explicit releases, inherited frame bases, and complete opaque service profiles.
The uniform frame SSA lemmas reuse the existing compositional history transport theorem. General
namespace merging and whole-traversal QEC/SSA preservation still require additional source proofs.

## Lift resolved frames through complete system programs

`SystemTraversal` proves exact materializer commutation from local closure and instantiation
lemmas, covering all system syntax, lexical call scopes, declaration checks, fuel and refusal.
`FrameTraversal` instantiates the rule for a caller-resolved outer frame, moves declaration
extents, constructs all operation images, and reuses canonical memory and historical SSA proofs.

[FrameTraversal examples](../Examples/FrameTraversal/README.md) transform three actual compiler
outputs. Their exported text is exactly the transformed parsed AST, and the independent VM confirms all 28 operation identities and every service total.
A binder-capture control distinguishes resolving a frame before a loop from inserting an
unresolved variable inside it. This closes structured lifting of uniform resolved frames;
general namespace merging, QEC quantum lowering and guarded resource admission remain separate.

### Bounded physical QEC allocation capabilities (2026-09-10)

Physical ancilla lookup now retains the source allocation extent and its physical base.
Preparation and canonical surgery cannot extend a source band into a neighboring live allocation.
Surgery also checks the exact carrier/check/outcome widths. Legacy region-request and unnamed
release nodes are refused rather than emitted as unnamed routes or skipped statements.

`Compile/AllocationExtent.lean` proves checked containment and disjoint-ownership preservation.
`Examples/AllocationExtents` binds actual source text, and
retains a pre-fix, resource-admitted source-ownership counterexample. This is explicit evidence
that a resource certificate alone is insufficient for QEC-to-system correctness.

These are local capability and tested compiler rules, not a universal OCaml refinement theorem.
Encoded preparation quantum semantics, universal QEC/SSA generation and guarded resource
admission remain separate obligations. See the example README and hashed independent VM audit.

### Logical batches and exact extraction bands (2026-09-10)

The same bounded allocation map now handles both physical qubit bands and logical code-block
bands. Logical operands, encoded Y+ preparation and typed factory batches cannot use an empty
or insufficient allocation. Interior logical aliases retain the original allocation's remaining
capacity. T/CCZ destinations must name exactly one/three encoded blocks per draw. Explicit
extraction workspace and syndrome extents must match distinct parents, rounds and check count.

The existing sum normalizer orients constant coefficients before extent comparison; the local
Lean checker proves this normalization sound. `Compile/SystemDeliveryPorts.lean` provides
parametric code-sized batch containment, disjointness and complete coverage. Five actual Steane
T/CCZ fixtures in `Examples/DeliveryPorts` have complete resource certificates, source/port
bindings, explicit workspace-return proofs and independent hashed VM audits. The two-factory
1500 ns schedule attains its source-causal lower bound; factory-work bounds quantify separately
over independently admitted schedules. Resource and port proofs do not assert factory quantum
state correctness or universal compiler QEC/SSA correctness.


### Signed encoder validation and composition (2026-09-10)

`Css_prep.y_plus` now checks the actual synthesized gate list by backwards propagation
of every declared check, logical Y0, and each spectator logical Z. Admission requires
positive I/Z pullbacks on the initial zero state. The validator rejects invalid gate
addresses, coincident CNOT operands, wrong signs and residual X/Y factors, using one
linear-size row at a time. This is executable translation validation, not yet a Lean
refinement theorem for the OCaml arrays or the Gaussian-elimination synthesizer.

`SignedEncoderPrimitives` proves the complete local signed Clifford tables against the
existing matrices. In particular X-control/Z-target conjugates to negative YY under
CNOT; the older extraction-only unsigned rule is preserved in its restricted scope.
`EncoderConjugation` composes local equations with arbitrary spectators, bijective
embeddings and the established chronological product. `SignedEncoderWord` proves all
finite two-wire signed word updates, isometry and eigenstate transport.


### Arbitrary-width backwards encoder certificates (2026-09-10)

The signed word proof now extends beyond two-wire examples. `SignedEncoderTensor` factors
arbitrary spectator Pauli rows in the existing little-endian tensor semantics.
`EncoderWirePlacement` constructs a two-swap placement for any distinct operand addresses.
`SignedEncoderTableau` proves the full signed update for every finite addressed word at
width n+2. No factorial permutation search or expanded quantum matrix enters certificate
checking. Single-wire local gates retain an identity spectator in this representation.

`EncoderZeroState` proves the positive-I/Z acceptance rule against the actual normalized
zero state. `EncoderBackwards.check_sound` connects backwards computation to forward
output eigenstates; normalization is proved independently for every word.
`EncoderCodeContract.check_sound` reads stabilizers, logical Y0 and spectator logical Z
from the code declaration, proves the requested list is nonempty, and assembles all local
quantum obligations.

This closes the arbitrary-width signed-word and backwards-checker soundness layer. It does
not prove OCaml array/synthesis refinement, universal emitted-prefix recognition, every
system primitive adapter, maintenance-channel composition or universal SSA generation.
These exact correspondence boundaries remain necessary for universal QEC-to-system correctness.


### Bounded decoder jobs for positive maintenance (2026-09-11)

An actual compiler defect was reproduced: five two-check maintenance rounds were combined
into a single 2000 ns decoder job reading ten bits. That needs 5 bits/us and cannot be admitted
on a 2 bits/us machine at any start time. `Rules2.maintain_block` now partitions whole rounds
using floor(floor(bandwidth * latency / 1000) / checkCount), retaining symbolic counts, partial
tails, distinct record slices and explicit retirement. Production program and gadget contexts
receive the authored bandwidth. Impossible full-round jobs and integer overflow are refused.

`DecodeBatching` proves capacity sufficiency, necessity/maximality, zero-capacity refusal,
exactly-one batch per source round and record, and equality with emitted arithmetic. No VM
result is used as a proof premise. The VM independently
observes 44500 ns before scheduling and 40500 ns after scheduling, both at five physical qubits.
The latter is an upper bound, not a proof of optimality.

Scope remains explicit: this change covers inserted maintenance, not the separate explicit
source `Decode` lowering, all native quantum leaves, guarded resource admission or universal
compiler correctness. The fixtures originate in the compiler helper plus retirement/scheduler
passes; they are not represented as complete paper QEC compilations.

### Source-linked atomic decoding and a tight scheduling example (2026-09-11)

Explicit source decoding keeps its complete input band as one job. Static known input sizes
are checked against floor(classical bandwidth * decoder latency / 1000); exceeding this cannot
be fixed by moving the start time. Arbitrarily splitting a coupled decode would require an
additional decoder-equivalence contract. Symbolic inputs remain symbolic and retain later
resource obligations.

### Emitted guard selector costs (2026-09-11)

R2 now places a classical-only, empty-target `pauli_frame_update` before each retained guard,
using the entry selector bands. It advances the clock by the machine's existing frame latency
before lowering the body. Thus skipping a guard no longer removes selector-read cost. This uses
the provisional model that classical guard evaluation has the frame-service latency; it does
not introduce another machine parameter. The existing resource checker already charges those
record reads and requires their decoder completion. The strict physical interpreter now admits
only the empty-target identity instance; unsupported nonempty frames remain refused there.

The compiler-exported `GuardedInstrument/guard_read` example has a 500 ns / 2 bits/us selector
service. Independent
VM runs report two qubits with 4500 ns when skipped or 6500 ns when taken. Quantum audit connects
the real guarded interpreter's branch events to those artifacts. General guarded source admission
still needs selector dependency fences, conditional ownership/SSA return contracts and opaque
reservation composition; path certificates are not a substitute for those obligations.

### Source-linked selector dependency floors (2026-09-11)

The independent `ftq_vm.guard_dependencies` audit detects the prior mutation
that fit all capacities while violating selector completion. It also rejects early opaque call
entries, validates selector-service records and caches checks of repeated gadget instances.
This supplies the missing dependency component; it is not yet a combined guarded admission or
automatic optimal-scheduling theorem. Conditional lifetime/SSA returns, service reservations and
source QEC correctness remain required beside it.

### Source-linked guarded resource paths and exact returns

The independent `ftq_vm.guard_paths` command checks dependencies and executes each dynamic path
with the canonical VM, including guards inside loops and nested callees. Each reached occurrence
has a separate decision, lexical scope and absolute offset. Excessive path counts are explicitly
refused. This bounded reference oracle complements the predicate-based proof interface; it is not
the production solution for large paper programs.

Validation: the full VM suite passes 434 tests. Machine mutations cover qubit count, gate and decoder capacity,
classical, routing and ancilla bandwidth. General guarded local-family synthesis with opaque
service envelopes, optimized guarded scheduling, and universal QEC/SSA correctness remain open.

### Dynamic loop and callee choices

The VM's ordinary `expand`/`execute` entry points retain their guard refusal. The reference audit
uses a private decision callback in the same expansion and execution implementation, preserving
all existing primitive, protocol, lifetime, call ownership and service checks. It explores finite
decision prefixes and returns admission only after all completed paths pass. No source nodes or
gadget identities are rewritten. Reports distinguish physical completion from full call reservation
completion and include both physical and reserved qubit peaks. A single path report is not an
opaque contract for all outcomes.

Validation: the full 438-test VM suite passes. Independent physical quantum
execution with an entangled spectator produces four outcomes whose scoped instruction traces
match the dynamic audit paths. Automatic construction of whole-caller resource families from
local branch contracts and opaque service envelopes is still required; this work does not prove
universal QEC lowering/SSA correctness or optimize the compiler's guarded schedules.

### Fixed interfaces for guarded gadgets

The reference VM audit discovers one interface across all paths of each dynamic call before
performing resource admission. It reserves the authored gadget qubit budget minus its whole
borrowed interface as private capacity, including skipped alternatives. Every path is then rerun
through the canonical VM with the same interface. This closes the branch-dependent undercount
where an unused data port or skipped preparation previously disappeared from a call reservation.
The audit is still bounded exhaustive testing, not a scalable proof-synthesis algorithm.

Validation: all 440 VM tests pass. Automatic whole-caller assembly from
these local guarded contracts, optimized guarded scheduling and universal QEC/SSA correctness
remain required. These results do not establish complete paper resource theorems.

### Source-linked R2 guard service and scheduling validation

The compiler retains empty parity groups but omits their statically empty data transfers.

### Capture-safe physical plus preparation (2026-09-11)

An actual R2 defect remained behind the final scope checker: `PrepPlus` introduced `rv_plus`
unconditionally. A QEC parameter with that name could be captured in the physical allocation
base and inherited timestamp. Direct lowering then used `2*j` instead of `base+j`; whole-file
scope admission rejected the resulting shadowing. Source scope validation itself does not make
a subsequent compiler-introduced binder fresh.

R2 now carries source scalar scope through root, gadget, recursive-probe and nested-loop
contexts. The preparation rule selects a binder absent from that scope and its inherited
address/count/clock expressions. This changes neither source names nor the original program.
Other generated binder sites are not automatically certified by this change.

### Maintenance decoder and round binder scope (2026-09-11)

The same capture class affected positive maintenance. In particular, using `rv_maint_decode`
as the original round count made the old generated decoder loop evaluate its first batch as
zero rounds instead of two. An inherited address or clock named `rv_maint_round` could also be
captured by the extraction loop. `maintain_block` now selects both binders outside the source
scope and inherited expressions, using the same fresh-name helper as physical preparation.

The new MaintenanceScope examples parse actual R2 helper output.
The independent VM suite tests the real records and timings, all used capacity axes and the
ideal syndrome instrument on an erroneous input. It deliberately distinguishes an unused
shadow that preserves execution from a capture that changes operands: VM admission does not
replace the compiler's stricter no-shadowing scope policy.

These are compiler-owned maintenance rounds, not permission to batch arbitrary atomic source
decodes. Other generated loop sites and the universal source-linked quantum/SSA compiler
theorem remain work to complete; local decoder coverage is not such a universal theorem.

Validation: the isolated OCaml suite and all 475 VM tests pass.
The strengthened five-test maintenance audit also checks the hand-derived eigenvalues
+1 for XXXX and -1 for ZZZZ and unchanged data density before comparing machine variants.

### Allocation presence and deferred retirement scope (2026-09-11)

R2 now chooses fresh allocation and atomic-decoder presence binders. Retirement
recognizes the zero-or-one allocation shape and binder independence, rather than a
particular generated name. Renamed wrappers therefore retain their allocation through
the final enclosing use. Release binders avoid both caller scope and inherited operands.
Ordinary repeated or captured allocation loops are not treated as optional requests.

Validation: the final isolated OCaml suite and all 478 VM tests pass. VM mutation
controls reject captured payloads, early releases and insufficient preparation bandwidth.

### Repeated magic request scope (2026-09-11)

The generated factory-draw binder now avoids the caller's scalar scope and the actual
output base, count, entry clock and private allocation cursor. A source `rv_m` formerly
became the draw index inside inherited workspace/time expressions. This could allocate
workspace over outputs or start a draw before output preparation completed. The direct
regression also covers nonzero inherited output/workspace bases without whole-file scope.

The independent VM varies counts and factory latencies, tests both T and CCZ outputs,
checks immediate workspace retirement, and rejects capture, missing retirement and
insufficient qubit, factory, gate, decoder, classical, routing or ancilla capacity.
In particular two workspace qubits over 500 ns require 4 qubits/us, even though the
initial three-output preparation only requires 3 qubits/us.

Validation: the complete isolated OCaml regression suite
passes, and all 481 VM tests pass. These checks do not establish factory output-state
semantics or universal QEC compiler correctness. Other generated binders, source-linked
lowering branches and universal SSA assembly remain open; these local results must be
composed through the existing canonical framework rather than assumed for all branches.

### Whole-body wrapper freshness and positive-maintenance scope (2026-09-11)

Sys_scope.mentions_name is a conservative, stack-safe walk over all opcode payloads,
physical/workspace/consumed sites, records, times, call actuals and loop declarations.
R2's common wrapper_binder uses it to select optional-loop names outside the caller
scope and the actual nested body. Positive-maintenance presence wrappers and logical,
frame, distinct-parent and rotation-choice wrappers use this shared path. Data and
encoded-family iteration binders separately avoid their inherited cursors, bounds,
rounds, timestamps and exclusions. The remaining genuine iteration sites are not
claimed fresh or universally correct by this change.

Eleven IdleScope SysProg fixtures come from the real R2 maintenance helper. They
cover five colliding source names, data exclusions, symbolic encoded families and
individual encoded blocks. They are local lowering fixtures, not full QEC source correspondence proofs.

The VM checks exact active data ports and records, zero/nonzero counts, retirement,
and used machine limits. Its two-round mutation control avoids the accidental equality
between a one-round count and patch index 1. A separate audit checks 2*n syndrome bits
per 2000 ns against n bits/us and rejects n-1 bits/us for n=1,2,3. The compiler test
also checks logical frame selection, non-gate metadata and a 100000-node sequence.

Validation: the complete isolated OCaml regression suite passes.
Universal QEC-to-system quantum correctness and universal SSA assembly remain open.
The final independent VM regression run passes all 486 tests (including the added
multi-round bandwidth controls).

### Extraction and surgery iteration scope (2026-09-11)

The remaining fixed-name extraction and surgery iteration binders now use the shared
fresh-name selection. Extraction selects per-operand binders after physical allocation
mapping, so the checked expressions include the actual data/ancilla bases, original
record base, round count, prefix and clock. Surgery protects its resolved resource
bands, inherited clock and both source and mapped physical parent indices.

ExtractionScope provides two complete QEC inputs, machine inputs, authored gadget/program
contracts and actual compiler outputs. In each, the parameter rv_r is both the original
round count and the source syndrome base. Restoring the old loop binder changes actual
record addresses and fails decoder admission. The existing SignedExtraction branch theorem supplies
the full recognized-check outcome instrument relative to the declared source checks.

The independent sparse quantum audit verifies a nontrivial FourTwoTwo syndrome and all
eight Steane projector branches, including signs, probabilities and repeated records.
Its expected states are derived directly from the source X-check rows; deleting one
CNOT changes the instrument. Resource/record tests also cover zero and larger round
counts, retirement and decoder payload-dependent bandwidth on both machines.

Validation: the complete isolated
OCaml regression suite and all 490 VM tests pass. Universal compiler quantum correctness,
universal SSA assembly and composition through the remaining source lowering branches
remain obligations; these concrete source-linked checks do not discharge them globally.

### Symbolic empty guard reads and retained-guard resource certificates

R2 now separates a guard's parity groups from its optional classical transfers.
A symbolic group whose length becomes zero remains in the predicate (empty parity
is false), but its read syscall is wrapped in a fresh zero-or-one loop. Nonempty
groups transfer in parallel at the original selector timestamp. The fixed service
retains the selector clock fence even when every optional transfer is absent.
The existing strict empty-band validation is unchanged.

The independent guard-dependency audit now composes contiguous read-only services
through loops. It checks record multiplicities and requires the body to start after
every selected service finishes. VM regressions cover all eight measurement outcomes,
n=0,1,2, captured names, missing transfers/decoding, an invalid reached empty band,
changed latency, out-of-order service completion and insufficient bandwidth.

At n=2 both groups read c[1], so three occurrences are charged. Integer rate rounding
is per service: splitting uses ceil(1000/latency)+ceil(2000/latency), which is 6 bits/us
at 500 ns and conservatively 3 bits/us at 1500 ns. This can exceed rounding the total
once. That step left static overlapping groups inside one transfer subject to the
duplicate-read rule; the subsequent GuardOverlap work below addresses that case.
Universal OCaml compiler quantum correctness and universal SSA construction remain
open beyond these local source-linked and complete example resource proofs.

Validation: the full isolated OCaml suite and all
494 VM tests pass; the final completion-order mutation passes the focused VM run.

### Overlapping selector groups: strict local transfers and shared timing headers

The remaining static-overlap guard defect is addressed. R2 now merges constant bands
only when a sorted interval check proves that their record identities are disjoint.
Different record namespaces remain distinct; touching intervals are disjoint; an
unknown base or unsafe integer endpoint arithmetic cannot prove disjointness. Other
fixed groups become singleton transfers at the same selector timestamp. The original
predicate groups and repeated record occurrences are unchanged. Symbolic empty groups
continue to use the already-proved optional wrappers. Disjointness scans intervals,
not records; the regression checks 100000 bands carrying 100 million record occurrences.

Rules2.machine_header is now shared by the production compiler and this fixture
exporter. This removes duplicated schedule/hold metadata and the risk of a helper
fixture omitting or mistyping a machine latency. The helper's measurement prefix is
manually constructed; these source-boundary results do not claim a universal theorem
for the OCaml executable or full compilation of an arbitrary source program.
Universal compiler quantum correctness, universal SSA assembly and the remaining
composite source obligations are still open. Static overlapping selectors are no
longer one of those known admission failures.

The final alias review also checks emitted namespaces, not internal tags: CSeam and
CSyn share syndrome; CScratch and CRec share c. Distinct internal origins sharing a
printed namespace are not combined even at disjoint current offsets, because they
can relocate differently later. Both alias pairs and an actual seam/explicit-syndrome
guard have compiler regressions.

Validation: the complete isolated OCaml suite passes after the
last relocation-origin correction. All 498 VM tests pass, and the final regenerated
artifacts pass the focused four-test audit.


## Symbolic loop-frame composition checkpoint (2026-09-11)

The actual R2 regression `loop_frames.ml` lowers changing-width allocation/preparation
loops on two explicit machines. It checks 18 parameter/profile cases for exact
triangular H work, fixed address/time pitch, original allocation identity and last-use
retirement.

Validation: the entire isolated OCaml regression suite
passes. All 509 independent VM tests pass, including five new loop-frame tests.
No production OCaml or VM implementation change was needed in this checkpoint.

Universal boundary remains: source-linked contracts for all lowering branches and
compiler construction of every local frame/SSA obligation are not yet proved. Public
frame relocation is not permission to shift borrowed and private origins uniformly.

### Actual scoped loop histories for every parameter (2026-09-11)

Validation: all 510 independent VM tests pass. Ten additional
parameter/profile cases (n=4,5,8,12,24 on both machines) use explicitly increased
machine limits and program budgets. Exact triangular allocation history, live peak n,
runtime n*(reset+n*gate1q), and ceil(n*1000/reset) ancilla bandwidth agree with hand
calculation; decreasing bandwidth by one rejects every case. No production compiler
or VM implementation change was needed.

### Source-linked executable frames and conditional selectors (2026-09-11)

The audit also found and fixed an actual R2 defect: `CondFrame` put overlapping,
duplicate, empty or symbolic selector bands directly on one frame operation. This
violates canonical record-band admission. The branch now reuses ordinary guard
lowering for these cases; statically positive disjoint selectors keep their existing
compact direct-frame form. The original parity groups remain on the guard, while
the established transfer implementation preserves duplicate traffic across separate
operations and omits only zero-payload transfers. No resource rule was weakened.

Validation: all 516 independent VM tests and the complete isolated OCaml test
suite pass after the compiler change. The new quantum audit checks all basis inputs
and a coherent input for the actual frame words, plus all four measurement outcomes
for each conditional-selector case. It detects the old overlapping direct read form.

### Complete conditional frames and coherent caller composition (2026-09-11)

Validation: all 518 independent VM tests pass. The new non-product eight-qubit audit checks
every branch, preservation of the spectator's reduced matrix, peak eight and rejection
of a seven-qubit capacity. No production compiler or VM implementation changed in this
checkpoint.

### Native frame substitution, nested calls and chronological certificates (2026-09-11)

`Examples/FrameMaterialization` contains two actual QEC compiler exports with a caller
loop and a parameterized callee loop. The caller's `k + 1` is evaluated before binding
the callee's `k`. At `n=3`, the source emits six frames on data `[0,1,1,2,2,2]`, implementing
X on data 0 and 2. The two frame latencies are 700 ns and 250 ns. Machine, gadget and
program specifications are present in every listing. The constant gadget budget is
valid for the tested sizes; this does not add parametric authored-contract syntax.

The compiler still retains a conservative symbolic outer-loop period. Separate,
explicitly marked manual candidates overlap the three disjoint borrowed-wire calls.

The parallel order is `[0,1,2,1,2,2]`. The independent VM audit checks
that interleaving on all basis states and a coherent input, as well as refusal of
overlapping calls on one borrowed wire and of a gadget budget hiding local work.

Validation: all 523 independent VM tests
pass. The isolated OCaml suite passed after the export test was added. No production
compiler or VM implementation changed in this checkpoint.

### Checked native frame charts and complete caller outputs (2026-09-11)

In `Examples/FrameNativeChart` the original measured data, decoder and conditional frame keep their bodies unchanged.
Slow/fast callers have eight/nine live data qubits and one/two unused ancilla namespace
coordinates. The latter affect address offsets, not live allocation. These are larger-caller harnesses around compiler
fragments, not newly claimed full QEC-program exports.

Machine controls reject reduced live-qubit capacity, zero decoders,
insufficient classical bandwidth and delayed decoding. The independent Python audit
checks all four outcomes in both shifted native coordinate systems, including a
counterexample to forgetting the namespace offset.

Validation: all 525 independent VM tests pass. No production compiler or VM implementation changed.

### Caller-capacity-independent local frame checking (2026-09-11)

The actual `sparse_slow.sysprog` and `sparse_fast.sysprog` files declare one billion
unused ancilla identities. Their bodies retain eight/nine live data qubits and the
original 7,500/5,500 ns and 4,500/4,000 ns taken/skipped times.
This is an identity-namespace stress case, not a billion-qubit quantum simulation.

Validation: the independent focused VM audit passes all four tests, including the new namespace
and mixed-axis cases. The final full VM regression run passes all 527 tests.
No production OCaml compiler or VM implementation changed in this checkpoint.

### Automatic mixed physical/frame quantum ordering (2026-09-11)

`Examples/MixedFrameOrdering` contains two hand-calculated SysProg programs with
explicit machine units and program specifications. The actual source body includes
measurement, decoding, conditional Y, a two-qubit route, a two-iteration H loop, CNOT
and Z.

The independent audit compares source order, actual chronological order and a manual
two-outcome result on all 16 basis inputs and an entangled complex input. Moving the
conditional Y before its measurement writer gives a detected quantum discrepancy.
Active machine controls independently lower qubit/gate/decoder capacity and classical
or routing bandwidth, increase every active instruction/service latency, and remove
the required route or decoder. Ancilla/factory service parameters are explicit but
unused by these workloads. The separate existing tests cover those service families.

Validation: the full VM regression passes 530 tests;
the final focused three-test audit also passes after text normalization and the last
gate-count/frame-latency controls. The Lean reader requires the compiler's double-space
field separators; fixtures now use that canonical format. Production compiler and
VM implementations are unchanged in this checkpoint.

## Local mixed ordering and paper input review (2026-09-12)

The actual sparse files declare one billion
inactive ancilla identities and four live data qubits. The five focused VM tests pass, including an
entangled shifted input and a detected wrong-offset result.

The user has redirected further work to the three paper programs, starting from their
QEC and machine inputs. The legacy paper
snapshots are not the correct architecture implementations: they retain surface d=3
and provisional machines. In particular, the Cain–Xu time-efficient point leaves
concrete code blocks unspecified, and its logical parallelism/five factory blocks
cannot be copied as physical service slots. Direct QEC text compilation, the required
heterogeneous protocols, complete gadget contracts and paper resource proofs remain
the active work. The stopped old QPPM regeneration produced no accepted paper output.

## 2026-09-12: direct QEC text and actual paper-distance component audit

Added compiler/bin/qec_sys.ml and strict Qec_text_input: supplied code declarations,
parameters, bounded program/gadget signatures, extraction/readout/decoding, loops,
and calls enter R2 directly without QPPM/R1 or code substitution. The accepted text
fragment is explicitly limited; unsupported merged/heterogeneous/ownership/guard
forms and legacy summaries are errors. Machine inputs and named program/all-emitted-
gadget contracts are mandatory, even after scheduler expansion fallback. Refusal
preserves existing output; concurrent source/target changes are checked before replacement.

Generated and directly compiled one/two-round components using Gidney25 d25,
GE2021 d27, and CainXu26 cultivation surface d7. Machines distinguish paper capacities
from explicitly assumed primitive timings/bandwidths. Independent VM matches hand
bounds: d25 626 qubits / 1261000 or 2512000 ns; d27 730 / 2144000 or 4276000 ns;
d7 50 / 96400000 or 191800000 ns. Ancillas are released; all files have machine,
gadget and program specifications. These are components, not whole algorithms,
factories, heterogeneous architectures, or achieved paper cycle times.

Sensitivity tests independently reduce all six used capacities and lengthen all six
used primitive latencies. CLI controls reject damaged code, missing units, missing
program/helper contracts and unsupported text without replacing output. Existing
stabilizer regression checks passed 128 pullbacks, 1868 preserved observables and
392 rejected circuit mutations; scalar-scope controls include 100000 calls.

Concrete remaining limits: OCaml resource_schedule's 4096-node expansion fallback
retains sequential d25/d27 schedules. Lean successfully round-trips the 10422-line
d25 SysProg but its source-completion prerequisite at fixed fuel 4096 is false;
certificate construction stops, and no resource theorem is claimed. See
FormalRV/Audit/Resource/PaperInputs/components/{README.md,LEAN_PROBE.json}.
Full paper resource certificates remain 0/3. The next local proof task is long
helper admission/composition; the next compiler tasks include complete canonical
QEC text reconstruction, heterogeneous code/protocol lowering and local scheduling.

## 2026-09-12: local scheduling and explicit two-sided resource claims

The direct QEC CLI now requires program qubits_min/runtime_min alongside the upper
qubits/runtime fields, with explicit units. QParamSpecSys reads the same named
clauses. The independent VM checks causal/work evidence and refuses unsupported minima.

Resource_schedule now uses a ready queue, a service-event sweep, cached local call
summaries, and a 200000-node local safety bound. Generated extraction helpers are
scheduled under both machine supply and their own authored service reservations;
callers retain opaque exclusion/reservation and use the resulting helper spans.
The 100000-instruction causal-chain regression and 26 scheduler cases pass.

VM testing exposed and fixed route-bundle invalidation across otherwise independent
quantum streams, including after source release. The d3 compiled parallel schedule
now passes the VM at 16725 ns / 17 physical qubits.
The focused CLI/VM suite
passes 17 tests; a negative route mutation is rejected independently.

The d25 fast component uses the baseline code/machine with larger gadget reservations.
VM result: 212175 ns / 1133 peak qubits, compared with 1261000 ns / 626 before; routing
work lower 189000 ns. These remain engineering-assumption component results.
The fixed 4096 Lean traversal limit is replaced by source-derived cached numeral fuel,
with all original kernel admission equations retained. A full d25 proof attempt was
stopped after 756 seconds near 8 GB working memory without producing a certificate.
Large local proof construction and automatic caller composition remain unresolved;
the faster VM result is not a Lean theorem. Full paper resource proofs remain 0/3,
and universal QEC/SSA correctness is not claimed by these resource certificates.

Further profiling closed source loading: SharedSource reflects the identical parsed
tree into bounded transparent constants. Definitional-equality tests for long d7
helpers and parametric nested calls/loops pass with no axioms. The d25 fast listing
loads with a Lean memory limit of 3000 MB; the canonical resource command now uses
this reader. The full proof still
fails earlier than physical admission: isolated SourceCompletion.check exceeds the
kernel memory limit even with cached literal timing/budget tables linked to the text.
No large certificate is accepted. Mixed opaque calls plus primitive routing retain
their input order until route-protocol summaries are available; resource summaries
alone do not authorize guessing private route state.
