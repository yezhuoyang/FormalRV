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
structured checker. `MagicUse.ResourceCertificate` pairs the existing resource certificate with
typed delivery/use provenance on exactly its operations; it introduces no second resource ledger.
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

`MachineRates.lean` proves the arithmetic behind the existing reservation without replacing
its interpreter. For positive duration `d`, `ratePerUs units d ≤ capacity` holds exactly when
`units * 1000 ≤ capacity * d`. The equivalent rational ratio retains the unrounded work/time
requirement. The actual reserved rate covers all declared work and over-reserves by less than
one unit/µs; more traffic cannot lower the requirement, and a longer window cannot increase it.
These seven clean kernel rules justify rounding declared traffic, not inventing omitted work.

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
  same primitive gate pattern. `MagicUse` now checks typed producer/use provenance, and the
  QEC preparation witness supplies a code/port binding. A source-authorized complete injection
  recognizer and its channel proof are still required; ordinary allocation cannot mint a token.
- `syndrome` records require decoding; `c` records are directly readable after production.
  The circuit bridge must justify that classification for encoded logical readout.

The legacy `System.Compile.opHold` cycle scheduler and `QParamSpecSys.opHoldNsAt` are different
models. In particular the former has a positive release hold while the actual nanosecond
model uses an instantaneous ownership event. Existing theorems about the former are not
timing-equivalence theorems for R2 output.

## Reproducible checks

Run `scripts/drivers/CheckSystemResources.ps1` with the documented OCaml switch and Lean on PATH.
It runs the OCaml regressions, regenerates the small actual R2 system fixture into scratch,
requires exact agreement with the certified file, builds the strict Lean modules, and directly
checks `Examples/CompilerExport/SystemResourceCertificate.lean` so the external file is reread.

The fixture's artificial machine has a two-tile factory workspace, with nine physical
qubits per tile. It checks all eight surface-d3 syndrome rows, decodes them, requests one
magic state and discards it. Its Lean-certified peak is 36 qubits: 9 persistent data,
9 output, and 18 factory workspace. Every temporary qubit is explicitly returned. The
machine and footprint are test assumptions, not either paper profile above.

The first lifetime/protocol `CheckSystemResources.ps1` run passed: OCaml regressions and fixture equality,
the targeted Lake build (2,039 dependency jobs), and the direct actual-file certificate.
That milestone's six Lean certificate/test modules contain 60 passing `#verify_clean` gates,
with no `sorry`, custom axioms, or `native_decide` in the new proofs.
The file certificate also binds its data/ancilla/classical register declarations, timing
header, and fully supplied parameter witness. Its inferred reservations are 36 physical
qubits, one factory, one gate-control slot, one decoder, 471 bits/µs and 385 routed qubits/µs.
The latter two are consequences of the fixture's intentionally tiny test latencies.

All 24 existing positive example system bodies separately passed the repaired executable-text
roundtrip check. That check excludes machine/spec/resource annotations. Existing large corpus
outputs were not regenerated for this increment; these readback checks are not a claim that
the old files are byte-identical to the changed R2 lowerer. The new fixture is regenerated
and compared in the repeatable check above.

The broader legacy `SystemDemos/Proof.lean` run passed its nine readbacks but exposed three
stale syntax-size pins after concurrent artifact regeneration. They were updated to the
actual parsed node counts (1,302, 1,302, 466) and rechecked using `Parser.parseFile` against
unchanged source fingerprints. The full reflected legacy module was not rerun after these
count-only repairs; the strict certificate suite above is a separate, completed gate.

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
stabilizers equal the interpreted source declaration. Its 60-operation prefix is taken from
the same parsed artifact that has the complete 65-operation resource certificate. The
remaining operations decode the syndrome, request a magic state, and return factory/output
storage. The check script regenerates and compares both the source declaration and system
instructions before checking their certificates.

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

The later retained-carrier surgery and consumer certificates below cover the recognized
actual single-parent region. Remaining quantum work includes full-round CSS composition,
multiple-parent layouts, complete injection and raw system execution. The same trace model
still needs scalable call/branch summaries, applications of loop invariants to the paper
programs, source-authorized magic consumption and classical-storage capacity/lifetime rules.

The extended `CheckSystemResources.ps1` passed after these additions: all OCaml tests,
byte-identical source and system regeneration, the targeted builds, and fresh direct Lean
resource and extraction checks. The extraction modules add 24 clean proof gates (eight
generic rules and sixteen actual-artifact facts/controls), bringing this strict suite to
84. Controls reject a reversed CNOT, wrong measurement basis, one dropped CNOT, missing
reset/H/return/decode, raw-classical retyping, and an unrecognized suffix. No new proof uses
`sorry`, a custom axiom, or `native_decide`. The complete run is recorded in
`compiler/_scratch/system-resource-extraction-final.log`.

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

`Composition.lean` proves exact chunk composition for the existing lifetime/protocol runs,
indexed loop invariants, and bounds for every successful instruction prefix. Its symbolic
example proves that any positive number of allocate/release iterations needs a peak of one
qubit, with zero for an empty loop. These theorems quantify over the trip count rather than
enumerating it. They do not merge service peaks without an overlap argument.

The new actual full-compiler fixture, `checked_structured.sysprog`, keeps one call site
inside two nested loops. Its four extraction calls use ancilla/syndrome bases 0, 8, 16 and
24, with an outer lower bound of two. The certificate checks 243 executed instructions,
including both decodes. Its physical peak is ten qubits and every temporary qubit is
returned. Removing the returns raises the computed peak to 41 and is rejected. Erasing
the printed syndrome base also fails protocol checking. The machine latencies remain
artificial test assumptions; this is not either paper profile.

Closure checks now cover workspace and all site upper endpoints on both sides of the
export boundary. The old free-variable walk missed these resource-bearing positions.
Controls require undeclared names there to be refused and fully declared values to work.

The complete updated `CheckSystemResources.ps1` passed, including the broad OCaml suite,
fresh equality for both system fixtures and the code declaration, targeted Lean builds,
and direct checks of all three actual-artifact certificates. This increment adds 60 clean
proof gates, bringing the strict suite to 144. The structured fixture's last service
completion is proved to be 1,673 ns. Its inferred test-machine reservations are ten qubits,
zero factories, one gate-control slot, one decoder, 942 bits/µs and 385 routed qubits/µs.
Validation is recorded in `compiler/_scratch/system-structured-final.log`.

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

The actual 65-operation fixture now explicitly assumes one internal gate slot, one decoder,
two bits/µs and three routed qubits/µs throughout its nineteen-nanosecond factory request.
The kernel checks those nonzero loads at request time, rejects a contract requiring two
decoders on this one-decoder machine, and rejects a twenty-nanosecond minimum latency.
Its global qubit and service requirements stay unchanged because its earlier extraction
and decode already attain the same or larger service peaks. These are artificial test costs.

`FactoryServicesTests.lean` adds 37 kernel controls. For example, two concurrent factories
reserving three internal gates each, overlapping one ordinary gate, require seven gate
slots. They also require two factory slots, four decoders, ten bits/µs and fourteen routed
qubits/µs under the test contract. A printed one-bit read over ten nanoseconds adds one
hundred bits/µs to the five internal bits/µs: 105 accepts and 104 fails. Adjacent requests
reuse one factory slot, but reusing their workspace still requires its explicit release.
These controls use the complete existing admission function, including ownership and
protocol checks; exact provision checks detect double-counting as well as missing demand.

The complete `CheckSystemResources.ps1` run passed with these changes: broad OCaml tests,
exact regeneration of both system fixtures and their source code declaration, targeted
Lean builds, and direct checks of all three actual-artifact certificates. This increment
adds 53 clean kernel proof gates, bringing this strict suite to 197. No new proof uses
`sorry`, a custom axiom, or `native_decide`. The run is recorded in
`compiler/_scratch/system-factory-final.log`. The final reset/readout clarification changes
documentation only; it does not alter the operation costs validated by that run.

## Actual lattice-surgery instructions and signed check instruments

`checked_surgery.sysprog` is generated by the real `Rules1.compile` then `Rules2.compile`
from a Steane logical-Y measurement. `SurgerySource.lean` exports both actual source/target
ASTs and the same code declaration. The fixture contains three connection/bare-check pairs,
three complete parent extraction rounds, both decoders, a recorded Z split, and explicit
returns. It retains its loop and `surfaceRound` call syntax; the existing finite materializer
produces 197 operations for both the resource certificate and independent circuit recognizer.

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
| `SurgerySystemCertificate` | The complete actual Steane trace passes the recognizer. Every merge and parent check has its corresponding ideal instrument. Wrong phase, controlled axis/direction, missing decoders, wrong rounds and missing split record fail; the paired resource checker rejects missing routes and releases. |

The source's logical Y is `−Y₀Y₁Y₂`, so its controlled Z phase is essential. The recognizer
uses the system gate table (`Z` is gate1q 3; gate1q 4 is `Sdg`) and accepts redundant target
Pauli annotations only when they agree with the controlled gate. It never treats those
annotations as permission to change the gate axis or erase an unknown operation.

The existing strict resource rules certify a peak of fifteen physical qubits for this fixture:
seven persistent data qubits, seven surgery/check ancillas held through split, and one live
parent-check ancilla at a time. All temporary qubits are returned; the conservative declared
ancilla address bound is twenty-five, which is different from simultaneous occupancy. Under
the fixture's artificial nanosecond timing table, the inferred supply is fifteen qubits,
zero factories, one gate-control slot, one decoder, 1,059 bits/µs and 385 routed qubits/µs.
These values are compiler/proof test inputs and consequences, not either RSA architecture.

This is not yet a full physical system-program channel theorem. The word interpretation
needs a proved correspondence to the physical gate address convention. The subsequent
composition increment below supplies the tensor-coordinate adapter and retains the carrier
through the complete canonical surgery instrument. Discarding a measured check in the reduced
quantum description does not release its physical lease; that remains an explicit resource
operation. Routing, reset, readout, decoder correction and physical noise contracts remain
implementation obligations. Concurrent parent blocks and arbitrary nested user-gadget frames
also remain outside this checked single-parent layout.

The fixture ends at the logical measurement. It has no emitted output consumer or exported
source-result map. Its derived selector `[c[4], c[5]]` satisfies the source's final-pair convention,
but this does not prove that the compiler binds source `c[0]` to that pair. A consumer/output-map
certificate is still required. Generic resource admission alone does not enforce the exact
logical outcome decoder or pair: these are additional source-linked obligations, not facts
to infer from aggregate resource success.

The complete `CheckSystemResources.ps1` run passed: the broad OCaml suite, exact byte
regeneration of all three system fixtures and both source exports, targeted Lean builds,
and direct readbacks of all five actual-artifact certificate files. This increment adds
67 clean kernel proof gates, bringing the strict resource/physical-check suite to 264.
No new proof uses `sorry`, a custom axiom, or `native_decide`. The complete run is recorded
in `compiler/_scratch/system-resource-surgery.log`.

The subsequent large-corpus run exposed a performance regression in repeatedly joining the
same symbolic reservation floor with the allocation cursor. R2 now records that the cursor
already satisfies an applied floor and caches the explicit endpoints it has reserved. Only
a new floor invalidates that fact; advancing the cursor preserves it. Loop subcontexts reset
the cursor, floor and cache together. This retains the existing conservative, monotone record
bound syntax instead of inserting new subtraction expressions into loop bounds. Six more
controls bring the reservation tests to twenty-seven: 200 repeated symbolic allocations keep
constant cursor-tree size, advance by exactly one per allocation, and preserve freshness;
new floors and exponential loop bounds are covered too.

The final correction passed the full OCaml suite again, recorded in
`compiler/_build_resource_review/r2_record_invariant_runtest.log`. All five generated artifacts
remain byte-identical to the files checked by the full Lean run; those proof results still
apply. The new frozen source hash and independent corpus-check status are recorded in
`compiler/_scratch/resource-review/R2_FREEZE.json`.

The independent large-corpus regeneration also completed on this final snapshot: nineteen
system artifacts changed, twenty-nine QEC/system artifacts were unchanged, and there were
zero unexpected refusals with five negative controls retained. The final comparison found
forty-eight unchanged artifacts, zero drift and zero unexpected refusals. All twenty-four
current system files passed direct Lean readback, and all eight resource-control gates passed.
The logs are `compiler/_scratch/final-r2-compact-system-check.log`,
`final-r2-nonshor-roundtrip.log`, `final-r2-shor-roundtrip.log` and
`final-r2-resource-controls.log` in the same scratch directory. These establish artifact
agreement, syntax readback and the named controls, not quantum correctness or resource
admission for every large program. Later consumer-test additions do not change `lib` or `bin`;
the historical source manifest predates that additional test and fixture.
The final `SystemDemos/Proof.lean` run also passed all nine round trips and representation
assertions with `--tstack=131072`; its log is `compiler/_scratch/final-r2-system-demos-stack.log`.

## Retaining the surgery carrier and checking a real consumer

`SystemSurgeryTensor` proves the missing coordinate conversion explicitly. In the existing
little-endian Pauli interpreter, appending a Pauli places it at the highest wire index.
The equivalence maps `(data, carrier)` to `data + 2^n * carrier`; it preserves all four signed
phases and simultaneously reindexes input states and operators. It does not insert a physical
SWAP or equate two incompatible tensor orders by assumption.

`SystemSurgeryTransport` carries the existing full check instrument through that equivalence.
`SystemSurgeryLift` proves that every accepted parent atom and its chronological product
extends by identity on the retained carrier. `SystemSurgeryRun` composes those same instruments:
prepare the carrier once, forget the earlier seam-pair results in their actual scopes,
retain the final pair's XOR, perform the actual parent checks, then read and discard the split
result. Its independently read plan accounts for every check in the recognized quantum spine.
The generic composition has ten clean kernel gates; the coordinate, transport and lifting
modules add twenty-one. This is an ideal retained-word interpretation, conditional on the
physical primitive/reset/readout/routing contracts already identified above.

`SurgeryRunCertificate` ties this composition to the actual 197-operation fixture. Its
fourteen clean kernel gates align all three seam pairs and eighteen parent checks with the
exported code, then reuse `SignedPauliMatrix.checked_code_measurement`. On a state stabilized
by that code, the entire retained-word run equals the signed logical-Y projector branch,
including its unnormalized branch weight and state disturbance. Comparisons of finite
Pauli strings establish the alignment; no exponential matrix equality is decided by a test.

`checked_consumer.sysprog` adds an actual source conditional frame to the Steane fixture.
The real source measures logical Y into `c[0]`, then applies logical X conditioned on that
same source record. The exported QEC frame reads its final pair `c[4,6)`; the actual system
frame reads one two-bit band. That grouping matters: one XOR of two bits must not be confused
with a conjunction of two separately selected one-bit parities. The new native test rejects
eight mutations, including this grouping error, the wrong record pair or Pauli support,
missing decoding and a consumer that begins before decoding finishes.

The entire 198-operation consumer trace passes the existing strict resource rules. Under
the same artificial timings, its outcome decoder finishes at 1,374 ns, its frame begins at
1,385 ns, and the final six ancillas are explicitly returned at 1,408 ns. The carrier is
returned before the frame. Its peak remains fifteen qubits and its final live set is the
seven data qubits. The ten-gate `SurgeryConsumerResourceCertificate` also checks, on the exact
incoming protocol state, that both actual frame inputs have completed decoding. This is an
additional logical-readout obligation because generic raw `c` readiness alone permits reads
after measurement without requiring a decoder.

`SystemConsumer` reuses `ValidatedAdaptive` to tie the original measurement destination and
guard to the actual QEC selector. It reads the unique actual system frame, reconstructs its
Pauli word from its physical site annotations, and compares that word with the declared logical
representative. Removing exactly that frame leaves every other instruction for the existing
surgery recognizer; only checked quantum-neutral operations may follow it. Acceptance also
requires prior operations, including split, to finish before the frame starts. Its two generic
gates and the actual consumer certificate's twenty-six gates pass, including all eight mutation
refusals. This bounded adapter supports one addressed frame with a positive Pauli representative;
it refuses other shapes instead of silently dropping signed phases or selector groups.

The eleven-gate `SurgeryConsumerRunCertificate` compares the actual consumer's retained plan
with the already-proved surgery plan, avoiding a second quantum proof. It reads the frame
operator from actual annotations and reuses `ValidatedAdaptive.sourceBranch_sameRecord`.
Every public outcome branch agrees with the source measurement and conditional frame,
including the source-named record and full data density matrix, on the declared code space.
The observation renames the checked final-pair XOR to the source destination; it is not an
execution theorem for a raw system record store or a proof of a physical decoder's correction.
The same backend and virtual-frame interpretation contracts remain explicit.

The expanded `CheckSystemResources.ps1` run passed in full: the broad OCaml suite, exact byte
regeneration of four system fixtures and three source/code exports, targeted Lean builds, and
direct readbacks of all nine actual-artifact certificate files. All 101 new proof gates appear
as accepted in `compiler/_scratch/system-resource-consumer.log`; the strict suite now has 365.
No new proof uses `sorry`, a custom axiom, or `native_decide`. The final R2 source and all earlier
certified fixture bytes remain unchanged. The report and scratch handoff were updated after the
run; these documentation changes do not affect its checked artifacts.

## Persistent physical pool and primitive CNOT correspondence

`PoolEmbedding` extends any incoming finite placement while keeping all retained names in
their slots. `PoolRealization` applies that construction to the existing checked lifetime
transitions. Its `Realizes` witness threads one intermediate placement through every step;
append and split rules preserve that same boundary placement. Opened workspace cannot alias
a surviving output port, and only an explicit return removes a name. Release followed by a
later allocation may reuse a slot without pretending that its old quantum state was reset.

The pool theorem proves both directions: for canonical initial ownership, a persistent
homogeneous placement exists exactly when the capacity meets the same ledger's peak.
`SystemPoolCertificate` derives exact requirements of 36 slots for the extraction/factory
fixture, 10 for the structured fixture, and 15 for surgery with its consumer. Pools of 35,
9 and 14 respectively are impossible. The existing parametric allocation/release loop has
a persistent one-slot realization for every positive iteration count; an empty loop needs
zero slots. No loop unrolling or second occupancy calculation proves these facts.

`SystemPrimitive` connects both CNOT directions to the repository's existing Boolean
`Gate.applyNat` matrix. It cancels the common proved rotation phase, transports both indices
through the explicit high-bit equivalence, and obtains the exact controlled-X or reversed
Z-check primitive. The theorem requires distinct, in-range control and target wires.
The Boolean gate type has no CZ or CY constructor, so their phase-aware correspondence
is supplied by `SystemPhasePrimitive` and `SystemCheckPhase` below. Pool cardinality does not
supply geometric packing, reset, readout, routing or factory implementation proofs.

`SystemCheckPrimitive` reads both physical operands of every retained CNOT into that existing
gate type. It checks their bounds, distinctness and separation from the fresh check ancilla.
Successful reading by this adapter and the existing Pauli-word reader proves equality of the
complete chronological gate matrix and check instrument. The actual parent certificate applies
these seven generic rules to all eighteen parent checks and seventy-two CNOTs in the surgery
fixture. Its seventeen clean gates also align each check with the source stabilizer selected
by its actual record position, retaining identity on the carrier, and reject ten malformed
address or unsupported-gate cases. The full branch includes its probability weight and state
disturbance. Reset/H preparation, ideal readout, disposal and physical routing remain contracts;
merged CZ, CY and phase atoms are explicitly outside this CNOT adapter.

The subsequent magic-preparation audit found two production defects. Encoded-Y preparation
emitted encoder CNOTs without named routes, and both its growth extraction and logical-data
re-encoding advanced the clock by measurement time alone. R2 now routes every encoder CNOT
before starting it and charges all extraction clocks, completion bounds and release endpoints
using the existing machine interpretation: `max(1, rounds) * (4*gate2q + measure + reset)`.
The symbolic expression uses only natural subtraction by the constant one, preserving the
existing conservative loop-bound calculation. Decoder latency is charged separately.

The new `y_encoder_routing` controls cover four code configurations, concrete preparation and
re-encoding schedules, symbolic and zero-round durations, calls, loops, record freshness,
decoder readiness and releases. The full isolated OCaml suite passes, and all four certified
system fixtures plus their three source/code exports remain byte-identical. This repairs the
generated schedule; opaque `IdleExtract` still needs an implementation contract and remains
refused by strict physical resource admission. It does not acquire free extraction ancillas
or an implicit typed magic-state consumption proof from this timing repair.

Regenerating the full corpus changed fifteen system files and left thirty-three QEC/system
artifacts unchanged. The final read-only comparison found forty-eight unchanged artifacts,
zero drift, zero unexpected refusals and five negative controls. Source and artifact SHA-256
manifests stayed fixed across the audit. All twenty-four positive system files passed direct
Lean round trips. `SystemDemos/Proof` passed its nine round trips and representation assertions
after updating three factual syntax-size pins, and `ResourceControls` passed all eight gates.
The corresponding logs start with `pool-encoder-` in `compiler/_scratch`. These are corpus
generation and readback results, not strict admission or quantum proofs for every large example.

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

`SystemCheckPhase` reads both actual operands and the actual phase wire, with the existing
placement checks. Its six generic rules and the shared list lemma identify the chronological
matrix product with the same `wordUnitary` and `checkBranch` used by the surgery proof. It
introduces no second check-channel or whole-run interpreter. The earlier Boolean adapter is
retained as an independent CNOT comparison, not a competing resource or measurement model.

The twenty-two-gate `SurgeryPhasePrimitiveCertificate` covers all twenty-four checks in the
actual surgery artifact: seventy-eight CNOTs, nine CYs and three check-Z sign corrections.
The generic dictionary also supports CZ; this fixture does not contain one. Merged and parent
instruments agree with their actual source observables in the retained-carrier coordinates,
and the parent matrices explicitly agree with the earlier Boolean CNOT proof. Removing or
doubling the required sign, or replacing positive CY by controlled negative Y, can still be
syntactically meaningful but fails the source-observable comparison. Malformed addresses,
misplaced signs and unsupported primitive codes are refused as well.

This closes the addressed primitive-matrix boundary for these recognized check words under
the declared virtual gate dictionary. Physical reset/H preparation, readout, disposal, routing,
decoder correction and factory implementation remain contracts. The complete raw system
record store and physical execution semantics are still open; no noisy fault-tolerance or
universal OCaml compiler theorem follows from this result alone.

The expanded `CheckSystemResources.ps1` run passed in full. Its log,
`compiler/_scratch/system-resource-pool-primitive.log`, contains all 102 new clean proof gates;
the strict suite now has 467. The run includes the broad isolated OCaml tests, exact byte
regeneration of four system fixtures and three code/source exports, targeted Lean builds and
all twelve actual-certificate file checks. A final formatting-only edit to the phase certificate
was directly rechecked and published, with all twenty-two gates accepted and no warnings.
`POOL_PRIMITIVE_VALIDATION.json` and `POOL_PRIMITIVE_GATES.json` in the resource-review scratch
directory record the evidence and final source hashes. A fresh independent read-only review
found no defect in the phase/address/source correspondence within the stated scope.

## Header-derived timing and source-bound magic provenance

`HeaderTiming` reads all eight required `#holds` values without defaults. Its inverse theorem
proves that it recovers exactly the table admitted by the existing `timingMatchesHeader`
predicate, including the independent frame-update latency. Missing or duplicate required
fields fail. The wrapper's soundness and completeness rules preserve the exact result of
`StructuredResources.certifyFile`; capacities and factory contracts remain explicit inputs.
Four actual artifact headers recover their existing timing tables, and the consumer artifact
is admitted through the wrapper with its original fifteen-qubit peak. These twenty clean
gates use the existing raw hold-number convention; cycle-to-nanosecond validation and the
legacy machine-block conversion remain separate obligations.

`MagicUse` adds typed provenance, not ownership or occupancy accounting. A token records the
actual request's global operation index, species, complete ordered output port, and completion
time. Only an indexed magic request mints it. A use must start after that completion, reserve
the exact port, and consume that producer only once. Allocation, replacement, workspace use
or release cannot overlap a reserved port. Earlier quantum use invalidates an unreserved
token. A final audit accounts for every supplied claim and rejects ignored, duplicate or
out-of-range claims. Chunk composition preserves the global cursor and checks each operation
against the original indexed trace. The module has twenty-two generic clean proof gates and
thirty-six mutation/boundary controls; a joint CCZ delivery is one token, while a CCZ consumer
is refused until an appropriate source consumer proof exists.

The standalone checker sees named footprints. It does not infer hidden effects of opaque
aggregates or legacy `consumes`. The paired `MagicUse.ResourceCertificate` uses the same exact
`VerifiedResources` certificate, whose support check rejects those cases. Raw use claims
establish provenance only: a separate source/instrument recognizer must authorize each actual
injection interval. Factory fidelity, encoding and the logical action of an injection do not
follow from accepting a claim.

`SystemMagicPreparation` binds a scoped QEC allocation/preparation pair to an adjacent system
allocation/request pair. It checks the explicit code, logical extent, single delivery count,
species, physical width and full ordered distinct ancilla port. It does not guess a code
from a width. Its nine generic rules include exact source/system boundaries and indexed
operations. `SystemMagicProvenance` supplies four further rules connecting this witness to
the existing token minting operation and the original certificate's factory check.

The test exporter serializes the very QEC nodes passed to the current R2 builders and the
code used by them. It derives and checks the operation boundary against the actual prefix.
The thirty-four-gate preparation certificate binds that export to operations 61 and 62 of
the existing sixty-five-operation extraction/factory artifact. The logical band [0,1) maps
to physical output ancillas 8 through 16, independently of the eighteen workspace ancillas
17 through 34. Both releases at time 443 remain distinct operations in the exact suffix.
The ten-gate use certificate derives its token directly from this source witness: the
workspace return preserves the available token, and the output return retires it. Its
paired resource object is definitionally the original thirty-six-qubit certificate.
This actual fixture discards its output and supplies no injection claim.

Exporter association is still a trusted test-harness boundary. These results are scoped
QEC-to-system delivery/disposal validation, not a theorem about every `Rules2.compile` call
or arbitrary edited QEC text. Independent read-only audits found no defect within these
stated scopes, including exact claim coverage, stale-token refusal and shared-trace binding.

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

The thirteen kernel controls in `ScheduleOrderControls` establish why those qualifications
matter. Disjoint gates at different times pass in chronological order and fail when inverted,
despite the earlier gate's operand remaining ready. At the same timestamp, releasing A and
then allocating B records peak one; allocating B first records peak two. The final complete
live leases and clock agree. Two complete independent one-qubit scopes fail when concatenated
and succeed when interleaved chronologically. The latter preserves each operation occurrence
and each scope's internal order, as checked by explicit projections.

These are fixed lifetime rules and concrete counterexamples, not an admission theorem for
the multi-parent compiler artifact. The indexed wrapper described below now retains the
original materialization, exact multiplicity, named dependencies and the existing resource
certificate on its ordered operations. Actual addressed quantum equivalence remains separate.
Independent read-only review found no defect in the frame premises or these controls.

Validation of that timing/magic/frame increment is complete: all 152 new clean gates and all 638 gates in the
explicit-target inventory are confirmed, with none missing. The isolated OCaml suite and
eight freshly generated artifact/export byte comparisons pass. The base runner stopped
once because an overlapping build briefly removed `QParamSys/FromSys.olean`; after that
build completed, the affected certificate and all six remaining checks passed sequentially.
The two scheduling modules also passed their supplementary targeted build. The final runner
adds those two targets to the saved base script; it was not rerun as one uninterrupted final
invocation. All involved processes have terminated. No new-module warnings or disallowed
proof placeholders were found, and the recorded source, proof-target and artifact hashes
remain stable.

`MAGIC_TIMING_VALIDATION.json`, the three gate inventories and source/artifact manifests in
`compiler/_scratch/resource-review` record the evidence, including that build-order recovery.
The current task changed the test fixture exporter but made no new production R2 edit in this
increment. A concurrent frontend `prog.ml` bound repair was included in the source snapshot
before these checks and passed the broad OCaml suite. These completed checks do not close
the outstanding whole-compiler and physical implementation obligations described above.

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

Twenty-two kernel controls exercise the wrapper. Two independent complete allocation scopes
are admitted with peak two after interleaving. Same-qubit H/Z reversal is refused even though
the reversed trace is resource-feasible; decode/consumer read-read reversal is refused; and
the spanning-route counterexample is refused by the global protocol despite passing named
projections and lifetimes. These complement the indexed reader's duplicate, missing,
out-of-range, identical-operation and equal-time controls.

`compiler/test/system_injection.ml` now calls public `Ppmc.rot_to_ppm` for a positive exponent-3
rotation about Z(data0), then the full current `Rules1.compile` and `Rules2.compile` on Steane.
It exports the exact input descriptor, generated QPPM, QEC and code alongside
`checked_injection.sysprog`. This tests that public gadget path; it does not assert a
general `Prog.compile` theorem or prove the exporter faithful. The small nanosecond timings
and two-code-block factory workspace are explicit artificial test assumptions.

The fixture retains all four nondestructive surgeries, the guarded Y correction and all four
opaque `IdleExtract` occurrences. Its traversal observes 1,144 contextual operation
occurrences, of which 552 precede the Guard. That observation is not a single execution trace:
guarded operations remain conditional. Even the pre-Guard segment contains `IdleExtract`.
The initial joint Z(data0)Z(T) surgery spans contextual occurrences [3,357), and the singleton
X(T) surgery [357,551). Their connection checks retain distinct data and magic addresses;
mutation controls reject collapsing those addresses or deleting the T-Z contribution.
Those controls compare controlled-word signatures, order, addresses and output records;
they do not independently prove every preparation, phase, decoder or guarded branch map.

The actual first parent traversal ends with occurrence 200 at time 1,410, followed by
occurrence 201 at time 375. Both extraction streams were emitted to run in parallel, but the
existing OCaml diagnostics accept their nonchronological traversal. The indexed wrapper
addresses a gap that the legacy schedule diagnostic misses because it skips calls. It
provides the resource proof interface for a legal interleaving; it has not yet certified
this complete guarded artifact or established its quantum equivalence.

The T delivery uses ancillas 0 through 6 and distinct factory workspace 7 through 20.
The existing lifetime interpreter on its actual three-operation preparation prefix records
peak 28: seven input data qubits, seven output qubits and fourteen workspace qubits.
Workspace is explicitly returned at time 22, leaving fourteen owned qubits including the
complete delivered port. This local fact is not a full-program capacity certificate.
The guarded Y port is separately allocated at
ancillas 89 through 95, and both output ports are returned at time 6,517 in their respective
scopes. Current `Rules2.mentions_band` conservatively treats every retained call as a possible
use of every live band. That keeps the T port through the correction and also delays some
carrier/check returns. This is conservative liveness, not an established minimum footprint.
A sound earlier-return optimization needs exact instantiated call footprints and guard/loop
scope handling; simply assuming that the subsequent correction no longer uses T is insufficient.

The new boundary certificate reads the complete artifact and binds its actual initial
preparation to the exported source with the existing generic witness. It explicitly records
the retained Guard and unsupported protection boundary. It must not be cited as a complete
injection or full-file resource certificate. The address adapter and joint retained-word
instrument are developed in the next section. Quantum correspondence for the admitted parent
interleaving and branch/protection semantics for the correction remain separate obligations.

Validation of this increment is complete: 79 new clean gates across the indexed witness,
resource wrapper, controls and actual boundary certificate. The targeted build completed
successfully, followed by an explicit native reread of the actual T artifact. The isolated
OCaml suite and all ten freshly generated system/source byte comparisons pass. No warnings
or disallowed proof placeholders occur in the four new proof modules, and all 45 recorded
task-source hashes remained stable through the final build.

The 56 earlier proof-source files are unchanged. Their 638 previously validated gates and
the 79 new gates form a combined 717-gate source inventory; the entire older suite was not
rerun in this increment. The final runner now includes the new regeneration, comparison,
build and explicit boundary checks. `INDEXED_INJECTION_VALIDATION.json` and its gate,
source and artifact manifests in `compiler/_scratch/resource-review` record the exact
validation scope. All processes for this increment are terminal. The broader compiler and
physical-model goal remains open.

## Complete block addressing and the actual joint data/T instrument

`SystemBlockBinding` binds each used source block to its full ordered physical port. Canonical
data blocks use the compiler's data indices. A logical T block must use the exact output port
of an existing preparation witness for the same code and source/system programs. Its logical
index does not determine an ancilla offset. The finite checker requires exactly the grounded
observable's distinct addresses in first-occurrence order, complete code widths and global
nonaliasing. The position theorem connects each bounded local wire to the corresponding
physical key. Unknown source addresses and out-of-block wires fail partial resolution.

`SystemKeyLayout` checks the entire target list, a separate carrier and separate check ancillas.
It refuses duplicate or overlapping roles, including overlap on qubits absent from the measured
support. Its partial renaming maps actual targets to compact data coordinates and preserves
the named ancilla roles. Every other physical key is refused. In particular, an unknown data
key cannot pass through unchanged and impersonate a compact coordinate assigned to a T qubit.
`SystemKeyCoordinates` proves exact agreement with the existing surgery target-index reader,
including bounds, injectivity and valid check-ancilla addressing.

`SystemCheckAddressing` applies that same partial map to both operands of every controlled
atom and to every phase atom. It preserves the gate identifier, phase, atom order, reset flag,
basis, ancilla, measurement destination and both complete decoder records. Every check remains
in its original position. The resulting atoms use the existing independent primitive resolver,
word reader, ordered matrix product and check branch. No new quantum channel or resource
transition interpreter is introduced. The resource certificate always uses original physical
keys; these matrix coordinates do not turn physical ancilla ownership into data inputs.

The 22 adapter controls cover unknown-key aliases, full-block overlaps, off-support target
gates, wrong roles, basis/orientation, malformed gates, signs, order and records. A well-formed
primitive can still have the wrong source observable. The checks preserve such mutations so
the independent word comparison can reject them; coordinate resolution alone is insufficient.

`InjectionJointReadback` applies the rules to the unchanged actual system slice [3,357), all
354 operations. Its source protocol is the exact eight-node QEC slice for the first joint
measurement, and the factors come from the exported QPPM measurement. Typed bindings supply
the seven data qubits followed by the exact seven-qubit T port. The carrier is ancilla 21;
the six seam-check and thirty-six parent-check ancillas are 22 through 63. All operations
tokenize, and the recognized View/Plan retains their exact quantum token sequence. The old
six-parent reader is explicitly refused. Decoder rounds, complete record lists, split result
and parent reset/basis/operands are checked against the actual artifact.

`SystemAddressedSurgery` provides one reusable composition rule for the existing retained-carrier
instrument. It consumes exact connection/bare and parent observables, the finite addressed
quantum check, the source-observable product equality and a two-sided joint codespace premise.
It retains the supplied parent order and multiplicity. It does not itself assert syndrome-round
coverage. The actual certificate supplies that coverage separately: each of the twelve declared
parent stabilizers occurs three times, in eighteen data checks followed by eighteen T checks.
This order is not equated with three repetitions of the combined twelve-check list.

`InjectionJointCertificate.run_measures_source` equates the existing run of the normalized
actual plan with the successful source instrument for Z(data0)Z(T). The signed Pauli word is
identified with the source product by the existing Pauli-matrix theorem. Every composed check
is linked to the same actual primitive list and its full branch equation. The final pair writes
c4 and c5; the branch bit is their XOR. All source and normalization reads have explicit success
equations, so default values and equality of failed interpretations cannot establish the result.

The theorem assumes membership in all twelve addressed parent code spaces, including the six
T-block stabilizers. Source/port provenance does not prove the factory prepared an encoded T
state. Reset/preparation, readout, ideal decoder records, routing and primitive implementation
contracts remain explicit. This is a scoped ideal instrument theorem, not a complete physical
SysProg execution theorem or complete T-injection proof.

The actual chronological inversion at slice positions 197/198 (times 1,410 then 375) remains
visible. No instruction is reordered or removed by this address adapter. The following section
establishes an admitted ordering for the exact open prefix. A full interleaved check-execution
theorem remains separate. The subsequent singleton includes opaque `IdleExtract`; its full
region is still refused. Guarded correction, protection semantics, temporal magic-use binding
and sound earlier-return optimization remain open.

Validation of this increment is complete: 135 new clean gates across eight modules, followed
by a successful targeted 3,761-job build and sequential native rereads of the actual T file,
joint readback and final certificate. Those rereads pass 21, 23 and 22 gates respectively.
No new-module warning, disallowed proof placeholder or line-width violation remains. Both
freshly regenerated T system/source artifacts are byte-for-byte identical to the certified
files. Generation reports existing compiler warnings; the full OCaml suite was not rerun here.

All 45 recorded task-source hashes and eight new proof-source hashes stayed stable through
validation. All 60 previous proof-source files are unchanged. A concurrent `gexpr.ml` change
is included in the current compiler snapshot; R1 and R2 remain at their previously frozen
hashes. The runner now includes all new modules and publishes the fresh T AST before checking
its dependent joint proofs.

`JOINT_ADDRESSING_VALIDATION.json`, the gate inventories and source/artifact manifests record
the exact scope. The 852-gate combined source inventory contains 717 historical gates and
135 new gates; it is not a claim that every historical gate was rerun here. This was a focused
integration, not a single invocation of the entire final runner. All processes belonging to
this increment are terminal. The full compiler, scheduling and physical-model goal remains open.

## Actual joint-prefix chronology and shared quantum coordinates

`InjectionJointSchedule` now checks the actual first 357 operations: the three preparation
operations followed by all 354 joint-surgery operations. The candidate orders immutable original
IDs by start time, breaking ties by original ID. The existing indexed reader proves range,
permutation and chronology. The exact selection equation retains every operation, timestamp and
resource field. The same quantum and read/write record streams retain their original IDs.

```mermaid
flowchart LR
  S[Actual emitted SysProg] --> R[Original indexed operations]
  R --> O[Checked timestamp ordering]
  O --> L[Existing lifetime and protocol checks]
  L --> P[Peak 28; 21 qubits retained]
  R -->|Retained check atoms| A[Actual physical-key primitive reader]
  A --> M[Common 57-coordinate operator space]
  Q[Exported QEC and code binding] --> C[Source instrument on the addressed code space]
  M -. Full reset/readout execution bridge remains open .-> C
```

`IndexedScheduleValues` supplies exact natural-ID observation equations for that existing
reader and its named-stream check. They avoid dependent-index casts around the parser's
irreducible normalizer during kernel computation. The successful range conversion proves that
the natural-index observation cannot silently drop an operation. This is not a second scheduler,
trace exporter or resource checker.

The existing `Lifetimes.run` and global `Protocol.run` both accept this ordered prefix and return
the explicitly stated final states. The raw traversal order is refused by both. All 25 clean
gates of the prefix certificate pass, including exact header timing, ordering, final ownership,
record retention and release. The peak is **28 qubits**. At the boundary, 21 remain owned:
seven data qubits, seven T-port qubits, the retained carrier and six seam ancillas. The fourteen
factory-workspace qubits and all thirty-six parent-check ancillas have been returned.

This is an open prefix. No output return or closed-file certificate is invented. The last event
starts at 1,444; the carrier and split output remain busy until 1,455. All thirty-six syndrome
records retain decoder completion at 1,427, the six seam records decode at 1,444, and split
record c108 remains present with readiness 1,455. These results establish this ledger's peak
and protocol legality, rather than every machine service-rate or whole-program capacity bound.

`ScheduleIndependence` proves that an inversion under an accepted named-stream ordering has
disjoint actual quantum and record footprints. Those footprints include allocation, factory
workspace, use, routing, release, and both record reads and writes. `IndexedCommutation` proves
equality of indexed folds when precisely the inverted action pairs commute. It does not require
all pairs to commute, nor does it infer commutation from resource legality. Global inherited
route capabilities remain subject to the existing protocol recheck.

`SystemPhysicalArena` supplies one finite coordinate space for fourteen block targets, one
carrier and forty-two check ancillas. Its 57 named coordinates are a static semantic space;
the lifetime ledger remains the source of the 28-qubit peak. A check's local high wire maps to
its own private coordinate. Distinct check keys cannot alias, including simultaneous checks.
`SystemArenaPrimitive` proves that accepted local primitives resolve to those same physical
keys, preserving both controlled operands, gate kinds and phase atoms.

`InjectionJointArena` checks the common mapping against all 42 actual check lists and their
previously certified local primitives. Unknown data keys cannot impersonate compact T indices,
and factory workspace outside this check region is refused. `SystemArenaIndependence` uses
injective physical resolution and the complete operand lists to apply the existing primitive
matrix commutation theorem. That theorem preserves the exact controlled-Y and phase scalars.

`SystemTensorPermutation` and `SystemTensorEmbedding` prove little-endian basis transport,
identity spectator padding, and preservation of matrix products, adjoints and scalar phases.
They use the surgery dictionary's convention explicitly; the older padding library has a
different basis order. Operator padding is valid on arbitrary ambient states. It does not
assume that an ambient density matrix factors as a local state tensor spectator identity.

`InjectionJointArenaMatrix` constructs the actual swap from local check wire 15 to each check's
private arena slot. All six clean gates pass. Its primitive and chronological-product equations
use the independently read ambient atom lists, the existing matrix dictionary and exact
operator padding. Check membership and local validity reuse the prior successful readbacks;
the certificate does not duplicate their circuit calculation or introduce another interpreter.

Final sequential integration passed: 132 new clean gates across twelve modules, a successful
3,769-job targeted build, and fresh native checks of the actual boundary, joint readback,
joint certificate, schedule, arena and arena matrices. These six native checks pass 21, 23,
22, 25, 10 and 6 gates respectively. No new-module warnings, disallowed proof placeholders or
line-width violations remain. All 68 previous proof-source files and both certified T artifacts
are unchanged. The 45 recorded task-source hashes, including the intentionally updated runner,
stayed stable throughout validation. This increment did not rerun the OCaml suite or regenerate
the artifacts; it freshly reparsed and checked the unchanged emitted program.

`JOINT_SCHEDULE_VALIDATION.json` records this focused validation. The combined source inventory
has 984 gates across 80 modules: 852 historical gates and 132 new gates. It does not claim 984
fresh checks or a fresh invocation of the entire final runner. All validation processes for
this increment are terminal.

The complete interleaved reset/readout/record execution theorem remains open. The following
section transports individual check branches through the common coordinates. Composing these
branches with the earlier batch reset and actual records remains separate. Encoded T preparation,
temporal magic consumption, the later singleton `IdleExtract` and guarded correction remain
additional obligations. No new quantum channel or resource transition interpreter is introduced.

## Check reset and readout in the shared physical coordinates

`SystemCheckSpectators` now transports a complete individual check branch through the same
local and ambient basis maps used by the primitive-product proof. It groups the original
targets with all spectators, leaving only the selected check ancilla as the last factor.
The spectator identity moves across that check coordinate for both controlled-Pauli and
reversed-parity extraction. These basis changes do not introduce physical SWAP instructions.

The retained input matrix is arbitrary. In particular, the fourteen block targets and carrier
may be entangled with any of the other forty-one check coordinates. The theorem transports
preparation, the exact primitive product, readout and partial trace together. Its result is
the complete subnormalized projector branch for the signed target observable tensored with
spectator identity, including disturbance and branch weight. It does not assume that the
input density matrix factors across targets and spectators.

`SystemCheckReset` reuses `PreparationExecution.deliver_eq_replace`, the existing Kraus-sum
reset theorem. Under the same physical basis map, reset of an arbitrary incoming matrix
discards the old selected check subsystem and inserts computational zero. Applying the
existing H matrix for X extraction, or identity for Z extraction, yields exactly the
preparation used by the check instrument. Tracing that preparation out returns the complete
retained marginal unchanged. No new reset, gate or resource interpreter is introduced.

`InjectionJointCheckBranch` instantiates these rules for all forty-two checks of the actual
joint surgery. It proves the real phase of every signed chronological observable and reuses
the exact independently resolved 57-coordinate primitive products. The same private slot
is used for reset, H, readout and partial trace. The local branch equality therefore holds
on arbitrary matrices of the other fifty-six wires, and the reset version holds even when
the old selected check was entangled with them.

The reset-provenance check preserves an important difference in the emitted trace: the six
seam checks receive their zero preparation from an earlier batch reset; parent checks retain
their individual reset tokens. The local reset/check equation does not insert another reset
into a seam circuit or move its earlier batch reset. Connecting those actual operations to
the local contract is part of the remaining interleaving proof.

Partial trace here describes the retained quantum observation. It is not an extra release
system call and does not reduce the lifetime ledger. The previously checked open prefix still
has peak 28 and final ownership 21; its explicit factory and parent-workspace returns remain
the resource evidence. The static 57-coordinate operator space remains separate from that peak.

Five controls include a Bell-state input, its retained marginal after reset, a proof that
reset changes that entangled input, and an X-check whose branch weight changes if the required
H/plus preparation is omitted. These controls exercise the distinction between actual reset,
a clean-input assumption and a silently omitted preparation step.

All thirty new gates across four modules pass, and final integration is complete. The targeted
build passes 3,752 jobs. The seven native certificate checks pass 21, 23, 22, 25, 10, 6 and 9
gates respectively, with exact gate inventories and no native warnings or errors. An unused
section-parameter warning was removed from the new generic branch theorem. Its affected modules
were rebuilt and the actual check-branch certificate was rerun. The six unchanged native
readbacks from this increment were retained with verified source, compiled-file and log hashes.

All eighty historical proof-source files and both actual T artifacts are unchanged. All
forty-five task-source hashes stayed stable during final validation; changes to `prog.ml`,
`progc.ml` and the test Dune file by other tasks were already present in that snapshot. The
runner includes the new proofs. This increment did not rerun the OCaml suite, regenerate
artifacts or invoke the entire final runner. `CHECK_TRANSPORT_VALIDATION.json` records the
staged result. The 1,014-gate source inventory across 84 modules contains 984 historical gates
and thirty new gates; it is not a claim of 1,014 fresh checks. All validation handles are terminal.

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

`MachineSpec.lean` loads those declarations with the same source loader as QParamSys and the
existing QParamSpecSys field reader, and checks the timing agreement with each schedule header.
Parsing and reflection remain an elaboration trust boundary, as for `sys_def`; no kernel proof
of the textual parser is claimed. Missing/duplicate required numeric entries fail. The legacy
reader's treatment of malformed and unknown fields is documented in the example README.

`GadgetSpec.lean` binds the named `zzCheck` and `factorySample` budgets to their actual parsed
bodies and register declarations. The first uses one check ancilla, explicit routing, two CZs,
X measurement, release and decode. The second requests a seven-qubit output with 128 physical
workspace qubits, then returns both sets explicitly. Both retain the two data inputs. The
factory slot is a timed reservation ending at delivery; its workspace remains a lifetime lease
until the release instruction. The factory contract also charges its assumed internal gate,
decoder, classical and routing services. Quantum encoding/fidelity is not established.

`ProgramSpec.lean` expands both calls with the existing Materialize rules and applies the
existing StructuredResources/VerifiedResources certificate. Both machines admit the same
12-operation schedule, with peak 137 physical qubits and completion at 123,175,000 ns. The
generic prefix and all-time service bounds are reused. Separate negative controls reject an
undersized pool, missing decode, missing factory workspace release, missing output release
and contradictory machine timing. The new `AuthoredResourceSpec.Budget.sound` only projects
the existing certified peak and operation windows; it does not introduce a second interpreter.

These are hand-authored resource-contract examples, not new OCaml exports, a complete
fault-tolerant implementation, or RSA performance claims. They do not consume the delivered
magic state. The current machine schema also lacks a classical memory-capacity field and
separate measurement/reset controller limits; record addresses and ordering are checked, but
a physical classical-memory bound is not implied. Full compiler and quantum proof obligations
listed above remain open. The focused runner is `scripts/drivers/CheckFTQVMSpecs.ps1`, also called by
`scripts/drivers/CheckSystemResources.ps1`; it freshly elaborates external listings after building
dependencies. Final validation is recorded in `compiler/_scratch/resource-review/FTQVM_VALIDATION.json`.

Final focused validation passed: 2,041 build jobs, both file round trips, and 38 new clean
proof gates (4 generic; 6 machine; 10 gadget; 18 program). All eight validation input hashes
remained stable. All 84 historical proof modules and both frozen T artifacts are unchanged;
the full OCaml suite, artifact generation and entire broader runner were not repeated.
The combined 88-module/1,052-gate source inventory is not a claim of 1,052 fresh checks.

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
are authored obligations, not proven bounds. `Examples/DJ/SystemSpec.lean` checks the
machine/header agreement, parameter point, factory assumptions and coverage against every
actual parsed gadget name. It proves the actual surfaceRound instance at bases zero has peak 10,
completion at most 15,700 ns, fits the machine services and returns all check ancillas,
retaining nine data qubits. Its eight syndrome bits remain pending at return: the proof
explicitly refuses to treat that open
protocol state as a closed program. The caller must decode those records. No instructions,
timestamps, or quantum semantics were changed to insert specifications. See SYSTEM_SPEC.md
in the DJ folder and `scripts/drivers/CheckDJSystemSpec.ps1` for the focused fresh-readback command.

DJ_SPEC_VALIDATION.json records PASS: twelve new clean gates, a 2,041-job dependency build,
and a fresh final DJ readback. All 88 previous proof modules are unchanged. A staged lowering
with the existing resource-review compiler executable preserves the declarations and witness;
the second `lower --check` reports both artifacts unchanged. The compiler was not rebuilt,
and neither the full OCaml suite nor the broader resource runner was repeated in this increment.

## Compiled resource corpus

`Examples/SystemResources/README.md` records nine complete compiled-program resource instances:
five Pauli programs, a Surface readout, LoopMerge, GadgetLoop and the previous ZZ program. Their
actual machine-dependent artifacts reproduce under OCaml lowering. Fresh Lean checks prove
authored program budgets, attained peak qubits and completion times, explicit temporary releases,
every modeled service capacity and non-vacuous lower bounds for admitted retimings of the same
instructions. The machine values remain provisional test assumptions and the proofs use the
printed concrete witnesses; this is not a full DJ/Shor or arbitrary-parameter certificate.

`ResourceCertificateCommand` generates ordinary proof declarations using the existing
`VerifiedResources`, `StructuredResources` and `ProgramResourceBounds` framework. It adds no
resource interpreter or trusted admission oracle. The protocol now requires completed decoding
for frame inputs in both classical registers, and the compiler accounts for empty idle work and
aliased extraction parents. Fresh compiler and kernel regression checks cover those repairs.
The corpus runner and CI explicitly re-read external artifacts. The detailed validation record
and next proof obligations are linked from the corpus README.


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

## Quantum scheduling and release composition

`QParamSpecSys.ChannelSchedule` now connects the existing instruction-ID inversion theorem
to the existing Kraus-list semantics, preserving every retained outcome branch. The local
rules in `SystemPrimitiveChannels` cover controlled X/Y/Z crossing disjoint resets and
readouts with explicit coordinate conversion. `SystemReleaseChannels` treats release as
partial trace and composes tensor-local gadget contracts without reopening child bodies.
These are quantum composition rules, not replacements for machine or ownership admission.

The actual SplitBinding seam-check slice has a kernel-checked interleaving proof and
independent branch-sensitive audits on three machines. Details, exact scope, and remaining
whole-trace/compiler obligations are in
[`Examples/SplitBinding/CHANNEL_PROOFS.md`](../Examples/SplitBinding/CHANNEL_PROOFS.md).

## Permanent retirement from admitted execution

`LifetimeRetirement` now derives absence from every later full lifetime footprint from the
existing lifetime execution and historical SSA proofs, including released factory workspace.
The resource-certificate command exports `executed_trace_ssa_checked` and
`retired_ancilla_names` for both ordinary and reordered traces. `CallRetirement` discharges
private/borrowed separation from the gadget's own storage contract. `SystemTraceRetirement`
connects this result to suffix partial-trace composition under local quantum contracts.

The symbolic batch example proves this boundary for arbitrary lengths and machine contexts,
and composes varying child SSA histories from reserved name intervals without unrolling.
Physical slots can be reused under fresh names; historical name intervals are not physical
reservations. Exact scope, counterexamples, actual machine variants, and independent audits
are recorded in [LifetimeRetirement](../Examples/LifetimeRetirement/README.md).
Universal lowering correctness and automatic quantum locality construction remain required.

## Exact counted physical spans

`SystemSites` transports raw compiler ranges to the canonical lifetime checker's exact physical
keys, for arbitrary parameter environments. The range arithmetic is shared with selector transport
through `QParamSpecSys.RangeEncoding`. Allocation and release name the same span, reached empty
requests are refused, and separated name intervals compose without reopening either child's proof.

The production examples in [PhysicalRanges](../Examples/PhysicalRanges/README.md) have canonical
text certificates, matching VM observations, and matching lower/upper bounds on two different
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
are checked independently in the VM and by canonical Lean certificates.

## Record-dependent quantum scheduling

`RecordChannelSchedule` extends indexed scheduling to the existing instrument state, retaining
both quantum branches and classical records. Actual read/write footprints derive guard stability
and record-update commutation; quantum independence alone is insufficient. Primitive record
contracts require named input/output membership, and `RecordChannelComposition` combines child
contracts into a region contract using the existing Kraus composition rule.

The complete seven-operation physical fixtures in
[RecordScheduling](../Examples/RecordScheduling/README.md) have separate resource certificates
and quantum/record scheduling proofs on two decoder-latency profiles. General block-guard
enumeration, noisy decoder correctness and universal lowering refinement are not inferred from
these proofs. The README records the exact boundary and independent adversarial audits.

## Guarded instruments and successful local call contracts

`SystemInstrument` now executes the actual SysProg control structure using the existing quantum
branch state and collector. Guards snapshot grouped record parities on entry; skipped bodies
contribute one branch. `SystemInstrumentConservation` requires successful execution, invariant
preservation and conserved weight, rather than allowing matching errors to count as admission.
Its occurrence-scoped requirements and real-dispatch call rule export proved gadget bodies to
callers without expanding child quantum execution. Matrix positivity and trace instantiate this
interface through `SystemInstrumentQuantum` and the existing projective/Kraus lemmas.

[GuardedInstrument](../Examples/GuardedInstrument/README.md) contains parsed nested-guard and
loop/nested-call fixtures with complete ideal quantum conservation proofs. The pulse family is
proved uniformly in its argument and start time; its wrapper and caller use the opaque contract.
Independent dense-vector audits match the manually constructed branches, including entangled
reference systems. Guard-read service accounting is still unresolved, so both the resource VM
and resource materializer continue refusing retained guards. These quantum results do not certify
their proposed resource bounds or universal QEC lowering/SSA correctness.

## Source-linked system selectors

`SystemSelectors` checks actual QEC and SysProg parity groups, preserving register namespaces,
empty bands and group boundaries. Its general endpoint theorem identified a real OCaml printer
defect: an empty half-open band starting at zero became the inclusive singleton `c[0:0]`.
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
profiles vary decoder capacity and latency. Kernel-checked resource certificates and independent VM
simulation agree; reducing each used capacity is refused in Lean and in the VM. The VM additionally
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
`FrameTraversalBounds` preserves every service axis's mandatory work and its all-schedules bound.

[FrameTraversal examples](../Examples/FrameTraversal/README.md) transform three actual compiler
outputs. Their exported text is exactly the transformed parsed AST, their resource certificates
pass, and the independent VM confirms all 28 operation identities and every service total.
A binder-capture control distinguishes resolving a frame before a loop from inserting an
unresolved variable inside it. This closes structured lifting of uniform resolved frames;
general namespace merging, QEC quantum lowering and guarded resource admission remain separate.

### Bounded physical QEC allocation capabilities (2026-09-10)

Physical ancilla lookup now retains the source allocation extent and its physical base.
Preparation and canonical surgery cannot extend a source band into a neighboring live allocation.
Surgery also checks the exact carrier/check/outcome widths. Legacy region-request and unnamed
release nodes are refused rather than emitted as unnamed routes or skipped statements.

`Compile/AllocationExtent.lean` proves checked containment and disjoint-ownership preservation.
`Examples/AllocationExtents` binds actual source text and complete resource certificates, and
retains a pre-fix, resource-admitted source-ownership counterexample. This is explicit evidence
that a resource certificate alone is insufficient for QEC-to-system correctness. Three corrected
machine variants take 1100/2000/1700 ns with 2 peak qubits; a universal bandwidth work bound
proves the 2000 ns bandwidth-1 schedule optimal over independently admitted retimings.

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

`Examples/EncoderPhase` provides a normalized nonzero quantum preparation proof, a
wrong-phase control, actual source/encoder-prefix binding, four complete machine-sensitive
resource certificates and hashed independent VM execution. The machines vary routing
latency, decoder latency and ancilla bandwidth. Their 3100/4100/3800/3200 ns bounds
all use three peak qubits and explicit returns. These are upper bounds, not optimality
claims. Full arbitrary-width source/quantum refinement, universal SSA generation and
guarded resource admission remain open; this example does not close them by assumption.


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
quantum obligations. `Examples/EncoderWords` kernel-checks actual compiler-produced words
for Steane, surface distances 3/5, and LP2, with wrong-phase rejection controls. A separate
sparse statevector audit agrees on all four outputs. Existing machine-sensitive
`EncoderPhase` resource certificates and independent VM tests remain in the validation run.

This closes the arbitrary-width signed-word and backwards-checker soundness layer. It does
not prove OCaml array/synthesis refinement, universal emitted-prefix recognition, every
system primitive adapter, maintenance-channel composition or universal SSA generation.
These exact correspondence boundaries remain necessary for universal QEC-to-system correctness.


### Exact encoder execution adapters and strict recognition (2026-09-10)

`EncoderPrimitiveRefinement.cnot_addressed` and the two addressed theorems in
`EncoderSingleRefinement` identify all supported placed gates with the existing
`applyMat` CNOT and `pad_u` single-qubit execution operators. The equations hold for
arbitrary width n+2 and distinct physical operand addresses, preserving operand order,
spectators and exact complex phase. `EncoderExecution.check_sound` transports every
accepted backwards certificate to these execution operators. The four actual exported
Steane/Surface3/Surface5/LP2 words now have these physical execution certificates.

`SystemEncoder` reads an entire supplied encoder segment without dropping unknown
instructions. It checks physical register and block extent, every expanded operand,
metadata, annotations, gate arity, CNOT distinctness and nonempty unique route operands.
`wire_sound` reconstructs the physical key; `wire_injective` prevents identity merging.
`tokenize_exact` relates every input operation to its token; `tokenize_reject` proves
failure for an unsupported operation anywhere in the segment. `validate_sound` combines
this correspondence with normalized code-directed output observables. Route tokens have
identity ideal quantum action and require their existing separate service/protocol proof.

`Examples/EncoderPhase/Strict` certifies all four real machine-sensitive preparation
segments, with 22 malformed-operation controls and phase/order/address mutations. The
independent statevector and full resource VM audits still agree. This closes the encoder
primitive adapter gap and strict segment-recognition layer. It does not yet establish
automatic source-segment discovery, universal OCaml array/synthesizer refinement, complete
maintenance-channel composition, every remaining source lowering, guarded resource
admission or universal compiler SSA generation. The paper-level theorems remain deferred.


### Non-vacuous encoder/maintenance composition and reset motion (2026-09-10)

`EncoderMaintenance.in_code` derives both-sided density invariants from the signed
encoder certificate. `normalized` proves positivity and trace one; `maintained` feeds
this actual density to `MaintenanceQuantum.checked_preserves` for all syndrome branches.
This closes the vector-to-density input obligation in encoder/maintenance composition.
The theorem does not assume that the encoder happens to produce a codespace state.

`EncoderChannels` proves that every supported encoder gate, and every finite encoder
word, commutes with arbitrary single-wire Kraus families outside its operands. Its
reset theorem uses the existing complete reset channel and allows entangled inputs.
It covers the quantum reordering obligation when a scheduler prepares a disjoint check
ancilla early. Resource timing, bandwidth, ownership and service admission are still
required for the same schedule; quantum commutation does not supply them.

`Examples/EncoderPhase/Maintained` instantiates the density bridge, both syndrome outcomes,
and early-reset commutation. Its six-operation maintenance role view is explicitly
reconstructed and checked against all four actual listings. Complete reconstruction
without supplied indices, register-role simulation, final retirement composition,
source-to-whole-trace refinement and universal SSA preservation remain open.
`MAINTENANCE_QUANTUM_AUDIT.json` records an independent execution of the actual gates,
measurements and partial traces, with wrong-phase and missing-check-gate controls.
All 337 VM/quantum tests and 22 new Lean proof gates passed for this addition.


### Automatic complete preparation-region reconstruction (2026-09-10)

`PreparationRegion` classifies every operation of a supplied local region and infers its
carrier block from actual allocation operands. All operations are retained with checked
roles; a permutation theorem proves that grouping does not duplicate or drop occurrences.
The canonical role map has an injectivity proof, so data and check roles cannot collapse
physical identities. Request/release sets are unique and equal, decoder records match all
measured records exactly, and timing checks retain preparation, encoder, maintenance,
decode and last-carrier-use boundaries. The existing resource certificate still supplies
all capacities, bandwidths, lifetime/readiness, protocol and program-budget obligations.

`PreparationSourceRegion` binds a complete allocate-one-logical-block / prepare-Y QEC
spine and its actual code declaration to this reconstruction. The maintenance-round count
comes from the code declaration. `Examples/EncoderPhase/SourceAutomatic` checks all four
actual machine profiles without hand-selected instruction indices, addresses or rounds.
The same retained raw trace inherits every machine-service inequality and the executed
allocation/record SSA check from the canonical resource certificate. These additions have
34 explicit clean proof gates, 23 target and five source rejection controls, and repeated
independent VM/quantum audits of the unchanged SysProg inputs.

Automatic reconstruction is now closed for this local source shape. It is not yet a
universal OCaml compiler simulation: full physical role/permutation/retirement quantum
composition, arbitrary CFG/gadget source regions, remaining lowering branches and universal
SSA generation remain open. No paper resource theorem is inferred from these local results.


### Physical role permutations and channel transport (2026-09-10)

`SystemSinglePermutation` expands every complex 2x2 operator in the existing Pauli matrices
and proves exact transport under any wire permutation. This includes nonunitary single-wire
Kraus operators. `PreparationRolePermutation` constructs a wire equivalence from complete
finite registry matching through the already injective role map, and proves the corresponding
single/controlled primitive equations. `SystemChannelPermutation` lifts the equations through
Kraus execution, encoder words, arbitrary channel sequences and partial trace. These are
coordinate changes; they do not insert physical SWAP/routing operations or change resource cost.

`Examples/EncoderPhase/RoleTransport` links the physical registry to actual allocations,
derives the nonidentity carrier-first to check-low-bit permutation, proves its canonical
tensor-index equation, transports the automatically reconstructed encoder, and preserves
both check and carrier partial traces. It assumes neither a separable input nor normalized
branch weights. All 26 new proof gates and the full 340-test VM/quantum suite pass, including
complex local-operator, wrong-control and wrong-discard-port numerical controls.

The general coordinate laws and this registry application are closed. The following extension
assembles their instruction and record transport through the existing physical executor.

### Physical instrument execution and conservation — 2026-09-10

`QParamSpecSys.SystemInstrumentTransport` adds payload transport to the existing executor,
preserving records, error identity and the exact ordered branch list through every control
constructor and actual lexical call dispatch. The scoped theorem needs only occurrence-local
leaf and opaque call contracts. Its `success` theorem requires a successful source execution;
equal failures cannot supply that premise. `SystemInstrumentCoordinates` instantiates this
interface with existing unitary, projective measurement and unobserved Kraus channels.

`SystemPhysicalInstrument` supplies a strict leaf reader for the explicit Clifford
preparation/maintenance subset. It validates every decoded operand, counted allocation/release
extent, record shape and supported opcode. Unsupported instructions raise `unsupportedLeaf`.
The adapter does not replace the existing SysProg control interpreter. An `Action.move`
renames actual physical wire operands, and its quantum step is proved to commute with the
matrix coordinate change. This lifts through arbitrary SysProg control syntax and gadget
dispatch; it is a coordinate theorem, not a universal QEC lowering theorem.

`SystemPhysicalChannels` proves complete reset and retirement semantics on arbitrary incoming
densities. In particular, retirement is partial trace plus a zero representation of the inactive
coordinate, never identity. Its representation incurs no extra physical reset request. Every
recognized action conserves positivity and total trace and produces successful output. Route
and decoder services have identity ideal quantum action; decoding computation/corrections,
record readiness, live ownership and all machine service constraints are separately required.

`Examples/EncoderPhase/PhysicalExecution` uses all instructions of all four parsed program
bodies. It proves successful conservation for each profile and full baseline coordinate/record
transport, without assuming clean or separable inputs. `PhysicalControls` rejects 15 malformed
leaf variants and proves trace-one inputs cannot yield an empty output branch list. Existing
machine-sensitive certificates are reused: 3 qubits at 3100/4100/3800/3200 ns.

Validation: 40 added clean Lean proof gates; 343 VM tests pass. The new independent audit
compares record-indexed densities after every actual instruction, including zero-weight
measurement outcomes, and detects wrong reset addressing and record namespace changes.

### Source-correct live physical output — 2026-09-10

`Examples/EncoderPhase/LivePreparation` closes the live-output connection for the four concrete
compiled profiles. Its strict word receipt includes all seven gate/service instructions after
the two allocation calls, including maintenance CNOTs. The actual physical executor yields a
fixed trace-one positive density satisfying the original QEC stabilizer and logical Y+ row;
the syndrome ancilla is also proved Z+. The source shape/code receipt is retained explicitly.
This is a state-correctness result, not merely conservation or a check of final disposed qubits.

The general reusable additions are `ResetComposition` (fusion of separately prepared blocks
with entangled spectators), `SystemPhysicalWord` (the strict physical reader to chronological
operator-product bridge), and `SystemInstrumentSequence` (admitted composition of execution
chunks). Reset fusion preserves the original input trace, even for unnormalized matrices and
non-normalized complex reset vectors. The concrete initialization certificate uses finite
register-chart equalities; it never assumes the physical arena starts clean.

Composition restriction: unconditional associativity of the batch branch executor is false
when stages can fail. The exact counterexample in `failure_order_counterexample` reports an
unsupported-leaf failure under one grouping and a call-fuel failure under the other. The sound
`follow_assoc`/`program_append` rules therefore require successful preceding stages, discharged
by strict physical admission. No executor behavior or error is changed to make the proof pass.

Validation adds 41 clean proof gates; all 346 VM tests pass. Numerical tests compare the live
output against the source Y+ state for all four machine profiles, detect S/S-dagger reversal,
and audit general reset fusion on entangled mixed states. Two bad physical words remain
recognizable but are rejected by the signed source-state checker.

The concrete live-prefix assembly is joined to final execution in the following extension.
Generalization across arbitrary code/arena/caller layouts, universal remaining-branch QEC
correctness, arbitrary source CFG assembly, compiler SSA preservation, and guarded resource
admission remain open. Paper conclusions are still deferred.

### Exact readout, retirement and source-to-final execution — 2026-09-10

`SystemReadoutRetirement` proves disjoint release/readout commutation using the existing
single-wire Kraus and Pauli padding laws. The rule covers arbitrary input matrices, all
three readout axes, and exact ordered outcomes with their updated records. A checked fixed
observable yields one retained branch and one zero branch without renormalization. Neither
rule changes timestamps or relaxes opaque gadget ownership.

`SystemInstrumentFlatten.run_flatten` connects a strict straight-line flattening to the
original parsed program's instrument. Successful leaves are required before regrouping
branch computations. Its separate `calls_irrelevant` theorem proves a successfully flattened
program never invokes a call handler, even if a leaf itself fails.

`Examples/EncoderPhase/FinalExecution` composes the actual live preparation with every
remaining release, measurement and decoder instruction in the original four parsed bodies.
The exact final branches retain incoming mass and unrelated records, including the impossible
true-syndrome branch. `source_to_final` combines the actual QEC text correspondence, source
receipt, live code/logical-state correctness, final execution, concrete executed-trace SSA
check, and existing machine-bound resource certificate. The live conclusion is retained
because a final all-discarded quantum state cannot distinguish correct and incorrect encoders.

Validation: 22 new clean proof gates and 349 passing VM/quantum tests. New numerical checks
cover entangled X/Y/Z readouts and final outputs at several input masses on every profile.
An overlap counterexample has identical final summed densities but different classical
outcomes, confirming the disjointness and record-preservation requirements.

The complete concrete execution gap is closed; the following extension supplies live-boundary
reconstruction for the supported straight-line shape. Arena reconstruction across arbitrary
codes and caller scopes remains open. Decoder service
has identity ideal quantum action here, with protocol and machine obligations separately
certified; a general noisy decoding/correction implementation is not proved. Remaining QEC
branches, universal compiler SSA preservation and guarded resource admission are still open.
The existing 3-qubit, 3100/4100/3800/3200-ns results are admitted schedule upper bounds.

### Reader-inferred live preparation plans — 2026-09-10

`SystemPreparationPlan` replaces manually chosen prefix indices with a strict physical scan.
Its receipt contains the initial allocation block, following gate/route block, entire remaining
continuation, decoded reset inventory, exact gate word, and a proof that the pieces reconstruct
the original instruction list. All continuation leaves must also be recognized. No instruction
or resource event disappears into an unchecked suffix.

The general `allocations_run`/`Plan.live_run`/`Plan.run` equations reuse the existing instrument,
reset channels, word interpretation and success-conditioned sequencing laws. They work at
arbitrary supported arena width, allocation count and gate-word length. `SystemPreparationContract`
consumes the local complete-initialization proof and the existing signed code-row check, then
exports exact live execution and continuation composition. It does not infer a reset or a code
contract merely from successful parsing.

`Examples/EncoderPhase/AutomaticExecution` applies the rules to all four original parsed
programs. `SplitAllocation` proves a new hand-authored listing with three parallel allocations,
a different inferred boundary, and a fresh resource/SSA certificate: 3 qubits, 3100 ns and
3 qubits/us preparation bandwidth. No fresh OCaml compilation is claimed for this audit fixture.

Validation adds 31 explicit proof gates plus generated resource/SSA checks; all 353 VM tests
pass. The VM rejects 2 qubits/us for the same listing and admits a delayed 3200-ns schedule at
that capacity, with unchanged final quantum records. Removing one allocation leaves the gate
word unchanged but breaks both the live quantum result and lifetime admission. Lean controls
retain the missing reset inventory and reject an unsupported continuation leaf.

The following extension composes the disjoint channel laws into a mixed allocation/gate plan.
Arbitrary source CFG/caller assembly, arena initialization synthesis, remaining QEC branches,
universal compiler SSA preservation, and guarded resource admission remain open. This extension
introduces no optimality or paper resource conclusion.

### Interleaved physical preparation reconstruction — 2026-09-10

`SystemPreparationCommutation` proves actual reset channels commute with disjoint encoder
words on arbitrary input matrices. `SystemInterleavedPreparation.read_run` uses those laws
to reconstruct a mixed allocation/gate prefix without dropping operations or assuming clean
inputs. A gate must be disjoint from every later allocation it crosses. The executable check
iterates over the actual pending allocation list, avoiding an ambient-width scan per gate.

`SystemInterleavedPlan` supplies the exact original live/continuation split and retains strict
recognition of all continuation instructions. Its live and whole-list execution equations
consume a local complete-initialization proof. The final initialized-unitary equation is
shared with `SystemPreparationContract`, whose existing API is preserved. The grouping is
only a quantum equality; it changes neither timestamps, resource windows, nor gadget ownership.

The new `InterleavedAllocation` fixture requests its check ancilla after H/S carrier gates in
the listing. The mixed plan reconstructs the same source-correct live density and exact final
records, while the original parsed schedule has a new resource/SSA certificate: 3 qubits,
3300 ns, and 2 qubits/us preparation bandwidth. This is a hand-authored audit fixture, not a
newly claimed OCaml compiler output or optimal schedule.

Validation: 31 added clean proof gates including generated resource/SSA checks, and 356 passing
VM tests. All six current preparation listings are accepted. A late overlapping allocation is
rejected despite individually recognizable leaf instructions; unsupported continuation leaves
are also rejected. Independent replay preserves each record-indexed density and input mass
under valid disjoint grouping and detects the quantum error when overlap is permitted.

The following extension closes automatic arena initialization. Remaining: source/caller/control binding,
remaining QEC branches, universal compiler SSA preservation, and guarded resource admission.
Decoder service still has identity ideal quantum action here; these results do not prove a
general noisy decoder/correction implementation. Paper resource conclusions remain deferred.

### Proof-carrying full-arena initialization — 2026-09-10

`SystemResetCoverage.complete` proves that physical reset of every arena wire produces the
zero density with the original input trace. It is universal in width, matrix input, order and
repetition; it assumes neither a clean machine nor a normalized/product input. The proof reuses
the actual `SystemPhysicalInstrument.resetAt/resetWires`, padded Kraus commutation and physical
trace preservation. `SystemZeroSpace` supplies the uniqueness of the joint positive-Z space.

Both preparation contracts now have `initializes_checked`. The executable readers in
`SystemInitializedPlan` return the original reconstructed plan with its full initialization
theorem, or reject an incomplete wire inventory. This adds no quantum interpreter. Existing
example theorem signatures are preserved; their initialization proof bodies now reuse coverage.
Signed code-state checking, strict continuation recognition, SSA and machine admission remain
required separately. A quantum repetition law is not permission for duplicate live allocation.

Coverage is checked on the local inventory, with a current worst-case width-times-inventory
scan. The general quantum theorem does not enumerate basis states at each call. It applies to
fresh preparation arenas; embedding them in caller scopes with borrowed data still requires
separate frame/ownership proofs. It must not be used to erase arbitrary caller data.

Validation adds 26 clean proof gates and five independent tests, bringing the VM suite to 361.
Lean accepts all six current preparation listings and rejects missing coverage and the earlier
contiguous cut of the interleaved listing. Independent audits vary widths 0–6, entangled input
mass, general complex operators, reset order, repeated resets and omitted wires. VM admission
tests saturate ancilla bandwidth at (1 qubit, 1000 ns, 1 qubit/us), (2, 2000, 1), (4, 1000, 4)
and (6, 2000, 3). Lower capacity, late preparation completion and duplicate allocation fail.

Still open: source/caller/control-region assembly and borrowed-data framing, remaining QEC
lowering branches and universal compiler SSA preservation, noisy decoder/correction semantics,
and guarded resource admission. This work does not establish universal OCaml compiler
correctness or a paper resource conclusion.

### Local preparation contracts in entangled callers — 2026-09-11

`SystemChannelFrame.frame_equal` and `frame_compose` lift local equations using the existing
finite Kraus semantics, with identity spectator operators. The proof retains arbitrary
off-diagonal caller blocks, not just product or normalized inputs. `frame_marginal` derives
preservation of the full caller reduced density from local trace preservation on all matrices.
The replacement rule turns a proved local `trace(input) • prepared` channel into the full
joint result `callerMarginal ⊗ prepared`.

`SystemPhysicalKraus` connects the actual reset-list and chronological encoder semantics to
this Kraus representation. Symbolic composition avoids enumerating discarded reset histories.
`SystemPreparationFrame` proves exact agreement with the original contiguous and mixed live
prefixes. `SystemChannelFrameLayout` uses the existing Kraus transport for arbitrary explicit
bijective coordinate charts. These are local quantum proof rules, with no changes to schedules,
ownership or the branch-sensitive program interpreter.

The real call in `Examples/EncoderPhase/borrowed_caller.sysprog` keeps two caller data qubits
live and declares a separate gadget service contract. The gadget body and expanded operations
are linked to the existing interleaved listing. Its local call certificate bounds every service
axis at every time; the whole-program resource certificate and VM both report 5 qubits/3300 ns.
An undersized four-qubit machine is rejected. The example's quantum frame theorem concerns the
live preparation prefix and is universal in the joint caller matrix and explicit layout.

Validation adds 44 clean proof gates including generated resource checks and four independent
tests, bringing the VM suite to 365. Audits use seven listings, two port maps and entangled
five-qubit inputs with nonzero caller coherence. A wrong port map preserves trace but destroys
that coherence, and is detected. Different equivalent Kraus outcome counts also agree.

Remaining: full framed branch/continuation execution, automatic caller-to-physical binding,
general source/control assembly, remaining QEC branches and universal compiler SSA preservation,
noisy decoder/correction semantics and guarded resource admission. Resource and quantum
certificates stay separate; no full compiler or paper conclusion is asserted.

### Complete framed branch execution — 2026-09-11

`SystemInstrumentJoint` makes faithful payload observations into an exact result-extensionality
rule, including records, branch order, list length and errors. `SystemInstrumentBlock` proves
that coherent spectator blocks commute with physical unitary and Kraus steps and with each
retained measurement outcome. Because these blocks can be non-Hermitian and unnormalized,
the underlying local equations quantify over arbitrary matrices.

`SystemFramedInstrument` interprets the original strict physical reader with identity caller
spectators. The existing executor and transport infrastructure supply all control constructors
and lexical call dispatch; no alternative control semantics is introduced. Its opaque-call
rule consumes local gadget contracts. Unsupported leaves and failed calls remain explicit errors.

`Examples/EncoderPhase/CompleteCaller` now proves the complete actual `preparePhase()` call,
including its original readout, retirement and decoder continuation, for arbitrary entangled
caller input. Both ordered syndrome branches and their incoming unrelated records are retained.
The false branch has exactly the original caller marginal tensored with the vacant arena;
the true branch is explicitly zero. Their weights are `[trace(input), 0]`. For the concrete
two-qubit caller, the final theorem also carries the existing 5-qubit/3300-ns machine certificate.
The previously proved live code-state conclusion remains necessary alongside final execution.

Validation adds 29 clean proof gates and three independent tests, bringing the VM suite to 368.
Lean controls reject changed branch order and dropped zero-weight outcomes, and preserve exact
fuel, lookup and arity errors. Full quantum replay exercises all seven listings under two port
layouts and varied input mass, with per-record caller coherence checked. A decoder read with
no producer fails both audits even when its address lies within the declared record width.

Closed: framed readout/retirement continuation and complete actual call execution in the
explicit caller/port coordinates of the physical adapter. Still open: automatic physical
address binding and source/control assembly, remaining QEC branches, universal compiler SSA
preservation, noisy decoder/correction semantics and guarded resource admission. Control
transport does not provide missing resource proofs for guards or new lowering branches.

### Checked caller declaration charts and relocated calls (2026-09-11)

`SystemPhysicalArena` constructs a contiguous block chart from checked caller identity bounds,
with separate ancilla/data namespaces and arithmetic offsets. Address recovery is injective,
and the chart's selected-bit/Pauli-axis laws agree with the accepted local wire coordinates.
`SystemPhysicalBinding.read_addresses` covers all operands of the original strict physical
reader, including count-dependent spans. Its framed replacement rule transports an existing
local channel contract through the generated chart without requiring another layout assumption.

The ambient identity space is not live physical storage. Program totals bound absolute
identities, whereas a gadget's declared widths describe its footprint. In the new actual
`preparePhase(2)` example, seven ambient identities coexist with a certified peak of five live
qubits: two caller data qubits and three allocated ancillas. The call completes in 3300 ns.
The new example proves the local live preparation, complete thirteen-operation listing, actual
parameterized dispatch, and full caller-framed execution using the existing gadget theorem.
Its live preparation contract also lifts through the declaration-derived chart.

Validation: 39 additional clean proof gates and all 372 independent VM tests pass. Relocation
to base 100,000 leaves live storage unchanged; caller overflow and an undersized callee footprint
both fail admission. Lower decoder and bandwidth capacities fail too, and a one-nanosecond
decoder increase (with consistent timing metadata) exceeds the call span. Quantum replay
checks the complete relocated result, both measurement outcomes, records and caller coherence.

This closes chart construction for an already selected contiguous block. It does not infer
arbitrary source block ownership or establish every native global gate action. Remaining QEC
lowering branches, universal compiler SSA preservation, noisy decoder/correction semantics,
source/control assembly and guarded resource admission still require proofs. No OCaml changes
or universal compiler-correctness claim are part of this addition.

### Native physical action under generated charts (2026-09-11)

`WireObservationNative` proves the native single-site and controlled-gate operator laws under
checked charts. Arbitrary complex one-site matrices include every reset Kraus term; controlled
Pauli gates retain their exact phase, and CNOT is linked to the original addressed `applyMat`.
`SystemNativeChannels` lifts these laws to existing encoder instructions and complete reset
lists by symbolic channel composition. No native operator is defined by the desired transport
equation, and reset outcomes are not replaced by an identity channel.

`SystemNativeInstrument` applies the unchanged strict physical reader's actions to declared
native addresses. It proves full execution transport to the existing framed interpretation,
including measurement outcomes, records, failed leaves, control and lexical calls. Coordinates
and result transport are injective, and inverse transport round-trips exactly. The real
relocated `preparePhase(2)` call now has a complete native-coordinate quantum theorem in
`NativeCaller.complete`; `complete_with_resources` also carries its 5-qubit/3300-ns certificate.
Ambient identity coordinates still do not determine peak live allocation.

Validation: 17 new clean proof gates; all 376 VM tests pass. The new numerical audit exercises
arbitrary complex matrices, nonunitary reset terms, entangled caller coherence, both CNOT
directions and varied physical layouts. Wrong base offsets and exchanged CNOT operands are
detected. Existing full trace and machine-sensitivity audits remain enabled.

Closed: native physical operator/channel correctness under the generated chart for the strict
reader subset, including complete native execution of the relocated call. Still open: arbitrary
source/caller ownership assembly, unsupported QEC lowering branches and universal compiler SSA
preservation, noisy decoder/correction implementation and guarded resource admission. The
general quantum control transport theorem does not settle those resource or source obligations.

### Transfer from local gadget readers to a shared arena (2026-09-11)

`SystemNativeIdentity` gives differently sized local readers a common decidable physical
identity, with a proof that its step is the original native step. It retains actual operands,
phase, measurement destinations and allocation/release distinctions. The source reader remains
unchanged; unsuccessful local decoding cannot pass agreement even if the caller also fails.

`SystemInstrumentAudit` turns Boolean source-occurrence checks into the existing scoped
transport requirements. It respects loop bindings, actual call arguments and absolute call
times; guards conservatively require their body. Call checks need their own opaque contracts.
`SystemNativeAgreement.run_eq` consequently transfers a local body to a shared reader while
keeping the same actual opaque call handler. Calls are not unfolded by this rule. The executable
checker enumerates instantiated loop iterations; it is not automatic symbolic family synthesis.

`SharedArena.complete` transports the existing three-wire gadget theorem to a shared five-wire
ancilla reader, proving the actual complete call and retaining its 5-qubit/3300-ns certificate.
Other checks cover multiple base scopes and an address at 100,000 without Hilbert-space
expansion. Twenty-three new clean proof gates pass, along with all 380 independent VM tests.

The new VM audit admits two disjoint overlapping calls at 8 peak qubits and 3300 ns, rejects
qubit/record aliases and insufficient shared service capacities, and compares complete
record-indexed quantum replay in call order and chronological order. That parallel reordering
comparison is test evidence; the general Lean scheduling-equivalence bridge remains open.

Closed here: checked local-to-shared native body transfer and one complete actual-call use.
Remaining work includes arbitrary caller/family assembly, universal QEC/SSA compiler correctness,
the quantum schedule-order bridge, and outstanding symbolic/guarded scheduling and maintenance
admission. The agreement checker is not a substitute for resource, lifetime or source-code proofs.

## 2026-09-11: actual instrument ordering and record-causal lower bounds

The general indexed scheduling rule now has a branch-sensitive instantiation:
`SystemInstrumentScheduled.scheduled`. It compares actual instrument executions and requires
success plus full-outcome commutation for inverted operation pairs. Equality is up to permutation
of complete outcome states, retaining quantum matrices, records, multiplicities and zero-weight
branches. The older exact-list results remain unchanged. No successful resource check by itself
is used as a quantum commutation proof.

`SystemNativeCommutation.scheduled` connects this theorem to successful reads by the existing
strict native physical adapter. Local physical rules cover separated readouts, disjoint
retirement/readout and ideal services; channel laws are available for other proved commutations.
Complete automatic pair checking for all native gates and preparation actions is still open.
The common scheduling theorem removes the need to reprove the global permutation argument.

`ProtocolCausalBounds.source_lower` derives measurement-to-decoder elapsed work from actual
source records and accepted protocol transitions. It is universal over occurrence-preserving
retimings that respect source named streams and uses machine durations rather than printed
starts. The proof retains a produced record's readiness through arbitrary intervening operations;
it does not accept an independently asserted dependency edge as its only semantic premise.

The fully specified `parallel_readout.sysprog` example has a native quantum scheduling theorem,
canonical resource/SSA/protocol certificates, and a schedule-independent 950-ns lower bound.
Its concrete parallel schedule achieves 950 ns with two qubits. The second chronological event
order reverses public measurement enumeration and passes separate protocol/service controls.
Lean also rejects reduced decoder, classical-bandwidth and qubit capacities for this trace.

Fifty new clean gates pass (including eight generated text-certificate gates). All 384 VM tests
pass, including variants with slower measurement/decoder service and full public-outcome replay.
Bandwidth remains the existing per-request ceiling reservation, not pooled fractional traffic:
two 400-ns single-bit measurements reserve 6 bits/us, since each reserves ceil(1000/400) = 3.

Still open: automatic native-pair and opaque multi-call assembly, remaining universal QEC/SSA
compiler branches, and outstanding symbolic/guarded scheduling and maintenance admission.
The small readout fixture and the global ordering theorem do not establish complete OCaml
compiler correctness or the three paper resource conclusions.

## 2026-09-11: automatic native pair and named-stream quantum proofs

`SystemNativePairs.sound` now supplies commutation for all pairs in the current native identity
alphabet using only valid operands, disjoint full quantum footprints and distinct output records.
`SystemNativeLocality` establishes the underlying gate/reset/retirement/readout laws with the
existing exact physical matrices and channels. The proof accepts entangled caller states and
retains complete public measurement outcomes. Quantum commutation does not waive resource or
call-boundary ownership obligations.

`SystemNativeOrdering.scheduled` uses the existing source named-order certificate to establish
separation for every inversion. A per-occurrence audit ties successful strict native reads to
actual quantum keys and record keys. There is no manually assembled pairwise proof table.
Both the pair and footprint audits explicitly walk touched lists: a control at addresses above
100,000 caught accidental full-namespace enumeration by a generic `Fin` decision instance, which
has been removed. The large pair check and strict-reader check now pass without larger limits.

The persisted, fully specified `parallel_calls.sysprog` has a checked 26-operation source expansion,
native quantum reordering theorem, and the canonical **8-qubit/3300-ns** resource certificate.
It contains two simultaneous parameterized preparation calls. The reordering theorem compares
their expanded call order with chronological execution; complete opaque source-call functional
assembly is not inferred from this theorem alone.

Thirty-six new clean gates pass (28 explicit, eight generated), and all 388 VM tests pass.
The independent quantum audit covers 121 disjoint native operation pairs on an entangled input
and detects shared-wire/shared-record counterexamples. Existing machine-capacity and protocol
mutation tests remain active. New native support still does not include every QEC/SysProg branch:
general source-call assembly, universal remaining QEC/SSA correctness, and outstanding guarded
scheduling and maintenance admission remain unfinished.

## 2026-09-11: native structured-to-scheduled execution bridge

`SystemInstrumentExpansion` now connects the existing structured executor to accepted canonical
materialization, with explicit syntax-depth/call-fuel limits, lexical environments and offsets.
Successful expanded leaves prevent error-order changes during reassociation. The local premise
is scalar substitution compatibility, not whole-program or whole-gadget correctness.
`SystemScalarSubstitution` and `SystemNativeSubstitution` prove that premise for the actual strict
native reader, including inclusive ranges, count-sized allocation/release operands, record
addresses and annotations. Unsupported reads remain unsupported. No control interpreter or
alternative operation normalizer is introduced.

`SystemNativeExpansion.scheduled` combines this with automatic named-stream reordering. The
previous simultaneous-call fixture now has an actual structured-execution theorem as well as
its 8-qubit/3300-ns certificate. The new nested-loop/call fixture deliberately shadows `lane`
across caller and callee scopes and obtains a full canonical 28-operation resource certificate:
**5 peak qubits, 4600 ns concrete upper bound**, with a separate **2300 ns schedule-independent
lower bound** from quantum dependencies and the measurement-to-decoder edge. These bounds are
not asserted equal or optimal. Source ownership, service envelopes, SSA and explicit retirement
are checked independently of quantum ordering.

Thirty-four new clean gates pass (26 explicit, eight generated); all 393 VM tests pass. Six
latency variants change runtime, and reductions in every used capacity are rejected. The new
VM tests retain the initially invalid gate/routing overlap, plus missing routes/releases,
wrong counts, premature decoding, aliased call operands and colliding records. Integer bandwidth
reservations continue to use per-operation upward rounding, stated explicitly in the example.

Remaining: opaque local-contract functional assembly without flattening entire callers, native
support for the remaining quantum branches, universal QEC/source-code and SSA compiler
correctness, and general guarded/symbolic scheduling and positive idle-maintenance admission.
This bridge proves accepted finite native executions; it does not prove the entire OCaml
compiler or the three paper resource conclusions.

## 2026-09-11: successful opaque functional contracts and automatic lookup

`SystemInstrumentSummary` exports complete successful branch lists from the actual lexical
dispatcher. Its non-vacuity rule rules out contracts for errors. `SystemGadgetSummary` reuses
coherent-block framing and native address transport to lift local output contracts into caller
space; agreement with the common reader is checked on the local body. The generalized
`SystemPreparationReadout.suffix` preserves arbitrary return records and explicit retirement.

The two actual preparation instances now have local full-output contracts, including their
source-correct live density. `OpaqueParallelCaller` composes those contracts without inspecting
the callee instructions in its caller proof. `SystemGadgetRegistry` packages named acceptance
predicates, output families and successful proofs; the existing source audit automatically
resolves call occurrences. `AutomaticGadgetSummaries.complete` connects the resulting full
matrix/record output to the canonical **8-qubit / 3300-ns** chronological certificate. All four
public outcomes remain, with weights `[input trace, 0, 0, 0]`; no branch is dropped to simplify
the composition. Resource, ownership, SSA and retirement obligations remain the separate
canonical certificates over the same source and trace.

Thirty-five new explicit clean gates pass; all 395 VM tests pass. Independent instruction replay
matches the opaque summaries for entangled/coherent inputs of mass 0, 1 and 2.75, retaining all
public outcome keys. Wrong return records and missing retirement are detected. Missing contract
entries, wrong actuals/arity and insufficient executable fuel have Lean rejection controls.

The optional guarded quantum theorem preserves the entry-time record test, but does not certify
guarded resource scheduling. Registry entries may carry arbitrary argument-family proofs;
only the two concrete placement/return instances are established here. Concrete registry walks
still enumerate caller loops, and the chronological resource/ordering proof still materializes
the trace. Scalable symbolic assembly, arbitrary family synthesis, remaining universal QEC/SSA
compiler correctness, unsupported quantum branches and general positive idle-maintenance
admission remain open. This is not a proof of the three paper resource conclusions.

### Bounded decoder jobs for positive maintenance (2026-09-11)

An actual compiler defect was reproduced: five two-check maintenance rounds were combined
into a single 2000 ns decoder job reading ten bits. That needs 5 bits/us and cannot be admitted
on a 2 bits/us machine at any start time. `Rules2.maintain_block` now partitions whole rounds
using floor(floor(bandwidth * latency / 1000) / checkCount), retaining symbolic counts, partial
tails, distinct record slices and explicit retirement. Production program and gadget contexts
receive the authored bandwidth. Impossible full-round jobs and integer overflow are refused.

`DecodeBatching` proves capacity sufficiency, necessity/maximality, zero-capacity refusal,
exactly-one batch per source round and record, and equality with emitted arithmetic. No VM
result is used as a proof premise. `IdleMaintenance/BoundedDecode*` certifies the actual helper
output and scheduler output, including standard resource/SSA/service/retirement checks and
ideal stabilization against the existing [[4,2,2]] source declaration. The VM independently
observes 44500 ns before scheduling and 40500 ns after scheduling, both at five physical qubits.
The latter is an upper bound, not a proof of optimality. Quantum preservation is conditional
on codespace membership and does not assert noisy fault correction.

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

`SystemDecode` supplies a generic local source-link validator and proves the canonical atomic
operation correct for arbitrary source band/round expressions under its stated premises.
The result fixes every input key, namespace and round count, uses the existing executable
physical leaf, and reuses protocol readiness and integer-bandwidth proofs. It does not use
resource admission as a substitute for source linkage. The VM deliberately accepts a
resource-valid dropped-classical-bit mutation that the source-linked Lean checker rejects.

`IdleMaintenance/AtomicDecodeOptimal` connects the actual compiler scheduler output to the
same input instruction occurrences. Its concrete upper bound is 4000 ns / four qubits; the
existing general work theorem proves every independently admitted schedule of those occurrences
needs at least 4000 ns, with a four-qubit storage floor. Classical work, not emitted starts,
determines the time lower bound. The source operation is the compiler helper input; this is not
a universal QEC parser/compiler theorem or a paper audit conclusion. Full validation passes
407 VM tests and the OCaml regression suite.


### Opaque alternatives with a shared service envelope (2026-09-11)

`QParamSpecSys/AlternativeServices.lean` adds symbolic families of locally certified service
implementations. Each family exposes one full-window reservation. The binary constructor derives
its profile by taking the maximum independently on all six service axes; simultaneous calls add
those profiles. The generic machine theorem proves admission for every selection across a list
of calls from a single envelope admission, retaining exact occurrence accounting, valid durations
and an independently proved qubit bound. It reuses the canonical machine checker.

`IdleMaintenance/AlternativeContracts.lean` instantiates the rules using both actual compiler
schedules of atomic decoding. The 4000 ns implementation keeps its opaque 6000 ns reservation.
Both implementations have the same complete quantum/record execution. Lean controls distinguish
alternative maximum from concurrent sum and reject overlapping borrowed data even when service
capacity is available. The VM separately wraps both real files as gadgets, verifies their full
reservations, rejects reclaiming the fast implementation's unused tail without extra bandwidth,
and rejects overlapping calls on the same data. All 410 VM tests pass.

This is a reusable service component for guarded contracts, not guarded source admission itself.
It neither defines selector-evaluation cost nor proves the selected implementation is the branch
chosen by a particular source guard. Those source/control links, selector resource costs, local
memory/protocol return contracts and whole-call ownership remain required. Envelope maxima are
upper reservations and must not be used as lower-bound work. No runtime guard was silently made
free or enabled in the production VM.

### Source-executed branch traces and opaque physical summaries (2026-09-11)

`SystemInstrumentTrace` logs reached primitive instructions in the existing executor, retaining
their lexical environments and scope offsets. Its generic projection theorem preserves complete
quantum/record outcomes and errors through every SysProg constructor, including nested calls and
runtime guards. Its success theorem prevents an execution-equivalence statement from hiding an
error. Local trace summaries extend to arbitrary caller histories and export into the existing
successful summary and gadget registry interfaces. Guard summaries select using entry records;
skipped branches remain a single unchanged state.

The parsed `GuardedInstrument` fixtures have exact kernel-checked branch traces. A physical pulse
family proves its local matrix action and trace; a wrapper reuses the pulse contract, and the real
guarded caller's loop is then checked by the existing registry using only the wrapper contract.
The cached caller projects to the original physical execution for arbitrary input matrices,
records and histories. The independent audit checks the same start sequences, zero-weight
outcomes, scope isolation and preservation of prior caller history.

These trace contracts are a source/control component, not a guarded resource certificate. They
log primitives only: selector evaluation is not charged by logging, and opaque reservation tails
must still come from gadget resource contracts. Integration with selector costs, alternative
service envelopes, conditional lifetime/readiness contracts and source QEC correctness remains
required. No production guard admission or universal compiler theorem is claimed.

### Emitted guard selector costs (2026-09-11)

R2 now places a classical-only, empty-target `pauli_frame_update` before each retained guard,
using the entry selector bands. It advances the clock by the machine's existing frame latency
before lowering the body. Thus skipping a guard no longer removes selector-read cost. This uses
the provisional model that classical guard evaluation has the frame-service latency; it does
not introduce another machine parameter. The existing resource checker already charges those
record reads and requires their decoder completion. The strict physical interpreter now admits
only the empty-target identity instance; unsupported nonempty frames remain refused there.

`SystemGuardRead` proves that the added operation preserves quantum data and record values,
retains the source grouped-parity decision, remains in a skipped execution's trace, and has the
machine-sensitive inequality `selector_bits * 1000 ≤ bandwidth * frame_latency`. Its input
readiness theorem applies to both classical record namespaces. The existing native substitution,
quantum agreement and commutation modules pass after the adapter extension.

The compiler-exported `GuardedInstrument/guard_read` example has a 500 ns / 2 bits/us selector
service. Both explicit path artifacts have canonical Lean resource certificates, and independent
VM runs report two qubits with 4500 ns when skipped or 6500 ns when taken. Quantum audit connects
the real guarded interpreter's branch events to those artifacts. General guarded source admission
still needs selector dependency fences, conditional ownership/SSA return contracts and opaque
reservation composition; path certificates are not a substitute for those obligations.

### Source-linked selector dependency floors (2026-09-11)

`SystemScheduleFloor` checks primitive starts and opaque call entries against selector completion,
using `SystemInstrumentAudit`. Its generic nested-call theorem follows from nonnegative relative
timestamps and does not open callee implementations at caller proof sites. Its symbolic origin
rule handles arbitrary loop counts and nested bodies. Accepted checks preserve the original
executor's quantum outcomes and errors. With an explicit successful physical-execution premise,
the local trace is proved to respect the floor while retaining arbitrary earlier caller history.

`GuardedInstrument/DependencyFloor` binds these rules to the actual parsed compiler example and
its machine latency. The independent `ftq_vm.guard_dependencies` audit detects the prior mutation
that fit all capacities while violating selector completion. It also rejects early opaque call
entries, validates selector-service records and caches checks of repeated gadget instances.
This supplies the missing dependency component; it is not yet a combined guarded admission or
automatic optimal-scheduling theorem. Conditional lifetime/SSA returns, service reservations and
source QEC correctness remain required beside it.

### Source-linked guarded resource paths and exact returns

`SystemInstrumentPaths` proves that every successful output of the actual traced executor follows
a conservative source path language, through all SysProg constructors. The language is a predicate;
opaque gadget summaries can export a local path contract without enumerating whole-caller paths.
Scoped reification retains all instruction fields and uses canonical closed substitution. Local
continuations consume the selected branch's exact lifetime/protocol outputs via the existing
`ExecutionComposition.sequential`; no join discards SSA history or invents available records.

`GuardedInstrument/BranchResources.complete_guarded_program_spec` closes the resource bridge for
the compiler-helper `guard_read.sysprog`. It binds the original file's machine, budget and register
declarations, proves physical success for every input matrix/record state, and supplies a canonical
machine certificate with at most two qubits and 6500 ns for every actual output branch. Selector
cost and dependency are established separately for that same parsed body. This is a concrete upper
bound, not an optimality theorem or a proof of all QEC lowering branches.

`BranchReturnSafety` adds hand-calculated conditional allocation/retirement snapshots and rejects
skipped allocation, leaked ancillas, unavailable decoded records and forgotten branch-local writes.
The independent `ftq_vm.guard_paths` command checks dependencies and executes each dynamic path
with the canonical VM, including guards inside loops and nested callees. Each reached occurrence
has a separate decision, lexical scope and absolute offset. Excessive path counts are explicitly
refused. This bounded reference oracle complements the predicate-based proof interface; it is not
the production solution for large paper programs.

Validation: 55 new Lean proof gates pass, including the two allocation snapshot certificates;
the full VM suite passes 434 tests. Machine mutations cover qubit count, gate and decoder capacity,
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

`SystemPathChoices` proves relational decomposition and construction of loop paths for arbitrary
lengths, including different choices at repeated occurrences, and composes their scoped
reifications. `SystemInstrumentSuccess` lifts successful leaf and opaque dispatcher contracts
through the existing Boolean source checker. `SystemPhysicalSuccess` discharges accepted physical
leaves for arbitrary wire counts. These are successful-output theorems, not quantum conservation
or fault-correction theorems.

`GuardedInstrument/DynamicPaths.complete_loop_resource_spec` connects the hand-authored two-trip
guarded loop to the original machine/spec declarations, proves physical success for every input
matrix, and certifies every resulting branch at two qubits and at most 3900 ns. All four path
snapshots have canonical resource certificates. This machine changes gate, measurement, decoder
and selector latencies to 150/500/1500/250 ns and classical/routing bandwidth to 4/3 per microsecond.
The nested-wrapper audit has the same 3750/3900 ns physical completions but reserves through
4000 ns on every path; shared quantum footprints and competing reserved services are rejected.

Validation: 53 new Lean gates and the full 438-test VM suite pass. Independent physical quantum
execution with an entangled spectator produces four outcomes whose scoped instruction traces
match the dynamic audit paths. Automatic construction of whole-caller resource families from
local branch contracts and opaque service envelopes is still required; this work does not prove
universal QEC lowering/SSA correctness or optimize the compiler's guarded schedules.

### Fixed interfaces for guarded gadgets

`GuardedCallInterface` now combines the canonical local lifetime/protocol implementation with
one borrowed-port set, private identity set/slot count and service envelope for every alternative.
Prefix snapshots and completed returns reuse `CallMemoryRefinement` and `CallMemoryReturn`.
The service export uses exactly the same operations as the local execution certificate. Branch
returns remain exact: optional output leases and historical record writes are not unioned.

The reference VM audit discovers one interface across all paths of each dynamic call before
performing resource admission. It reserves the authored gadget qubit budget minus its whole
borrowed interface as private capacity, including skipped alternatives. Every path is then rerun
through the canonical VM with the same interface. This closes the branch-dependent undercount
where an unused data port or skipped preparation previously disappeared from a call reservation.
The audit is still bounded exhaustive testing, not a scalable proof-synthesis algorithm.

`GuardedInstrument/FixedInterfaces` checks the actual parsed wrapper branches and authored gadget
specifications. It proves full-window quantum exclusion, private-slot protection, exact returns,
and parallel machine admission for all alternatives. The parallel case requires 8 bits/us and
fails reservation admission at 4 bits/us. The independent private-allocation fixture physically
uses two qubits on its all-skipped path but reserves three through 6000 ns; active paths retire
their actual ancillas and keep that same opaque reservation.

Validation: 24 new Lean gates and all 440 VM tests pass. Automatic whole-caller assembly from
these local guarded contracts, optimized guarded scheduling and universal QEC/SSA correctness
remain required. These results do not establish complete paper resource theorems.

### Structural guarded lifetime/protocol assembly

`GuardedStateAssembly.Plan` indexes compositional proof obligations by the actual SysProg syntax,
scope, origin and complete input/output state predicates. Its soundness theorem covers primitives,
sequencing, guards, arbitrary loops and opaque calls. Each accepted path is assembled from existing
local execution certificates. No whole-path lifetime/protocol interpreter is a premise of the
composition rule, and no returned record history or readiness capability is discarded at a join.
Both alternatives must establish the continuation's assertion. Counted loops reuse a universally
quantified body proof and an explicit boundary invariant, rather than enumerating Boolean traces.
The canonical root closure rule still requires support, factory, final-state and machine admission.

`GuardedInstrument/SymbolicStateLoop` proves a complete parsed measurement/decode/guarded-loop
program's lifetime/protocol execution for every natural loop count. The source has one data qubit,
500 ns measurement, 1500 ns decoding, 250 ns selector reads, 150 ns H gates and 700 ns iteration
period. Its invariant preserves the actual lease and exact decoded record. Every actual physical
outcome receives a composed execution certificate; success is established for arbitrary input
matrices, not assumed. Machine and program declarations are linked to the authored example.

Validation of the state-composition stage: 29 new Lean gates and 444 VM tests pass. Independent
audits check 0/1/3/6 iterations and mutate gate latency, selector bandwidth/duration and decoder
latency. The extension below supplies the arbitrary-count capacity and runtime proofs for this
example; invariant inference and universal QEC/SSA compiler refinement remain separate tasks.

### Joining symbolic state and service proofs

`SystemPathReification.unique` proves exact operation-list agreement for independent canonical
reifications of a scoped event trace. Closure is required under both finite environments, and
the proof covers all scalar payloads, workspace/consumption fields, ports and record bands.
`GuardedServiceAssembly` uses this theorem to join existing state proofs with source-linked
service implementations. Sequential service composition and root closure reuse the canonical
reservation and resource checkers. Support, factory obligations, positive service durations,
qubit capacity and every service axis remain mandatory. Checked envelopes also bound completion.

`GuardedInstrument/SymbolicServiceLoop` now certifies every branch of the actual source for every
natural iteration count at one qubit and at most `2000 + 700*n` ns. A single iteration contract
is translated and composed; no whole-loop Boolean assignment enumeration appears in the proof.
The final three-iteration theorem includes the original file's machine and program specification
and actual successful physical execution for arbitrary matrices. The proof does not assume a
successful run or accept an error result as evidence.

The same local construction records exact classical transfer volume `n + 2`, including selector
reads on skipped branches. The lower-bound theorem ranges over every independently admitted
retiming/reordering, with arbitrary capacity supply, and establishes one required data qubit and
`(n + 2)*1000 <= classical_bandwidth * finish_ns`. It is a bandwidth floor, not a tight critical-path
claim. VM audits additionally accept distinct schedules completing in 3800, 3200 and 2900 ns
while retaining identical traffic, so the authored upper bound is not confused with optimality.

Validation: 32 new Lean gates and all 445 VM tests pass. Remaining infrastructure work includes
general overlapping opaque-call assembly, automatic invariant/schedule synthesis and universal
QEC/SSA compiler refinement. No complete paper resource theorem is claimed.

### Overlapping guarded source paths and local state composition

`GuardedScheduledResources.parallelServices` composes overlapping opaque reservations by adding
their complete service profiles. Its `certify` rule joins an execution proof for an indexed
schedule to service proofs for the exact scoped source path, using reification uniqueness and
the schedule's occurrence permutation. It reuses `ExecutionComposition.verified` and the
canonical machine checker. Completion transfers through the same permutation. Neither quantum
commutation nor opaque call-memory admission is inferred from this resource certificate.

`InterleavingMerge` constructs the order-preserving weave required by canonical parallel
lifetime/protocol composition using the existing stable-merge implementation. Its generic
theorems establish occurrence preservation and chronological output for chronological local
plans. This is ordering assembly at fixed timestamps, not a retiming or optimality theorem.

`GuardedInstrument/ParallelCalls` exercises these rules on two fully overlapping opaque gadgets,
each with measurement, decoding, a charged selector and an optional gate. Local branch proofs
supply exact return states; the caller derives global runs without reevaluating them. Every
actual successful source outcome obtains a two-qubit/2400-ns scheduled resource certificate.
Authored machine/gadget/program fields, full-window borrowed locks, named-order preservation,
operand declarations and output SSA are checked. Arbitrary admitted schedules satisfy separate
two-qubit, decoder-work and classical-transfer lower bounds, with arbitrary capacity supply.

Independent VM validation covers all four paths, undersupplied machines, forbidden caller reuse,
and a serialized 4800-ns schedule with half the relevant service capacities. An independent
quantum audit checks source/interleaved outcome agreement with an entangled spectator; the
general Lean guarded-call commutation proof remains open. All 36 new Lean gates and all 450 VM
tests pass. These changes
do not establish universal OCaml lowering acceptance or universal QEC/SSA compiler correctness.

### Full-outcome quantum composition across guards

`SystemGuardCommutation` now proves the missing general rule for crossing a guard boundary:
the other computation must preserve the original selector on every outcome and commute with
the guard body. Double guards require stability in both directions. A skipped body contributes
exactly one unchanged outcome. The algebra preserves full quantum/record states, multiplicity
and errors; source sequencing and counted-loop lifting additionally require successful local
contracts so reassociation cannot change the first error. `run_independent` and
`execute_independent` cover every source constructor, including scoped calls and nested guards,
without enumerating paths or reopening a proved callee.

`SystemGuardLocality` discharges selector stability from actual preserved record footprints.
Grouped XOR/conjunction selectors are unchanged. Physical measurement/channel commutation
uses the existing operators, with distinct writes and explicit matrix commutation. A proved
counterexample demonstrates that a selector writer can change two retained outcomes into three;
quantum disjointness or conservation of total probability alone would not justify the swap.

`GuardedInstrument/ParallelQuantum.execution_equal` proves exact executor-result equality
between the parsed opaque parallel-call example and its parsed interleaved implementation,
for arbitrary input records and two-qubit matrices. Both files are tied to the same canonical
scheduled resource operations, including all fields and times, with a two-qubit/2400-ns bound.
The source's opaque reservations remain covered by the existing call-memory proof. Independent
VM audits admit the interleaved text and compare complete quantum outcomes with spectator wires.
These general conditional rules and the concrete instance do not prove automatic contract
inference or universal acceptance/correctness of the OCaml QEC/SSA compiler.

Validation: all 47 new Lean gates and all 452 VM tests pass. The quantum audit supplies no
premise to the Lean execution-equality or resource theorems.

### Source-linked R2 guard service and scheduling validation

The compiler retains empty parity groups but omits their statically empty data transfers.
The older `SystemGuardRead.source_guard` required identical service and predicate bands;
`SystemGuardValidation` now validates this actual compiler boundary without that restriction.
It reuses SystemSelectors for grouped source parity, SystemGuardRead for the canonical ideal
identity service, IdentityTransport.record_count for payload accounting, and SystemScheduleFloor
for body ordering. The check excludes hidden targets, writes, workspace, consumption and adaptive
annotations by validating the entire service operation, and requires every source selector key
in the ordered transfer. Quantum equality preserves full outcome lists and errors. A local body
StepContract lifts once across the boundary; it is not supplied by resource admission.

The scheduled check adds positive service duration and an earliest-start check on the real body,
including opaque call entries. Its theorem places all successful nested body events after the
selector finish. Machine bandwidth/capacity, protocol readiness and ownership remain the existing
canonical checks. Thus quantum identity of the service cannot erase its latency or traffic.

The OCaml `guard_read` regression exports the exact input QEC guard through Lean_export as well
as the emitted SysProg. `Examples/GuardedInstrument/GuardValidation.lean` checks the actual parsed
boundary against that exported AST and independently validates its child decode. Its complete
program theorem proves physical success for arbitrary input matrices/records, the declared
machine binding, selector dependency, and all outcome resource certificates within the printed
2-qubit/6500-ns budget, reusing BranchResources' local proofs. Independent VM execution has 4500-ns
physical paths; the resource audit also covers the impossible 6500-ns syntactic path. This is a
conservative upper bound, not an optimality or schedule-independent lower-bound claim.

Mutation audits distinguish source correctness from resource validity: removing the empty group
keeps the same transfer and passes the VM resource audit but fails Lean's source-linked check.
Tests also vary selector latency and classical bandwidth, preserve spectator quantum states, and
reject missing transfers, incomplete decoding, zero duration and premature body/call starts.
All 35 new Lean gates, 456 VM tests and the compiler regression suite pass. SysProg bytes and
whitespace-normalized QEC AST exports were compared with the checked fixtures.

Remaining boundary: these are local translation-validation rules and an actual helper-generated
instance. Exporter/source-target association, arbitrary contextual lowering and complete universal
OCaml SSA preservation are not certified by this extension. It does not establish universal
compiler correctness or any complete paper resource conclusion.

### Automatic potential-history coverage for guarded SSA

SystemPotentialSSA connects historical uniqueness to the actual source executor. Every runtime
path is a sublist of a single potential history containing all source guard bodies. Exact Reifies
witnesses restrict to subtraces, and the existing WholeTraceSSA check transfers by sublist; retired
allocation identities and every workspace identity remain included. Existing compositional/cursor
proofs can establish potential-history uniqueness once. This is a static uniqueness argument:
it cannot be used to execute a union of branch-local ownership or protocol states.

The automatic call-table construction uses the same lexical argument evaluation and call fuel as
SystemInstrument.execute. `execution_covers` supplies call coverage without externally asserted
child source/service expansions or per-branch proof tables. `execution_checked` exports exact
reified successful histories and allocation/record uniqueness. Its local-summary counterpart is
available when the caller should treat a child as opaque. Failure to execute is not a resource
or success certificate, and initial caller histories require their own freshness composition.

Examples/GuardedInstrument/PotentialSSA.complete_ssa discharges success as well as SSA for all
natural iteration counts on the parsed nested_ssa.sysprog. One two-record batch frame proves
uniqueness for the 8*n potential operations and all 2^(2*n) guard assignments. It reuses existing
CompositionalSSA.loop_checked rather than introducing another uniqueness or cursor semantics.
The independent static VM audit covers a 100,000-operation instance without enumerating paths;
small full VM audits separately check all machine/resource obligations. All 22 new proof gates
and 465 VM tests pass, including retired factory/ancilla and lexical-scope mutation controls.

Remaining universal compiler boundary: potential coverage does not prove that Rules2 always
emits fresh frames or a source-correct quantum implementation for every QEC lowering branch.
The new theorem universally validates covered output histories, and the arbitrary-n example
establishes its own premises; it is not universal OCaml compiler acceptance/correctness.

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

`SystemPrepPlus` reuses QecScalarScope evaluation congruence, SystemInstrument loops and the
strict SystemPhysicalInstrument reader. Its local validator checks the actual H body, physical
namespace, bound, scope and machine period, including simplified source widths. The general
theorems expose each physical address and inherited timestamp and give exact quantum execution;
separate success lemmas rule out treating equal failures as successful preparation.

`Examples/PrepPlusScope/Certificate.lean` links this rule to the actual exported QEC text and
compiler output for every value of the prefix parameter. Three authored machine configurations
also receive full canonical whole-program resource certificates at the printed witness:
5 qubits with 2250, 1140 and 3620 ns. These are scheduled upper bounds. The allocation mapping,
source quantum contracts for other lowering rules, universal SSA frame construction and
optimal/all-schedule conclusions are not replaced by the preparation boundary theorem.

Validation: 22 new explicit proof gates and three complete canonical resource certificates
pass the targeted Lean build; the isolated OCaml regression suite and final export test pass;
the independent VM suite passes all 470 tests. No new axioms or admitted proofs are used.

### Maintenance decoder and round binder scope (2026-09-11)

The same capture class affected positive maintenance. In particular, using `rv_maint_decode`
as the original round count made the old generated decoder loop evaluate its first batch as
zero rounds instead of two. An inherited address or clock named `rv_maint_round` could also be
captured by the extraction loop. `maintain_block` now selects both binders outside the source
scope and inherited expressions, using the same fresh-name helper as physical preparation.

`SystemDecodeBatchScope` connects actual generated size, count, record and clock expressions
to the existing IndexScope, RangeEncoding and DecodeBatching proofs. Every original record
belongs to exactly one batch for all natural round counts. The actual operation's bandwidth,
decoder-slot count, duration and successful ideal identity are proved separately; temporal
slot separation makes the one-decoder local schedule explicit. Protocol readiness, the rest
of the extraction circuit and concurrent traffic remain canonical admission obligations.

The new MaintenanceScope examples parse actual R2 helper output. Their original-record theorem
is symbolic; the three whole-program resource certificates use the printed five-round witness
and prove 5-qubit upper bounds of 44500, 46000 and 44500 ns on different decoder machines.
The independent VM suite tests the real records and timings, all used capacity axes and the
ideal syndrome instrument on an erroneous input. It deliberately distinguishes an unused
shadow that preserves execution from a capture that changes operands: VM admission does not
replace the compiler's stricter no-shadowing scope policy.

These are compiler-owned maintenance rounds, not permission to batch arbitrary atomic source
decodes. Other generated loop sites and the universal source-linked quantum/SSA compiler
theorem remain work to complete; local decoder coverage is not such a universal theorem.

Validation: all 19 new explicit proof gates and three complete resource certificates pass
the final targeted Lean build (4221 jobs). The isolated OCaml suite and all 475 VM tests pass.
The strengthened five-test maintenance audit also checks the hand-derived eigenvalues
+1 for XXXX and -1 for ZZZZ and unchanged data density before comparing machine variants.

### Allocation presence and deferred retirement scope (2026-09-11)

R2 now chooses fresh allocation and atomic-decoder presence binders. Retirement
recognizes the zero-or-one allocation shape and binder independence, rather than a
particular generated name. Renamed wrappers therefore retain their allocation through
the final enclosing use. Release binders avoid both caller scope and inherited operands.
Ordinary repeated or captured allocation loops are not treated as optional requests.

SystemPresence proves exact zero-or-one execution, matching allocation/release keys,
inherited timestamps and payload-dependent preparation bandwidth. PresenceScope parses
actual compiler output and certifies both 3-qubit, 1375-ns witnesses. Its symbolic
retirement-time theorem covers all positive counts. This is not a universal proof of
the entire lifetime insertion pass or of quantum QEC-to-system compilation.

Validation: 15 explicit new Lean gates and two canonical resource certificates pass
(4036 build jobs); the final isolated OCaml suite and all 478 VM tests pass. VM mutation
controls reject captured payloads, early releases and insufficient preparation bandwidth.

### Repeated magic request scope (2026-09-11)

The generated factory-draw binder now avoids the caller's scalar scope and the actual
output base, count, entry clock and private allocation cursor. A source `rv_m` formerly
became the draw index inside inherited workspace/time expressions. This could allocate
workspace over outputs or start a draw before output preparation completed. The direct
regression also covers nonzero inherited output/workspace bases without whole-file scope.

SystemMagicScope reuses IndexScope and SystemSites for arbitrary-width stride transport,
private identity separation and serial service windows. MagicScope parses actual compiler
outputs; its T address, workspace, return and time theorems quantify over the original
parameter and draw index. Explicit factory-slot and workspace preparation-bandwidth
lemmas use the authored timing. Canonical certificates prove all machine/lifetime/SSA
obligations for three printed witnesses: 5 qubits/2500 ns, 5 qubits/6100 ns and
11 qubits/3700 ns. These are concrete scheduled upper bounds, not global optimality claims.

The independent VM varies counts and factory latencies, tests both T and CCZ outputs,
checks immediate workspace retirement, and rejects capture, missing retirement and
insufficient qubit, factory, gate, decoder, classical, routing or ancilla capacity.
In particular two workspace qubits over 500 ns require 4 qubits/us, even though the
initial three-output preparation only requires 3 qubits/us.

Validation: 15 explicit new proof gates and three whole-program certificates pass the
final targeted Lean build (4037 jobs), the complete isolated OCaml regression suite
passes, and all 481 VM tests pass. These proofs do not establish factory output-state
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

SystemWrapperScope reuses IndexScope and SystemPathReification.operation_congr.
Its scope condition implies equality of the entire canonical materialized operation,
including absolute time and every resource/protocol field. A structural body check
lifts this equality to all local leaves without unrolling loops or opening callees.
Opaque calls still need their existing local contracts; the leaf inventory does not
silently replace a callee proof. Binary wrapper execution retains all outcomes and
errors of arbitrary nested bodies, with the body evaluated under the explicit binder.

Eleven IdleScope SysProg fixtures come from the real R2 maintenance helper. They
cover five colliding source names, data exclusions, symbolic encoded families and
individual encoded blocks. Three complete canonical certificates prove 9 qubits /
9700 ns, 10 qubits / 23400 ns and 6 qubits / 10700 ns. The first fixture additionally
proves body freshness and complete leaf preservation for arbitrary scalar bindings.
They are local lowering fixtures, not full QEC source correspondence proofs.

The VM checks exact active data ports and records, zero/nonzero counts, retirement,
and used machine limits. Its two-round mutation control avoids the accidental equality
between a one-round count and patch index 1. A separate audit checks 2*n syndrome bits
per 2000 ns against n bits/us and rejects n-1 bits/us for n=1,2,3. The compiler test
also checks logical frame selection, non-gate metadata and a 100000-node sequence.

Validation: 15 explicit new Lean gates and three canonical resource certificates pass
the targeted build (4241 jobs); the complete isolated OCaml regression suite passes.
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
record addresses and fails decoder admission. The FourTwoTwo and Steane three-round
programs have complete source-linked extraction and resource certificates for 5 qubits /
25100 ns and 8 qubits / 72800 ns. The existing SignedExtraction branch theorem supplies
the full recognized-check outcome instrument relative to the declared source checks.

The actual FourTwoTwo loop additionally has a symbolic execution theorem for all original
round counts and arbitrary gadget-call semantics. Each iteration calls surfaceRound with
record base n+2*i and the machine-derived time offset, without opening the gadget. This
is the compositional boundary for reusing a gadget proof across iterations; it is not
a universal theorem for the entire OCaml executable or all source programs. Surgery
has a direct nonzero-address/clock regression here, not a new whole-source quantum proof.

The independent sparse quantum audit verifies a nontrivial FourTwoTwo syndrome and all
eight Steane projector branches, including signs, probabilities and repeated records.
Its expected states are derived directly from the source X-check rows; deleting one
CNOT changes the instrument. Resource/record tests also cover zero and larger round
counts, retirement and decoder payload-dependent bandwidth on both machines.

Validation: six explicit new example gates and both complete source-linked/resource
certificate bundles pass the final targeted Lean build (4083 jobs). The complete isolated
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

SystemGuardOptional proves successful physical identity, the exact emitted/absent
trace, fresh original record identities, and payload/latency bandwidth. Its prefix
composition rule accepts arbitrary continuations. It does not erase service traces
or discharge protocol readiness from quantum identity.

GuardEmpty uses two actual helper outputs with frame latencies of 500 and 1500 ns.
The first parameter deliberately collides with the generated wrapper's preferred
name. The exact serialized source has groups c[0,n) and c[1,2); the boundary proof
preserves this predicate for every n and every matrix/record state. Its decoder
child has an independent source-linked proof. The manually supplied measurement
prefix means these are helper-lowering certificates, not whole-QEC compiler proofs.

Four canonical path certificates give 3-qubit upper bounds with times 5500/7500 ns
and 6500/8500 ns for skipped/taken paths. BranchCertificate connects the original
retained n=2 guard's actual physical traces to those certificates, including the
loop-local environment, authored machine/specification, successful execution and
selector completion fence. This is a concrete scheduled upper bound, not a lower
bound over all schedules.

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

Validation: the final targeted Lean build passes all 4250 jobs, with 28 explicit new
gates and four resource certificate bundles. The full isolated OCaml suite and all
494 VM tests pass; the final completion-order mutation passes the focused VM run.
No new proof uses admissions or nonstandard axioms.

### Overlapping selector groups: strict local transfers and shared timing headers

The remaining static-overlap guard defect is addressed. R2 now merges constant bands
only when a sorted interval check proves that their record identities are disjoint.
Different record namespaces remain distinct; touching intervals are disjoint; an
unknown base or unsafe integer endpoint arithmetic cannot prove disjointness. Other
fixed groups become singleton transfers at the same selector timestamp. The original
predicate groups and repeated record occurrences are unchanged. Symbolic empty groups
continue to use the already-proved optional wrappers. Disjointness scans intervals,
not records; the regression checks 100000 bands carrying 100 million record occurrences.

SystemGuardTransfers proves local successful read-prefix composition for arbitrary
continuations, exact scoped path-prefix assembly, preservation of all traffic, and
that machine admission bounds the sum of per-transfer rates at the shared start.
No proof assumes that overlapping groups have a globally duplicate-free flattened
record list. GuardOverlap proves the original predicate for every caller base b and
every matrix/record state, and separately proves that the old merged read is invalid.
The decoder child is linked to its actual exported QEC instruction.

Four canonical example path certificates have peak 4 qubits. With 400-ns selector
latency and 1500-ns decoder latency, skipped/taken completion is 4700/6200 ns; with
1800-ns selector latency and 3200-ns decoder latency, it is 7800/11000 ns. Actual
selector loads are respectively 8 and 3 bits/us. The retained symbolic source program
has a successful all-outcome resource theorem on its authored machine at b=1, using
the generic path-prefix rule and existing canonical execution/resource certificates.
The selector-completion dependency is checked as well as resource capacities.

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

Validation: 26 explicit new proof gates and four resource bundles pass the final
4249-job targeted Lean build. The complete isolated OCaml suite passes after the
last relocation-origin correction. All 498 VM tests pass, and the final regenerated
artifacts pass the focused four-test audit. No new proof uses admissions or nonstandard
axioms.


## Guard-prefix assembly checkpoint (2026-09-11)

`SystemGuardAssembly` fills the gap between the original one-operation guard validator
and current R2 prefixes containing combined, split or optional-loop selector services.
Its checked reader infers the exact scoped prefix history, original guard bands and
opaque body. An inferred `Plan` carries both the source-linked traffic/fence check and
its exact connection to the actual target syntax. All prefix operations are strictly
validated read-only frame services. Theorems prove physical identity, exact paths,
source predicate execution and reuse of a local body contract. Traffic comparison is
multiplicity-preserving; the dependency floor is the maximum of every actual finish.
Existing theorem signatures and the canonical machine/protocol/SSA rules are unchanged.

`Examples/GuardAssembly` checks inference on the actual GuardEmpty/GuardOverlap compiler
outputs and on two hand-scheduled variations with 500-ns/1500-ns frame latencies. Four
new canonical path certificates give 3-qubit bounds at 5700/7700 ns and 6700/8700 ns.
The retained slow-program theorem proves successful execution for every matrix/record
input, exact printed-order trace reification and an explicit admitted indexed schedule
for every outcome under the authored machine and 3-qubit/8700-ns budget.

The audit caught a distinction that is retained in both frameworks: read-only quantum
identity does not waive canonical per-record scheduling order. The positive reordered
fixture uses disjoint records at n=1. At n=2 it shares c[1] in backward timestamp order;
both Lean and ftq_vm reject that ordering. Assigning equal timestamps admits the larger
payload with correspondingly larger bandwidth. Tests also reject missing reads, a
captured selector, insufficient bandwidth, premature child entry and increased machine
latency. The VM implementation required no change.

Validation: the targeted Lean build passes all 4261 jobs, including 32 new explicit
proof gates and four new resource bundles, with standard axioms only. The independent
VM suite passes all 504 tests (six new tests). This checkpoint changes no OCaml code.

Scope remaining: this is automatic local boundary assembly, not a universal theorem
about the OCaml executable. It inspects prefix loop instances at the supplied parameter
point and never expands the guarded body. Remaining source lowering branches, whole
compiler SSA construction, universal contextual QEC refinement and the executable/text
bridge still need consolidation. The paper resource conclusions remain unproved.


## Symbolic loop-frame composition checkpoint (2026-09-11)

`SystemLoopFrames` connects the existing `SymbolicBoundWalk` to `PublicFrame`,
`WholeTraceSSA` and `CursorSSA`. Uniform public-register relocation now constructs
its complete identity history automatically. A universally quantified local child
contract plus six inferred namespace pitches produces the enclosing loop SSA and
cursor contract without a pairwise whole-loop separation proof. Retired ancillas and
factory workspace remain in the history; the reservation is not a live-qubit estimate.
The result composes with ordinary caller cursor contracts.

The actual R2 regression `loop_frames.ml` lowers changing-width allocation/preparation
loops on two explicit machines. It checks 18 parameter/profile cases for exact
triangular H work, fixed address/time pitch, original allocation identity and last-use
retirement. `Examples/LoopFrames` supplies source-text association, a local proof for
every iteration, a symbolic loop SSA theorem for every size/caller base, a concrete
compiled-history connection and universal source-linked physical H-loop execution.
Both n=3 compiled programs have canonical resource certificates and successful physical
execution. Nine address slots and six historical allocations require only three live
qubits. Slow/fast emitted finishes are 6270/3330 ns.

The schedule-independent lower bounds reuse `ProgramResourceBounds`: every independently
admitted reordering/retiming of the same operations takes at least 4250/2025 ns under
the slow/fast machine. The bounds arise from the current integral per-service ancilla
bandwidth reservations, not from emitted timestamps. Insufficient bandwidth and longer
machine latencies fail admission. The symbolic emitter still has scheduling slack;
no optimality claim is made.

Validation: 23 explicit new Lean gates and two resource bundles pass the targeted
4247-job build, using only standard axioms. The entire isolated OCaml regression suite
passes. All 509 independent VM tests pass, including five new loop-frame tests.
No production OCaml or VM implementation change was needed in this checkpoint.

Universal boundary remains: source-linked contracts for all lowering branches and
compiler construction of every local frame/SSA obligation are not yet proved. Public
frame relocation is not permission to shift borrowed and private origins uniformly.
The new all-size model theorem is linked to the concrete compiled history at n=3;
it is not a universal theorem about every output of the OCaml executable.

### Actual scoped loop histories for every parameter (2026-09-11)

`QParamSpecSys/SystemEventSSA.lean` projects historical births from the existing
executor's actual event environments, using `WholeTraceSSA.identities` per instruction.
Its uniform-scope equivalence theorem connects this ordering to the canonical checker,
and `of_cursor` imports an existing local cursor proof directly. Sequence and fixed-pitch
loop contracts preserve all six identity namespaces, including retired ancillas, factory
workspace and record writes. The execution theorem reuses `SystemPotentialSSA` coverage
for actual guards, loops and calls; it does not define a second execution semantics.

`Examples/LoopFrames/ParametricSSA.lean` closes the preceding checkpoint's n=3-only
history linkage for the slow emitted loop. Its parsed program has the derived exact
iteration history `ancilla[i*n+j]` for `j=0..i`. One local interval contract proves
unique historical births for every n and entry offset, and the actual-execution theorem
covers every successful outcome. No finite loop expansion is used in the universal
proof. The prior concrete physical-success theorem and machine resource certificates
remain the non-vacuity and resource-admission witnesses; arbitrary n is not asserted
to fit a three-qubit machine. Projection controls check factory workspace, both
classical namespaces, lexical scope changes, and uniqueness after retirement.

Validation: all 15 new explicit Lean verification gates pass the targeted 4269-job
build, with only standard axioms. All 510 independent VM tests pass. Ten additional
parameter/profile cases (n=4,5,8,12,24 on both machines) use explicitly increased
machine limits and program budgets. Exact triangular allocation history, live peak n,
runtime n*(reset+n*gate1q), and ceil(n*1000/reset) ancilla bandwidth agree with hand
calculation; decreasing bandwidth by one rejects every case. No production compiler
or VM implementation change was needed.

This closes a parametric emitted-example SSA gap, not universal compiler correctness.
Remaining work includes constructing source-linked local contracts for every lowering
branch and composing all compiler contexts, calls and origin-sensitive relocations.
Historical uniqueness does not establish protocol readiness, use-before-definition,
quantum equivalence, or any machine capacity bound; those retain their canonical proofs.

### Source-linked executable frames and conditional selectors (2026-09-11)

The prior `DirectFrame.Receipt` compared source and physical Pauli matrices but was
not connected to the common executor: the strict physical leaf deliberately refused
nonempty frame operations. `Compile/SystemFrameExecution.lean` supplies a modular
frame reader extension using that existing receipt, `SystemConsumer.frameWord`, the
signed matrix interpretation and the established phase-cancellation proof. Other
opcodes retain the supplied physical reader. Accepted conditional frames preserve
positivity and quantum weight, use the original grouped record predicate, and cannot
hide invalid annotations, workspace, record writes or malformed read bands. A local
receipt now proves a successful complete straight-line `SystemInstrument.execute`
result, for arbitrary input matrices and classical records.

The audit also found and fixed an actual R2 defect: `CondFrame` put overlapping,
duplicate, empty or symbolic selector bands directly on one frame operation. This
violates canonical record-band admission. The branch now reuses ordinary guard
lowering for these cases; statically positive disjoint selectors keep their existing
compact direct-frame form. The original parity groups remain on the guard, while
the established transfer implementation preserves duplicate traffic across separate
operations and omits only zero-payload transfers. No resource rule was weakened.

`Examples/FrameExecution` contains four actual complete QEC-to-system exports, for
Steane X/Y, five-qubit Y, and negative logical X. They have successful full quantum
execution proofs, canonical resource certificates, and matching lower/upper resource
bounds: respectively 7 qubits/50 ns, 7/125 ns, 5/80 ns and 7/75 ns. Two additional
conditional-fragment harnesses vary frame latency and classical bandwidth. Their
selected paths are certified at 7 qubits and 5500/7500 ns (slow skipped/taken), or
4000/4500 ns (fast). Automatic boundary plans are accepted at n=0,1,2, and lowering
fast classical capacity from 6 to 5 bits/us is formally rejected.

Validation: 32 new explicit Lean gates and eight resource bundles pass the 4263-job
targeted build. All 516 independent VM tests and the complete isolated OCaml test
suite pass after the compiler change. The new quantum audit checks all basis inputs
and a coherent input for the actual frame words, plus all four measurement outcomes
for each conditional-selector case. It detects the old overlapping direct read form.

Remaining scope is explicit: this modular frame extension still needs integration
with native/framed transport and arbitrary mixed caller composition. Conditional
fragments have guard-boundary/path-resource proofs and independent quantum audits;
their whole-program quantum proof is not asserted here. Universal correctness of all
QEC lowering branches and automatic construction of every compiler-context obligation
remain open. Decoder readiness, routing, lifetimes, ownership and every machine
capacity continue to require their existing canonical certificates.

### Complete conditional frames and coherent caller composition (2026-09-11)

The preceding conditional-harness quantum gap is closed. `SystemGuardAssembly` now
exposes reader-independent versions of its existing prefix and boundary execution
proofs; the original physical-reader signatures are preserved. `SystemFrameGuard`
proves that the frame extension implements every accepted read-only service as ideal
identity, using the existing Pauli identity matrix theorem. The same inferred plans
retain source selector groups, actual timed events, payload multiplicity and the body
start fence. A body's one local contract composes without reopening its implementation.

`Examples/FrameExecution/QuantumControls.lean` proves complete successful execution
of both actual conditional harness files for n=0,1,2, for every input matrix and record
state. Each result explicitly lists all four unnormalized measurement branches and
their retained records. The actual two measurements and decoder compose with the
source-linked frame receipt and inferred guard boundary. These remain full SysProg
harness proofs around an actual QEC fragment, not full QEC-program compiler exports.
Negative controls check decoder count, classical bandwidth, delayed decoder completion
and absent decoding; ideal decoder identity cannot waive these protocol obligations.

`SystemFrameSpectators` integrates the frame extension with coherent caller framing.
It reuses `SystemInstrumentBlock`, generic interpreter transport and joint block
equality to cover arbitrary sequences, loops, guards and calls, including failures.
The summary theorem lifts one local gadget proof to all caller matrices, without a
separability premise. `Examples/FrameExecution/Spectators.lean` applies it to both
conditional harnesses and derives their complete four-outcome caller executions.
The off-diagonal block obligations are handled by the shared matrix rules, not by
re-proving the compiled gadget for each spectator dimension.

Validation: 25 additional explicit clean-proof gates pass the targeted 4278-job build,
including the existing GuardAssembly examples and all eight FrameExecution resource
bundles. All 518 independent VM tests pass. The new non-product eight-qubit audit checks
every branch, preservation of the spectator's reduced matrix, peak eight and rejection
of a seven-qubit capacity. No production compiler or VM implementation changed in this
checkpoint. Logs: `compiler/_scratch/resource-review/frame-spectators-complete.log`
and `frame-spectators-vm-all.log` in the same directory.

Remaining scope: native addressed-reader agreement, substitution and scheduling still
need to incorporate frame execution. Automatic mixed caller/context assembly and
source-linked correctness for all lowering branches remain open. The spectator theorem
is quantum transport; larger caller storage and every system service must still be
admitted by the canonical machine/resource certificates. The seven-qubit local
certificate is not a resource certificate for an arbitrary larger caller.

### Native frame substitution, nested calls and chronological certificates (2026-09-11)

`SystemFrameSubstitution` proves preservation of strict frame reads, inclusive site
ranges and the original grouped XOR/conjunction selector under closed substitution.
`SystemFrameNative` embeds data frames after the declared ancilla namespace, checking
data bounds before embedding. Its compatibility theorem composes with the existing
physical fallback and canonical materializer, including actual calls and loops.
Accepted primitives are proved successful; matching failures cannot justify expansion.

`Examples/FrameMaterialization` contains two actual QEC compiler exports with a caller
loop and a parameterized callee loop. The caller's `k + 1` is evaluated before binding
the callee's `k`. Full native quantum execution is proved for arbitrary input matrices
and records. At `n=3`, the source emits six frames on data `[0,1,1,2,2,2]`, implementing
X on data 0 and 2. The two frame latencies are 700 ns and 250 ns. Machine, gadget and
program specifications are present in every listing. The constant gadget budget is
valid for the tested sizes; this does not add parametric authored-contract syntax.

The compiler still retains a conservative symbolic outer-loop period. Separate,
explicitly marked manual candidates overlap the three disjoint borrowed-wire calls.
Their canonical certificates give peak three and elapsed 2,100/750 ns, compared with
6,300/2,250 ns for the compiler outputs. The schedule-independent lower theorem uses
three mandatory occurrences on data 2 and `SourceScheduleBounds.path_lower`, not the
emitted start times. It covers every legal source-order-preserving retiming of these
fixed instruction occurrences. The candidates attain this bound at `n=3`; no claim
is made about globally optimal alternative algorithms or automatic compiler inference.

`SystemFrameNativeWord` reuses the signed Pauli multiplication theorem to summarize
actual successful frame execution. `SystemFrameWordCertificate` adds a strict local
signature and an exact indexed-schedule equivalence theorem. Global phase cancels in
the density action; the checker refuses conditional frames and other opcodes. This
certificate changes no timed event, allocation, service reservation or borrowed-wire
ownership requirement. It is intended for local gadget words, not a global matrix
or an expanded paper-sized dense-width word.

`Chronological.lean` proves the quantum result of the exact ordered operation lists
used by all four resource certificates. This closes an obligation distinct from the
source-order executions: the parallel order is `[0,1,2,1,2,2]`. Every input matrix and
record state has the same complete successful result. The independent VM audit checks
that interleaving on all basis states and a coherent input, as well as refusal of
overlapping calls on one borrowed wire and of a gadget budget hiding local work.

Validation: 37 explicit clean-proof gates across seven Lean files, four canonical
resource bundles, and the targeted 4,257-job build pass. All 523 independent VM tests
pass. The isolated OCaml suite passed after the export test was added. No production
compiler or VM implementation changed in this checkpoint. Relevant logs under
`compiler/_scratch/resource-review`: `frame-chronological-final.log`,
`frame-chronological-vm-all.log`, and `frame-materialization-dune-final.log`.

Remaining scope: general mixed physical/frame reordering, local-to-native frame chart
agreement, automatic compiler inference of these parallel loop schedules, and universal
source-linked correctness/SSA construction across all lowering branches. The native
substitution proof closes that particular frame gap; these other obligations are not
discharged by frame-only signature checks or finite example certificates.

### Checked native frame charts and complete caller outputs (2026-09-11)

The frame chart-transport gap is closed at the checked local interface.
`WireObservationPauli` derives arbitrary signed Pauli operator transport through any
bounded injective wire-observation chart. It reuses tensor embedding, permutation and
chart-independence theorems. No matrix equality is a premise and no exhaustive finite
permutation search is executed. The contiguous specialization uses the existing
declaration-derived native arena chart, including ancilla/data namespace offsets.

`SystemFrameChart` compares actual local and native frame reads at their declared
placement. Accepted frames transport their original grouped conditional predicates,
full matrices and records. Non-frame instructions reuse `SystemNativeInstrument`'s
physical transport. The existing `SystemInstrumentAudit` handles sequences, loops and
guards; calls use opaque contracts with the actual lexical dispatcher. Its summary
rule reconstructs complete native outputs from an already-proved framed summary.
Agreement alone does not establish successful execution: the local summary supplies
that proof, and resource/protocol admission stays separate.

`Examples/FrameNativeChart` applies the general rule to two larger-caller versions of
the conditional-frame harnesses, reusing the local four-outcome spectator proof.
All incoming matrices and record states are covered for selector sizes 0, 1 and 2.
The original measured data, decoder and conditional frame keep their bodies unchanged.
Slow/fast callers have eight/nine live data qubits and one/two unused ancilla namespace
coordinates. The latter affect address offsets, not live allocation. Four independent
path-resource bundles charge the live spectators and retain 7,500/5,500 ns and
4,500/4,000 ns taken/skipped bounds. These are larger-caller harnesses around compiler
fragments, not newly claimed full QEC-program exports.

The new quantum example theorem has no successful-execution or separability premise.
A native-valid data wire outside the local seven-qubit block is refused by the local
agreement check. Machine controls reject reduced live-qubit capacity, zero decoders,
insufficient classical bandwidth and delayed decoding. The independent Python audit
checks all four outcomes in both shifted native coordinate systems, including a
counterexample to forgetting the namespace offset.

Validation: all 15 additional explicit clean-proof gates and the four path-resource
bundles pass the targeted 4,284-job build. All 525 independent VM tests pass. Logs are
`compiler/_scratch/resource-review/frame-native-caller.log` and
`frame-native-caller-vm-all.log`. No production compiler or VM implementation changed.

Still open: general mixed physical/frame scheduling commutation, automatic compiler
inference of parallel symbolic schedules, and universal construction of all source,
SSA and caller obligations across lowering branches. The current frame agreement
checker compares finite dense Pauli words at namespace width; this is not a claim
that paper-sized SSA namespaces already have a sparse scalable reader implementation.

### Caller-capacity-independent local frame checking (2026-09-11)

The dense caller-width frame comparison identified above is now avoidable for data
arenas. `SystemFrameWidening.read` proves that every successful strict local frame
read has the correct native interpretation at every larger data capacity and every
ancilla namespace offset. The proof covers inclusive runs, annotations and empty
supports, and retains the original metadata and grouped record conditions. It derives
the native reader result; native/local equality is not an input assumption.

`SystemFrameLocalChart.check` evaluates only the local reader and data-arena tag.
Its `capacity_independent` theorem establishes executable independence from caller
namespace capacities. A generic `SystemInstrumentAudit.check_imp` rule promotes this
check to the existing chart audit, preserving scoped sequences, guards, loops and
opaque call contracts. Execution and summary transport reuse `SystemFrameChart` and
the actual lexical dispatcher rather than introducing another execution semantics.
The existing `FrameNativeChart.Certificate.chart_checked` now uses this local check.

`Examples/FrameNativeChart/Local.lean` proves the complete four-outcome native result
for arbitrary ancilla namespace capacity and arbitrary additional data spectators,
reusing the local quantum proof. The final theorem has no successful-execution,
factorization or native-reader-equality premise. Selector sizes remain the existing
0/1/2 cases, and the concrete harness contains no gadget calls. General call transport
is conditional on the separate opaque callee contract in the shared library rule.

The actual `sparse_slow.sysprog` and `sparse_fast.sysprog` files declare one billion
unused ancilla identities. Their bodies retain eight/nine live data qubits and the
original 7,500/5,500 ns and 4,500/4,000 ns taken/skipped times. Lean kernel-checks
the local audit for those files without constructing a billion-entry Pauli list.
This is an identity-namespace stress case, not a billion-qubit quantum simulation.
A second control places an inclusive Y range at data 4/5 and Z at data 6 with two
ancilla coordinates; it checks native Y/Y/Z at 6/7/8 and refuses both local-block
boundary violations. Unsupported annotations and duplicate frame sites are refused.

Validation: the targeted 4,290-job build passes all 16 new explicit clean-proof
gates, the existing caller quantum checks and all four path-resource bundles.
The independent focused VM audit passes all four tests, including the new namespace
and mixed-axis cases. The final full VM regression run passes all 527 tests. Logs are under
`compiler/_scratch/resource-review`: `frame-local-caller-final.log`,
`frame-local-caller-vm-final.log` and `frame-local-caller-vm-all-final.log`.
No production OCaml compiler or VM implementation changed in this checkpoint.

Limits: this optimization checks data-frame arenas, and local word construction
still scales with gadget width. Concrete scoped audits still instantiate local
loops. Arbitrary caller quantum transport does not assert machine-resource admission
for arbitrary caller sizes. General mixed physical/frame scheduling commutation,
automatic compiler inference of parallel symbolic schedules, and universal
source/SSA/caller obligation construction remain open. The paper resource conclusions
are not established by this local scaling result.

### Automatic mixed physical/frame quantum ordering (2026-09-11)

`SystemMixedOrdering.scheduled` closes chronological quantum ordering for the current
strict physical backend extended with conditional Pauli frames. Its premises are the
actual `IndexedSchedule.Witness`, preserved source named streams and one executable
reader/footprint audit per source occurrence. Inverted-pair obligations are derived
from `ScheduleIndependence`; the caller supplies no pair table or matrix equality.
The result compares complete outcome multisets, retaining records, multiplicity and
zero-weight branches. Each accepted primitive is proved successful before the generic
ordering theorem is applied, so matching errors cannot establish equivalence.

`SystemFrameLocality` derives signed Pauli commutation with arbitrary single-wire
matrices outside its support using the existing Pauli commutation-sign theorem and
`SystemSinglePermutation.padded_expansion`. Consequently the rule includes reset
Kraus terms, measurements, CNOT, H, S, S-dagger and X through `SystemNativePairs`'s
physical alphabet. Frame/frame disjoint support also gives exact matrix commutation.
No separability, positivity or incoming-state restriction is needed for these laws.

`SystemFramePairs` reuses `SystemGuardLocality` and `SystemGuardCommutation` to retain
the actual grouped read predicate. A writer of any condition record is excluded even
when its quantum wire is disjoint from the frame. `SystemMixedIdentity` wraps the
existing physical identities and frame reader without changing their execution.
Non-frame instructions retain the original strict physical reader and its unsupported
cases. Machine service admission, readiness, source SSA and opaque-call ownership
remain separate mandatory obligations of the canonical resource certificate.

`Examples/MixedFrameOrdering` contains two hand-calculated SysProg programs with
explicit machine units and program specifications. The actual source body includes
measurement, decoding, conditional Y, a two-qubit route, a two-iteration H loop, CNOT
and Z. Materialization and the mixed ordering theorem prove that executing the exact
chronological lists preserves the complete source result for every input matrix and
record state. Each case has a separate canonical resource certificate: four live
qubits and upper bounds of 2,300 ns / 1,250 ns. The independent VM matches both values.

`MixedFrameOrdering.Bounds.every_schedule_lower` reuses the source measurement/decode
causal theorem. Every source-order-preserving protocol-admitted retiming has duration
at least 1,800 ns / 1,000 ns, from the machine's measurement and decoder durations.
Neither printed starts nor the chosen loop period appear in that bound. It is not
tight, and no global optimality of these manually authored schedules is claimed.

The independent audit compares source order, actual chronological order and a manual
two-outcome result on all 16 basis inputs and an entangled complex input. Moving the
conditional Y before its measurement writer gives a detected quantum discrepancy.
Active machine controls independently lower qubit/gate/decoder capacity and classical
or routing bandwidth, increase every active instruction/service latency, and remove
the required route or decoder. Ancilla/factory service parameters are explicit but
unused by these workloads. The separate existing tests cover those service families.

Validation: the final normalized-text 4,264-job build passes all 22 additional explicit
clean-proof gates and both resource bundles. The full VM regression passes 530 tests;
the final focused three-test audit also passes after text normalization and the last
gate-count/frame-latency controls. Relevant logs under `compiler/_scratch/resource-review`
are `frame-mixed-normalized.log`, `frame-mixed-vm-all.log` and
`frame-mixed-vm-normalized.log`. The Lean reader requires the compiler's double-space
field separators; fixtures now use that canonical format. Production compiler and
VM implementations are unchanged in this checkpoint.

Remaining scope: these are isolated SysProg scheduling cases, not new full QEC exports.
Universal source-linked correctness/SSA construction across all lowering branches and
automatic optimizer inference of symbolic schedules remain open. The mixed reader
currently constructs native-width frame words and support lists, so this audit belongs
inside local gadget proofs; the previously proved chart transport handles larger
callers. Sparse whole-caller mixed ordering and automatic opaque-contract assembly
are not established by the present theorem. Complete paper resource proofs remain open.

## Local mixed ordering and paper input review (2026-09-12)

`SystemLocalMixedIdentity` now retains gadget-sized physical/frame identities and
proves that their native denotation has the same record footprint, valid operands,
and quantum support contained in the image of the local support. A successful local
reader result is proved equal to the actual native reader result. No caller-sized
word is evaluated by the local checker.

`SystemLocalMixedOrdering` proves that this local audit implies the existing
`SystemMixedOrdering.audit`, then reuses its ordering theorem and the canonical
source-expansion theorem. This is a refinement of the established proof path,
not another independent ordering semantics.

`MixedFrameOrdering.Sparse` proves chronological/source equivalence for every caller
ancilla capacity and spectator count. The actual sparse files declare one billion
inactive ancilla identities and four live data qubits. Both receive canonical resource
certificates (4 qubits, 2300/1250 ns), in addition to the local quantum check. Shifted
data and ancilla offsets are checked, including rejection outside the local arena
despite native namespace validity. The 4268-job build passes all 17 added clean-proof
gates and both new resource bundles. The five focused VM tests pass, including an
entangled shifted input and a detected wrong-offset result. Relevant logs are
`local-mixed-cleanup.log` and `local-mixed-vm.log` under the resource-review scratch folder.

The user has redirected further work to the three paper programs, starting from their
QEC and machine inputs. `Audit/SystemPaperInputs` records requirements read from the
actual Library sources and reuses the independent VM input audit. The legacy paper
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
FormalRV/Audit/Resource/PaperInputs/components/{README.md,VM_AUDIT.json,LEAN_PROBE.json}.
Full paper resource certificates remain 0/3. The next local proof task is long
helper admission/composition; the next compiler tasks include complete canonical
QEC text reconstruction, heterogeneous code/protocol lowering and local scheduling.

## 2026-09-12: local scheduling and explicit two-sided resource claims

The direct QEC CLI now requires program qubits_min/runtime_min alongside the upper
qubits/runtime fields, with explicit units. QParamSpecSys reads the same named
clauses. DeclaredLowerBounds reuses the existing protocol-causality and service-work
theorems; its certificates quantify over independently admitted candidate schedules.
Their evidence never treats the selected completion time as a universal lower bound.
The independent VM checks causal/work evidence and refuses unsupported minima.

Resource_schedule now uses a ready queue, a service-event sweep, cached local call
summaries, and a 200000-node local safety bound. Generated extraction helpers are
scheduled under both machine supply and their own authored service reservations;
callers retain opaque exclusion/reservation and use the resulting helper spans.
The 100000-instruction causal-chain regression and 26 scheduler cases pass.

VM testing exposed and fixed route-bundle invalidation across otherwise independent
quantum streams, including after source release. The d3 compiled parallel schedule
now passes the VM and complete Lean admission at 16725 ns / 17 physical qubits.
ScalableResourceBounds/{Causal,Parallel,Service,Compare}.lean are complete checked
small examples: causal minimum 10550 ns, independent routing-work minimum 2000 ns,
and a proof that the same instructions have an admitted execution below 20000 ns.
All minima are distinct from observed makespans. Parallel.every_admitted_schedule
states the universal causal lower conclusion explicitly. The focused CLI/VM suite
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
this reader, and all small upper/lower certificates pass again. The full proof still
fails earlier than physical admission: isolated SourceCompletion.check exceeds the
kernel memory limit even with cached literal timing/budget tables linked to the text.
No large certificate is accepted. Mixed opaque calls plus primitive routing retain
their input order until route-protocol summaries are available; resource summaries
alone do not authorize guessing private route state. See SCALABILITY_AUDIT.json in
Audit/SystemPaperInputs/components for hashes, passed checks and the remaining gate.
