# The Machine Spec Table — every `.sysprog` instruction, and what constrains it

## Parametric atomic decoder input (2026-09-15)

Decoder record ranges already support symbolic sizes. An atomic request can now explicitly
reserve its input-transfer phase instead of requiring all records to fit in the fixed latency:

```text
@3000 ns c[7:9] -> decode_syndrome rounds=27 input_ns=1500 ns
```

This is one decoder job. Its input phase takes `input_ns`, followed by the machine's
`decoder_latency_ns` compute phase. All source record identities and the round count remain
intact. No independent decoding subproblems are invented. `input_ns` must be positive and has
an explicit `ns` unit; it may be a symbolic expression. The result becomes decoded only after
both phases finish.

For N input bits and an input interval D ns, the job reserves `ceil(1000*N/D)` bits/us and one
decoder slot throughout its complete D+L interval. Reserving communication capacity through
compute is deliberately conservative and keeps the job's resource interface simple. Concurrent
jobs must satisfy both shared limits. The compute latency cannot dilute the transfer rate.
There is no new machine parameter and no derived QEC cycle constant.

R2 keeps existing fixed-duration requests that already fit their declared bandwidth. Oversized
or symbolic authored inputs use `D = ceil(1000*N/B)` under the supplied classical bandwidth B.
The original syntax without `input_ns` retains its previous fixed-window meaning. Compiler-owned
maintenance batching also retains its separately checked complete-round batching protocol.

At the fixed GE2021 profile, 19,656 input bits and 192 bits/us require 102,375 ns of input service.
With the declared 12,000-ns decoder latency, this explicit job takes 114,375 ns. This repairs the
atomic input-size blocker. It is not a resource certificate for the whole readout: an independent
VM run has also found a 20-qubits/us routing request on the 12-qubits/us machine.

`FormalRV/Examples/SizedDecode` exercises the emitted forms, parameterized input expressions,
parallel jobs, explicit units, machine sensitivity and early-result rejection. The canonical
Lean timing, protocol, SSA, service accounting and generic bandwidth-volume rules include this
form. `QParamSpecSys/SizedDecode` relates any admitted input reservation to the size-dependent
lower bound; it does not assume the compiler's chosen transfer duration when deriving that bound.

## Bounded maintenance decoding (2026-09-14)

Compiler-owned maintenance now alternates bounded extraction batches with their decoding jobs.
Previously, all requested rounds were extracted before decoding started, so syndrome age could
grow with a symbolic loop count even when final resource admission succeeded.

For `S` stabilizer records per round, classical bandwidth `B bits/us` and decoder latency `L ns`,
the existing batch rule chooses `K = floor(floor(B*L/1000)/S)` complete rounds. A zero capacity
refuses nonempty work. The emitted extraction-round duration `P ns` comes from the actual
primitive circuit schedule. Batch `j` starts at `j*(K*P+L) ns`, extracts its bounded record slice,
then decodes it before the next batch. No `cycle_ns` field is introduced.

Local timing proofs give a measurement-to-decoder completion bound of `K*P+L ns` and a maximum
consecutive-round start separation of `P+L ns`, independent of total round count. The final
sequential completion remains `n*P + ceil(n/K)*L ns`. Ordinary authored atomic decoder requests
keep their existing indivisible semantics. See `FormalRV/Examples/StreamingMaintenance` for
fresh compiler outputs, explicit upper/lower specifications and independent VM controls.

These local bounds do not yet establish maintenance coverage for every live block across an
entire program, or deadline preservation by arbitrary subsequent scheduling transformations.
They are not an assumption about physical error rates or a proof of fault correction.

## Explicit selector service (2026-09-11)

The current guard lowering uses a classical-only instance of the existing frame instruction:

```text
@4000 ns  c[0] -> pauli_frame_update
when c[0]:
  @4500 ns  c[1] -> decode_syndrome  rounds=1
```

The empty quantum target denotes an empty Pauli product, so the operation preserves quantum data
and record values. It still occupies `pauli_frame_update_ns` nanoseconds and reserves
`ceil(1000 * selector_bits / pauli_frame_update_ns)` bits/us. Input records must have completed
decoding. This service runs even when the body is skipped; the compiler advances its clock before
lowering the body. The displayed example assumes `pauli_frame_update_ns: 500 ns` and consumes
2 bits/us during `[4000,4500)`.

Using the existing frame latency for guard evaluation is the current provisional model choice,
not a measured hardware result or a new machine field. A different implementation may require
changing that choice. The ordinary frame operation with quantum targets retains its existing
meaning. The strict physical adapter only adds the empty-target identity case here.

This fixes the missing emitted selector cost. It does not yet enable general guarded resource
admission: every chosen body's dependency on selector completion, conditional ownership/record
returns and opaque call reservations still need a combined source plan. Empty or duplicate read
bands retain the existing strict admission rules; they are not silently made valid.
Statically empty parity groups stay in the guard predicate, where they are false, but are
omitted from the service's transfer list. This prevents inventing a bit for an empty source band.

## Negated record guard (2026-10-19)

By user decision of 19 October 2026 the System language has a negated guard, the outcome-0
branch of a measurement:

```text
@4000 ns  c[0] -> pauli_frame_update
when ¬c[0]:
  @4500 ns  c[1] -> decode_syndrome  rounds=1
```

The body runs when every band's parity is 0. Every band of a negated guard carries `¬`, the
`.qec`'s own negation sign; a guard that mixes negated and plain bands is refused (VM code
`GUARD`). The staged compiler keeps the two earlier forms first: a negated selector whose body
is Pauli frames only becomes positive frame guards, and a complementary readout pair becomes
one readout. Any other `.qec` guard with negated selectors is lowered to `when ¬...:` after
the read of its own bands, inside the guard of its positive selectors (which has its own read).
The resource VM reads the same records for both polarities and reserves the body as if it runs
(the all-taken bound); no record value is evaluated. The Lean semantics of the negated guard
is not yet written.

## Whole-call gadget service contracts (2026-09-07)

Gadget reservations are separate from the machine's hardware supply. A complete service contract
uses the existing named specification syntax and explicit units, for example:

```text
spec pulse:
  resource { qubits: 1 total, runtime: 1000 ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }
```

These six service fields reserve concurrency slots (`gates`, `factories`, `decoders`) or bandwidth
throughout the entire call interval, including internal idle time. They are gadget demands, not new
machine inputs. All six must be present for every called gadget. A parent must cover simultaneous child
reservations; a caller sums simultaneous parent reservations without also charging their children.
The callee's implementation must fit its declared profile. An upper reservation is not a lower bound
on unavoidable work and must not be used as one in a schedule-independent runtime proof.

`FormalRV/Examples/GadgetServices` has independent VM checks.
Called gadgets with qubits/runtime-only contracts now fail VM, Lean-command, and concrete
scheduler admission. Full-call ownership has a separate source certificate; compositional private
storage and return ownership still need a unified gadget contract. Service proofs require a
separately justified physical-qubit peak.

`CallLifetimeContract` now binds each source call to its named local qubit/runtime budget.
The local allocation ledger must preserve borrowed inputs and release private leases or transfer
an exact `returned_ancilla_qubits: N total` count (absent means zero). All retained leases must
be ready at call return. Source traversal carries this proof beside each full-call service profile.
The independent CallStorage examples distinguish local peaks, caller frames, and returned factory
outputs. This does not yet supply a complete parametric protocol/quantum-correctness contract.

## Physical allocation batching (2026-09-14)

R2 now splits an oversized physical ancilla allocation into fixed-duration requests of at most
`floor(ancilla_bandwidth * reset_ns / 1000)` qubits. The existing continuous reservation rule below
is unchanged. Each batch takes the declared `reset_ns`; the full allocation becomes available to
the next source instruction after the final batch. All batches stay allocated until the block's
last use, and its explicit release returns the full physical range. Empty allocations emit no
request or release. If one qubit cannot fit at the authored latency, compilation refuses the request.

On the explicit GE2021 component machine, 729 qubits at 20 qubits/us and 400 ns reset latency need
92 requests (91 batches of eight and one batch of one), finishing at 36,800 ns. See
`FormalRV/Examples/AncillaPreparation` for source inputs, actual compiler outputs, upper/lower
contracts and independent VM controls. This rule partitions independent physical
preparation only; it does not split a coupled factory or atomic decoder job or prove encoded-state
initialization. It introduces no new machine fields.

## First-version bandwidth rule (2026-09-07)

The sole new machine input in this revision is `ancilla_bandwidth: 64 qubits/us`.
The value 64 in example profiles is a provisional author assumption, not a paper-derived value.
Production input must declare it explicitly. No measurement-concurrency or separate ancilla
latency parameter is added in this version. `reset_ns` remains the preparation-request duration.

A request for N ancillas occupying D nanoseconds reserves `ceil(1000*N/D)` qubits/us throughout
its half-open interval `[start, start + D)`. The sum of all active preparation reservations must
not exceed `ancilla_bandwidth`. Each requested physical qubit also counts against `qubits` from
allocation until explicit release; completing preparation releases bandwidth, not ownership.
Releasing and requesting the same identities again incurs preparation bandwidth again.

The same interval-reservation rule applies to classical bits and routed physical qubits, with
their respective bandwidths. It is not a whole-program average and has no extra burst allowance.
Integer upward rounding is conservative. Requests become ready at the end of their interval;
this is a continuous service reservation model, not an instantaneous count of batch completions.
An oversized batch or overloaded overlap is refused by strict resource admission. This revision
does not make the emitter automatically stretch or split an oversized request.

`request_magic ... with ancilla[...]` also acquires physical workspace. Its workspace count pays
ancilla bandwidth over the magic request's interval. The separately prepared output is not
charged again. This accounts for acquisition once; a future factory implementation that resets
workspace repeatedly must prove and declare that additional internal service demand.

The canonical `MachineContract` checker now includes the ancilla axis. The existing all-times
service theorem and schedule-work lower bound cover it.
Factory implementation correctness and positive idle-maintenance admission remain separate
obligations; these bandwidth rules do not establish them.

## Current design correction: primitive machine inputs

`factory_tiles` and `cycle_ns` are forbidden machine fields. A factory's physical workspace
belongs to its separately declared and proved `spec factory` resource contract. It is explicitly
allocated by the request and released after use; removing a machine field does not remove that
qubit cost. Configuration files may carry `machine { ... }` and `spec factory:` as separate blocks.
Resource states are system requests (`request_magic state=…`), each served by a contract:
`|T⟩` by `spec factory`, `|CCZ⟩` by `spec factory_ccz` (else `spec factory`), `|AutoCCZ⟩` by
`spec factory_autoccz` only, `|Y+⟩` by `spec factory_y` (else `spec factory`). A contract may also
declare `error_rate: N ppq` (or `ppt`, `ppb`, `ppm`, kept in parts per 10^15): the probability that one
delivered state is faulty, a preset of the contract as its latency is. The resource VM sums it over the
requests it runs (`location.opcode_counts`, `magic error ppq`).

QEC cycle duration is a derived schedule property, not an independent constant or conversion
factor. Derivation must account for the relevant primitive latencies, available ancillas and
services, dependencies, and classical/routing bandwidth. No fixed 1000-ns cycle is assumed by
current QEC-to-system lowering or authored resource admission. Existing fixed-form idle models
remain a separate implementation/admission obligation; removing this field does not prove them.

The historical review below records earlier implementations and proposals. This correction takes
precedence wherever that text mentions either removed machine field.

**Status: FOR REVIEW. Nothing in §2b or §4 is implemented.**
§1, §2a and §3 describe the tree as it stands on 2026-09-04, re-measured today; §2b are proposals
answering your five points; §3 are defects.

The organising claim this table is built to serve, in your words:

> Neutral atom / trapped ions / superconducting qubits share exactly the same VM, the same system
> calls, the same Machine spec **format**. Only the values differ.

One instruction set, one spec vocabulary, one matrix — and a device is a column of numbers against
it, not a new schema.

---

## §0. What changed on 2026-09-04

**Four constructors deleted from `SysOpKind`, on your instruction:**

| deleted | lines in corpus | disposition |
|---|---|---|
| `seam` | **0** | emitted for `Qec_ast.MergeBatch`, produced zero lines in any artifact. Now lowers to `route` — which is what a corridor *is*, and `opHoldNs` already charged a seam `routeLatencyNs`, so no duration moved. |
| `release_route` | 8 | deleted. Its docstring claimed *"WITHOUT IT `peak_routes` NEVER COMES DOWN"* — **false**: a route leaves `peakOf wRoute` when its *window* closes, never on an opcode. |
| `free_patch` | 8 | deleted. Claimed *"WITHOUT IT `peak_qubits` NEVER COMES DOWN"* — **false**: `peakLive` closes a site on `SysOp.consumes`, never on an opcode. |
| `inject_state` | 861 | site moved onto `request_magic`, then deleted. The patch a distilled state lands on existed *only* on the injection line. |

**One instruction ADDED: `release_ancilla`.** System layer **only** — per your correction, the `.qec`
layer has no such statement and the Lean `.qec` reader refuses `free`/`release_ancilla` outright,
with liveness stated one layer up. R1 emits none by design (`rules1.ml:883`); **R2 derives every
release from last use.**

**`request_magic` was rebuilt twice.** `factory=N` is **gone** — nothing read it, the compiler
invented the number, and no artifact declared what it indexed. The instruction now names a
destination and a workspace:

    was  @194625 ns  request_magic  state=|T>  factory=0  ancilla[218:226]
    now  @194625 ns  ancilla[218:226] request_magic  state=|T>  with ancilla[227:1045]
                     ^ where the state lands            ^ the qubits cultivation burns

`SysOp` gained a `work : List Site` field for that second operand. `peakLive` opens it; the
release-at-last-use pass closes it at `at + magic_state_latency_ns` — the factory is occupied for
exactly as long as it takes to produce the state.

**Allocation is now balanced corpus-wide, re-measured today across all 20 listings:**

    request_ancilla   17,398          release_ancilla   18,259
    request_magic        862   of which 861 carry a workspace
                                      17,398 + 861 = 18,259   exact

Gadget-scoped release-before-use scan: **0 genuine violations** in the 18,196 releases naming an
`ancilla` band. (44 flagged on the first pass, all my checker's fault — the shared factory workspace
is re-acquired by the next `request_magic ... with`, and I was not counting `with` as an
acquisition.)

**Both allocation forms REFUSE a siteless spelling.** `count=` lives in the opcode field and the set
in the operand list, and nothing required the latter to be non-empty:

    REFUSED  @0 ns  release_ancilla  count=60
    ok       @0 ns  release_ancilla  count=60  ancilla[0]     sites=1

**Frame operands now carry a Pauli axis** (`Z data[0:8], X data[9:17]`), landed by a peer session
together with the fix that a split's fixup is the *conjugate on the first operand patch*, not the
operator the seam had just measured. See §3.11 — it interacted with the release pass above.

---

## §1. The eleven instructions of `QParamSys`

`FormalRV/System/SysProg.lean` (`SysOpKind`). Printed forms: `compiler/lib/sys_ast.ml`.
Every column is a function in the tree, verified against current source.

| # | instruction | printed form | **TIME** (`opHoldNsAt`) | **SERVICE** (`demandOf`) | **SYSCALL** | **QUBITS** (`peakLive`) | **COUNT** (`kindCost`) |
|---|---|---|---|---|---|---|---|
| 1 | `gate1q g` | `H` / `S` / `X` / `Z` | `gate1q_ns` | `gates`, w.1 | 0 | — | `gate1q` |
| 2 | `gate2q g` | `CNOT` / `CZ` | `gate2q_ns` | `gates`, w.1 | 0 | — | `gate2q` |
| 3 | `measure b` | `measure basis=X` | `measure_ns` | **NONE** ⚠ §3.1 | 0 | **closes** its sites | `measures` |
| 4 | `requestAncilla n` | `request_ancilla count=E  <band>` | `reset_ns` ⚠ §3.2b | **none** — latency-bound | 1 | **opens `count`** (or the run `hi`) | `ancillas` |
| 4b | `releaseAncilla n` | `release_ancilla count=E  <band>` | `frame_update_ns` — a bookkeeping write, not 0 | **none** — declarative | 0 (it RETURNS) | **closes `count`** | — |
| 5 | `route` | `route` | `route_latency_ns` ⚠ §3.3 | `routes`, w.1 | 0 | — | `routes` |
| 6 | `ppmRotate e m r b` | `ppm_rotate angle=pi/2^e magic=E rounds=E bits=E` | `magic_state_latency_ns` | **NONE** ⚠⚠ §3.4 | 1 | — | `magic` |
| 7 | `requestMagic s` | `<dest> request_magic state=T with <work>` | `magic_state_latency_ns` | `factories`, w.1 | 1 | **opens `work`** ⚠ §3.5 | `magic` |
| 8 | `decodeSyndrome r` | `decode_syndrome rounds=E` | `decoder_latency_ns` (NOT scaled by `rounds`) | `decoders` w.1 **+** readout ⁑ | 1 | — | `decodes` |
| 9 | `pauliFrameUpdate` | `pauli_frame_update  <axis> <band>, …` | `frame_update_ns` (= `gate1q_ns`) | readout ⁑ | 0 | — | `frame_updates` |
| 10 | `idleExtract p r` | `idle_extract patches=E rounds=E` | `max 1 r × (4·gate2q_ns + measure_ns + reset_ns)` | `decoders`, w. **`p`** — enters as BACKGROUND, not a task | 1 | — | `decodes` |

**⁑ THE READOUT AXIS IS NOT KEYED ON THE OPCODE.** `demandOf .bandwidth = opSyndromeRate`, whose
numerator is `bandBits env o.reads` — the op's own declared bands — with the opcode entering only as
the divisor (its hold). So **no constructor has a fixed readout weight**; any instruction carrying a
`reads` band demands readout, and one carrying none demands zero. Measured: `decode_syndrome` and
`pauli_frame_update` carry them, and **`measure` never does** — see §3.1.

**Operand roles.** Four lists, and they are not interchangeable:
`qubits` (operated on) · `work` (held for the instruction's whole duration — the factory workspace) ·
`consumes` (closed) · `reads` / `writes` (classical bands).

Two non-instruction nodes:

- **`call g(args)`** — priced at the callee's declared `spans`, with the call's own arguments
  substituted through it (§3.9).
- **`for v in lo..hi every P`** — the body is counted **ONCE** in `costOf` and in every peak; the
  trip count enters only the TIME offset `(n−1)·P` and the scheduler's macro-task duration `n·P`.
  A loop multiplies no resource column.

---

## §2a. Machine spec keys — what the block carries TODAY

Ten keys. `QParamSpecSys/Spec.lean` (`machineSupply`, `machineTunables`), projected from
`FormalRV/System/Machine.lean`.

### Supply ceilings — three (compared against demand by `machineFits`)

| key | `Machine` field | unit | demand column | produced by |
|---|---|---|---|---|
| `qubits` | `maxPatches` | logical patch slots ⚠ §3.6 | `peak_qubits` (`peakLive`) | 4 and 7 open; 3, 4b and `consumes` close |
| `factories` | `factoryCount` | factories | `peak_factories` (`wMagic`) | 7 |
| `max_parallel_gates` | `maxParallelGates` | concurrent gates | `peak_gates` (`wGate`) | 1, 2 |

### Timing — seven

| key | `Machine` field | unit | constrains |
|---|---|---|---|
| `gate1q_ns` | `gate1qNs` | ns | 1, 4b, 9 |
| `gate2q_ns` | `gate2qNs` | ns | 2, **10** (via the surface cycle) |
| `measure_ns` | `measureNs` | ns | 3, **10** |
| `reset_ns` | `resetNs` | ns | 4, **10** |
| `route_latency_ns` | `routeLatencyNs` | ns | 5 |
| `decoder_latency_ns` | `reactionNs` | ns | 8 |
| `magic_state_latency_ns` | `factoryPeriodCycles × cycleTimeNs` | ns | 6, 7 |

### Demand columns the `spec { }` block can declare

`bandwidth_bits_us`, `runtime_ns`, `peak_qubits`, `peak_width`, `peak_decoders`, `peak_factories`,
`peak_routes`, `peak_gates`, `overlap`. **Four of these nine are compared against nothing**
(`peak_decoders`, `peak_routes`, `bandwidth_bits_us`, `peak_width`).

---

## §2b. Your five points — proposals, NOT implemented

### 1. Total number of decoder services
The removed `decoders` was `decoderService` = *"checks per cycle the decoder retires"* — a **rate**,
and an invented one. You are asking for a **count of decoder instances**. Different quantity, unit,
name.
> **Proposed:** `decoder_count : Nat`. **Constrains** 8 and 10. Demand `peak_decoders` already
> computed. Instruction 10 weighs `patches`, not 1 — that is the axis that actually binds.

### 2. Qubits taken by one factory — ⚠ NOW URGENT, NOT MERELY MISSING
**Already exists, not projected:** `Machine.factoryTilesEach` (`:111`), = 91 in `ge2021_d27`.
Since the workspace landed, the compiler **emits** 861 workspace bands sized
`factory_tiles × code.n` — 91 × 9 = **819 qubits per draw** — from a value **no artifact declares**
(§3.10). This is now the same shape of defect you rejected `factory=0` for: a number the listing
uses and does not state.
> **Proposed:** `factory_qubits : Nat`. **Constrains** 7. Jointly with `factories` it also bounds
> `qubits`: `factories × factory_qubits` of the board is unavailable to the algorithm, and no
> current check couples them.

### 3. Latency for preparing an ancilla qubit, by the VM
Instruction 4 is charged `reset_ns` — the **physical reset**. The VM syscall that hands you a
prepared ancilla is a different thing and has no field. (`Machine.requestLatency` at `:105` is
*"cycles to establish a routing corridor"* — routing, not ancilla.)
> **Proposed:** `ancilla_prep_ns : Nat`, charged by 4. `reset_ns` stays, used only inside the
> surface cycle for 10.

### 4. Classical data bandwidth — with a specific name
> **Proposed:** **`classical_data_bandwidth : Nat`**, unit **bits per microsecond (bits/µs)** —
> *how much classical data the readout link can transmit per unit time.* Rename the demand column
> `bandwidth_bits_us` to the same name so supply and demand share one word. **Constrains** 8 and 9.
> ⚠ **Unit hazard:** `syndromeBandwidth` is documented *checks per cycle*; `opSyndromeRate` computes
> *bits per µs*. They coincide only at 1 check = 1 bit and 1 cycle = 1 µs. A rename is the moment to
> decide which it is.

### 5. Qubit routing bandwidth
> **Proposed:** **`qubit_routing_bandwidth : Nat`**, unit **qubits per microsecond (qubits/µs)** —
> *how many qubits can be moved per unit time.* **Constrains** 5.
>
> ⚠ **This is a semantic change, not a rename.** The removed `routes` was `routingBandwidth` =
> *"corridors open at once"* — a **concurrency count**. A bandwidth is a **rate**. So the demand
> side changes too: `peak_routes` (max simultaneous route ops) is replaced by a route's payload
> over its hold — the qubit-width of its operands divided by `route_latency_ns` — peaked over the
> program. That is exactly the shape `opSyndromeRate` already uses for the classical link, so the
> two bandwidths become symmetric: **payload ÷ hold, peaked, compared against a declared supply.**

### Also unprojected, arguably needed
| `Machine` field | line | what it is | would constrain |
|---|---|---|---|
| `maxCells` | `:82` | total tiles = patches + corridors | the board, jointly with `qubits` |
| `factoryPeriodCycles` | `:115` | cycles between states per factory | 7 — the *rate* limit, distinct from `factories` |
| `requestLatency` / `releaseLatency` | `:105,107` | corridor open / tear-down | 5 |

---

## §3. Defects

**3.1 — STILL OPEN: `measure` is bounded by nothing.** It has a duration and no service axis.
`Spec.lean` justifies this: *"MEASUREMENT AND RESET ARE NOT COUNTED… they run on the readout chain,
which `bandwidth` already bounds."* But `opSyndromeRate` reads `o.reads`, and a `measure`
**writes** (`-> c[..]`). The ops carrying a `reads` band are `decode_syndrome` and
`pauli_frame_update` — `measure` never. The stated justification does not hold.

**3.2 — FIXED: `count=` and the run bound `hi` were ignored.** `request_ancilla count=9 ancilla[b]`
claims NINE qubits; `peakLive` bound `count` as `_` and opened ONE, and dropped `Site.hi`, so a run
`data[a:b]` counted as one qubit rather than `b−a+1`. `requestAncilla`'s own docstring said the
count was load-bearing — *"without it two allocations cannot be told apart from one"* — and nothing
read it. **Ancillas count toward the `qubits` supply**, which is the only reading under which a
board that runs out of ancilla space can be refused.

**3.2c — RESOLVED (was: `peak_qubits` is an upper bound by a large factor).** The earlier measurement
was 95,756 allocated on `GE2021`, 27,422 retired, **68,334 (71%) never closed**. Now every
allocation has a matching release (17,398 + 861 = 18,259, exact) and none precedes a last use.
The trajectory on `GE2021`, each step a distinct fix:

    49,696   count= and hi ignored (peakLive opened 1 per request)
    35,415   count= honoured
    34,407   Site.hi honoured
       108   release_ancilla emitted at last use   -- ancillas now genuinely transient
       828   + factory workspace opened (819 = 91 tiles x 9)

**`peak_qubits` is a qubit count now, not just a safe ceiling.** ⚠ The 828 predates today's §3.11
patch, which is expected to move nothing (0 measured Pauli-carrying last uses) but is unbuilt.

**3.2b — STILL OPEN: instruction 4 is charged `reset_ns`, the PHYSICAL reset.** It is a system call
and its cost is the VM's ancilla-preparation latency. See §2b.3 — awaiting your approval of the name.

**3.3 — STILL OPEN: two route cost models are live.** `SysProg.lean` says *"its latency is affine in
the group's size"*; `opHoldNs` gives a constant `routeLatencyNs`; `Machine.lean:97` records the
contradiction as deliberate against `Compile.routeHold d n = d + 3n`.

**3.4 — STILL OPEN: `ppm_rotate` declares `magic=` and it reaches no supply check.** `wMagic`
matches only `.requestMagic`, so `ppm_rotate` contributes **zero** to `peak_factories` — while
`opSyscalls` charges it 1 and `kindCost` charges it `magic := 1`. **Three functions in one layer
disagree about whether it draws on the factory.** 3x in GE2021, 1x in Gidney2025, 3x in CainXu.

**3.5 — RESOLVED, and NOT by opening the destination.** `peakLive` opens instruction 7's `work` but
not its destination band. That is correct, not a hole: R2 emits a `request_ancilla` for the
destination immediately before every draw, so opening it again would **double-count**. This is why
`GE2021` reads 828 = 819 workspace + 9 destination, not 837.

**3.6 — STILL OPEN: `qubits` supply and `peak_qubits` demand are in different units.**
`machineSupply` maps `qubits` to `maxPatches` (*"Logical patch slots"*), while `peakLive` counts
`(Reg, index)` pairs where `Reg` is `patch` (logical), `data` or `anc` (physical) —
**undifferentiated**. The artifacts index physically. So the comparison is wrong by the code's
footprint (a d=3 rotated patch is 9 physical data qubits plus ancillas), independently of the
values. **Everything downstream turns on this. It is the single question I most need answered.**

**3.7 — STILL OPEN, and WORSE than the previous version of this table said. Correction: I wrote
that `unboundedAxes` is 3 because `routes`/`decoders`/`bandwidth` left `machineKeyNames`. That is
wrong.** `capOf ms r = declared ms r.key` reads the LISTING'S OWN parsed pairs, not
`machineKeyNames` — so the count depends on the text, not on the projection:

    primer, Shor, 95_*, 96_*   write all five keys  ->  unboundedAxes = 0
    GE2021, Gidney2025, CainXu2026   NO machine block  ->  unboundedAxes = 5

**All five axes are uncapped for exactly the three papers we need bounds for**, because none of them
declares a `machine { }` block at all. A lower bound over zero axes is still a lower bound (it can
only get *smaller*), so nothing is unsound — but the area half of `Bounds.lowerBound` contributes
nothing whatever on these three listings. §5 is where that gets fixed.

⚠ Related: the four listings that DO carry a block still write `decoders`, `bandwidth` and `routes`,
which `machineFits` no longer compares. Those keys are not inert — `capOf` still reads them — but
supply-vs-demand ignores them. See §5a: the block has **three different consumer groups** and no key
serves all three.

**3.9 — FIXED: `callTask` priced a call WITHOUT substituting the call's arguments.** `Spec.callEnds`
does `substIdx (g.formals.zip args) g.span.value`; `Schedule.callTask` read `g.span` raw. A gadget's
span is symbolic in its own FORMALS — `mxDescending` declares `spans W*294200 ns`, and `W` is its
first formal, which no `witness` can bind — so at the file's `env` it evaluated to **0**, and every
call task for a parametric callee had `dur = siteHold = 0`.

**3.10 — NEW: `factory_tiles = 91` is a compiler default declared in no artifact.** It sizes all 861
emitted workspaces (819 qubits each, ~99% of `GE2021`'s `peak_qubits`) and lives only in the
OCaml `default_machine` record. A reader cannot tell 819 from any other number, and re-compiling
against a different factory silently changes every listing's qubit count. See §2b.2.

**3.11 — NEW, FIXED TODAY: a Pauli axis on frame operands made 6,800 ancilla mentions invisible to
the release pass.** `site_pretty` prints the axis as a prefix; `covered_sites` builds its keys with
`spauli = None`; `mentions`'s `hit` cleared only `shi`. So `"Z ancilla[5]"` stopped matching the key
`"ancilla[5]"`. **A missed mention shortens a lifetime — the forbidden direction**, releasing before
the last use and under-stating what the listing holds. Measured before fixing: 0 of 18,196 releases
had a Pauli-carrying later use, so no artifact was wrong; it was one emitter change from silent
breakage. `hit` now clears both fields, and `work` was added to it (a workspace is a use).
**Source-only — not yet built, a peer holds the dune lock.**

**3.12 — NEW: the parser accepts a workspace-less `request_magic`.** 861 of 862 carry one; the
exception is the hand-written `ParallelMagic_d3.sysprog`. A hand-authored listing can therefore
under-declare a factory's footprint and no check objects.

**3.8 — Three instructions constrain no service axis at all:** 3 (`measure`), 4
(`request_ancilla`), 6 (`ppm_rotate`). Each has a duration and nothing else, so no schedule can be
refused on their account.

---

## §5. The machine system specification — the design

### §5a. What the block *is*, and its three consumer groups

A `machine { }` block is an association list of `key: Nat` pairs, harvested from the listing's own
text (`Parser.lean:708` puts `machine` and `spec` on the body parser's skip list; they are read
separately as header text). **Any key may be written. Nothing refuses an unknown one** — every
consumer does a lookup (`declared ms k`), so a key nobody reads is inert rather than an error, and a
key a consumer wants but the listing omits makes that consumer **silently pass**.

That is the single most important fact about the block, and it is why the three papers can carry no
block at all and still show green.

There are **three distinct consumer groups**, and no key serves all three:

| key | 1. supply check `machineFits` | 2. schedule cap `capOf` | 3. read directly |
|---|---|---|---|
| `qubits` | ✓ vs `peak_qubits` | — | — |
| `factories` | ✓ vs `peak_factories` | ✓ | ✓ `magicSupplyFloorOf` |
| `max_parallel_gates` | ✓ vs `peak_gates` | ✓ | — |
| `routes` | — | ✓ | — |
| `decoders` | — | ✓ | — |
| `bandwidth` | — | ✓ | — |
| `gate1q_ns` `gate2q_ns` `measure_ns` `reset_ns` | — | — | ✓ `opHoldNs` |
| `route_latency_ns` `decoder_latency_ns` | — | — | ✓ `opHoldNs` |
| `magic_state_latency_ns` | — | — | ✓ `opHoldNs`, ✓ `magicSupplyFloorOf` |

1. **Supply** — `overSupply` walks `supplyPairs` (three keys) and compares demand against declared
   supply. **`| none => none`: an undeclared key is skipped, not failed.** `machineFits [] = true`.
   `machineKeysPresent` is the anti-vacuity companion and must be quoted beside any green.
2. **Schedule caps** — `capOf ms r = declared ms r.key` over the five `Schedule.Res` axes
   (`max_parallel_gates`, `routes`, `decoders`, `factories`, `bandwidth`). An undeclared axis is
   `none`, i.e. *uncapped*, counted by `unboundedAxes` (§3.7).
3. **Direct reads** — the seven timing keys price every instruction's hold; `factories` and
   `magic_state_latency_ns` additionally compute the one schedule-invariant lower bound this layer
   has (§5c).

**Two quantities are deliberately NOT keys, and both refusals are principled:**

* **`d`, the code distance.** `machineTunables` states it: *"a code distance is a QEC-layer
  parameter and the system layer knows hardware latencies and service capacities, not codes."* It
  comes from the `.prog`'s `code surface d=N` line, which `rules2.ml` reads as `code.Code.d`.
  `machine_decl.ml:42-48` says declaring it twice is the drift `Machine.lean:403`
  (`ge2021_distance_matches_code`) exists to forbid.
* **The surface-code cycle.** Derived from the gate times by `Machine.derivedCycleNs`: *"a cycle is
  a CONSEQUENCE of the hardware, not a knob, and declaring it would let a listing assert a cycle its
  own gate times contradict."*

This is the answer to why one schema covers neutral atoms, trapped ions and superconducting qubits:
the block carries **only what a datasheet quotes** (atomic latencies) and **what an operator
provisions** (counts and ceilings). Everything code-shaped is derived. A device is a column of
numbers; nothing about the block's *shape* is superconducting.

### §5b. The complete key schema — current 10 plus the six §2b adds

Grouped by what kind of thing each is. **Bold** = proposed, not implemented.

**Provisioning counts** — what the operator bought.

| key | unit token | counts what | bounds | note |
|---|---|---|---|---|
| `qubits` | `total` | patch slots or physical qubits ⚠ §3.6 | `peak_qubits` | the §3.6 question blocks this one, and the unit token cannot resolve it — `total` says *a count*, not *a count of what* |
| `factories` | `total` | factories | `peak_factories` | also the runtime floor's divisor |
| `decoders` | `total` | decoder instances | `peak_decoders` | present in 4 listings, read only by `capOf` |
| `routes` *(today)* | `total` | corridors open at once | `peak_routes` | a **count**, not a rate — replaced by `qubit_routing_bandwidth` |
| `max_parallel_gates` | `total` | gates in flight | `peak_gates` | |
| **`factory_qubits`** | `total` | qubits one factory occupies | — | ⚠ §3.10: already emitted as 819, declared nowhere |
| **`decoder_count`** | `total` | decoder instances | `peak_decoders` | your §2b.1 — a count, not `decoderService`'s rate |
| **`qubit_routing_bandwidth`** | **`qubits/us`** | qubits moved per unit time | route payload ÷ hold, peaked | your §2b.5 — a rate, replacing the concurrency count |

⚠ **`total` is deliberately uninformative about *what* is counted**, and that is a limit worth
stating: it distinguishes a count from a rate or a duration, and nothing more. `qubits: 12788 total`
is still ambiguous between logical patch slots and physical qubits — §3.6 — because that ambiguity
is in the *quantity*, not in the dimension. Units catch a dimension error; only §3.6 catches this one.

**Atomic latencies** — what a datasheet quotes.

| key | unit | prices |
|---|---|---|
| `gate1q_ns` | ns | instructions 1, 4b, 9 |
| `gate2q_ns` | ns | 2, and 10 via the cycle |
| `measure_ns` | ns | 3, 10 |
| `reset_ns` | ns | 4 ⚠ §3.2b, 10 |
| `route_latency_ns` | ns | 5 — constant in operand count ⚠ §3.3 |
| `decoder_latency_ns` | ns | 8 — not scaled by `rounds` |
| `magic_state_latency_ns` | ns | 6, 7, and the runtime floor |
| **`ancilla_prep_ns`** | ns | 4 — your §2b.3, separating the VM syscall from the physical reset |

**Classical channel.**

| key | unit | means | bounds |
|---|---|---|---|
| `bandwidth` *(today)* | ⚠ **ambiguous** — declared *checks per cycle*, computed *bits per µs* | — | `bandwidth_bits_us`, and `capOf .bandwidth` |
| **`classical_data_bandwidth`** | **bits per microsecond (bits/µs)** | how much classical data can be transmitted per unit time | replaces `bandwidth` with a stated unit |
| **`qubit_routing_bandwidth`** | **qubits per microsecond (qubits/µs)** | how many qubits can be moved per unit time | replaces `routes`; see §2b.5 — a rate, not a concurrency count |

### §5c. Writing the two-sided statement in this vocabulary — it already exists

Your original ask was a lower bound over all schedules and an upper bound exhibited by one. **The
spec language already has both directions**, and I did not have to design them:
`specBoundKeyNames = specKeyNames.flatMap (fun k => [k ++ "_min", k ++ "_max"])` — nine columns × two
directions = eighteen bound keys, adjudicated by `specBoundFailures`.

**Upper bound — `k_max`, available on all nine columns today.**
`declares k ≤ n; this listing's own schedule computes c` — checked against `specKeys`, i.e. against
the concrete schedule the listing *is*. That is exactly "upper bound is generating the concrete
scheduling that works".

**Lower bound — `k_min`, checked against `specFloors`, and only ONE column has a floor.**
`specFloors` returns `.ok` for `runtime_ns` alone, via

    magicSupplyFloorNs magic factories requestMagicNs = ceil(magic / factories) * requestMagicNs

whose docstring is the statement you asked for: *"NO SCHEDULE OF THIS PROGRAM ON THIS MACHINE CAN
FINISH SOONER, whatever order it runs in and however wide it is: the bound mentions no start time
and no width."* For the other eight columns `specFloors` returns `.error` **on purpose**, and the
reason is the crux: *"a serial reordering of this program drives every one of them to its
minimum"*, so a `peak_gates_min` checked against the computed value would be a claim about one
schedule wearing an inequality. Filling those rows in would be the exact fraud the design forbids.

**Three gates stand between the three papers and a written bound, in this order:**

1. **No `machine { }` block** → `magicSupplyFloorOf` refuses (*"declares no `factories`"*), so
   `runtime_ns_min` cannot even be evaluated, and `unboundedAxes = 5`. §5b fixes this.
2. **A `witness` that does not bind the loop bounds** → `scheduleIsVacuous` fires (⚠ all three papers DO carry a witness — see §6a, which corrects an earlier claim here): makespan 0 with non-zero resolved ops, and **every**
   declared bound is REFUSED rather than passed. (Measured on `Grover`: makespan 0 with 31,560
   ops.) A parameter point must be declared before any bound means anything.
3. **The floor is the magic arm only.** Even once 1 and 2 are met, `runtime_ns_min` is bounded below
   by magic supply alone. The critical path, decoder service and routing are *not* in it — the
   docstring says so. A stronger floor is `Bounds.lowerBound`'s job, and its area half currently
   contributes nothing on these three listings because all five axes are uncapped.

**No shipped `.sysprog` declares a single bound key today** — `specBoundsOK … [] = true` is the
state of the whole corpus, which is why `specBoundKeysPresent` exists to make the emptiness visible.

---

## §6. The three papers as rows

### §6a. What the three listings actually declare — identical, and none of it is the paper's

The three headers are **byte-identical**:

    # cycle = 1000 ns
    # schedule d=3 react=10000 factories=1
    # holds gate1q=25 gate2q=50 measure=550 transit=1000 request_ancilla=250
            request_magic=135000 decode_syndrome=10000 pauli_frame_update=25

Every value there is `Rules2.default_machine`, and the distance is the CLI fallback —
`compiler/bin/main.ml:480` reads `let d = ref 3`, so a compile with no `-d` produces a d=3 listing
whatever paper it came from. **All three papers are currently compiled to one fictional device**,
and it is not any of theirs.

None of the three declares a `machine { }` or `spec { }` block, so (§3.7) `unboundedAxes = 5`,
`machineFits` compares nothing, and `magicSupplyFloorOf` refuses for want of `factories`.

All three **do** carry a `witness`, which corrects a claim I made earlier in this document:

| listing | witness (head) | scale |
|---|---|---|
| `GE2021` | `bits=4, cm=1, N=15, Ninv=15, …` | toy |
| `Gidney2025` | `P=20806, m=1280, mx=1152, my=128, D=32, cl=21, ell=21, f=37, …` | near-paper |
| `CainXu2026` | `bits=3, cm=2, N=3, Ninv=3, …` | toy |

So gate 2 of §5c is not "no witness" for these three; it is whether the witness binds the *loop*
bounds well enough that `scheduleIsVacuous` does not fire. **That is unmeasured** — it needs
`specOf` in Lean, not a text scan.

### §6b. GidneyEkera2021 — the only paper with a machine in this tree

**Headline, sourced:** RSA-2048 in ~20,000,000 physical qubits, in ~8 hours —
`FormalRV/Audit/GidneyEkera2021/Semantic/Reports/PreviousOverview.md:3` (arXiv:1905.09749). As Lean constants,
`ge2021Qubits := 20000000`, `ge2021Hours := 8`, `ge2021Toffolis := 2700000000` at
`FormalRV/QEC/Kernel/ShorResource.lean:192-194`.

`FormalRV/System/Machine.lean:249-268` ships `ge2021_d27`, and its docstring states the provenance:
*Clocks, factory footprint, period and count: `anc/estimate_costs.py`* — the paper's own cost
script, vendored at `Library/1905.09749/source/anc/estimate_costs.py`. The board is sized to host
the unwindowed Vanilla Shor register (10 240 patches) plus the 2 548-tile factory bank, with a tile
of routing headroom per patch.

| field | value | provenance |
|---|---|---|
| `d` | 27 | `Machine.lean:251`; `ge2021_distance_matches_code` pins it to the code |
| `maxPatches` | 12788 | `:252` — 10240 register + 2548 factory bank |
| `maxCells` | 25576 | `:253` — a routing tile per patch |
| `cycleTimeNs` | 1000 | `:254`; also `= derivedCycleNs`, proved |
| `reactionNs` | 10000 | `:255` |
| `factoryTilesEach` | 91 | `:259` — **this is §3.10's undeclared 91** |
| `factoryCount` | 28 | `:260` |
| `factoryPeriodCycles` | 135 | `:261` |
| `syndromeBandwidth` | 9309664 | `:262` — ⚠ marked **OURS**, = 12788 × 728 |
| `decoderService` | 9309664 | `:263` — ⚠ **OURS** |
| `routingBandwidth` | 1 | `:264` — ⚠ **OURS** |
| `maxParallelGates` | 12788 | `:268` — ⚠ its comment: GE2021 QUOTES NO CONTROL LIMIT, so this is one gate per patch, the weakest bound that is not a fiction |

**The listing uses none of it.** d=3 not 27; factories 1 not 28; and the classical services the
preset marks *OURS* are exactly the three keys §5a shows no supply check reads.

### §6c. Gidney2025 — headline sourced, machine absent

**Headline, sourced:** RSA-2048 in fewer than 1,000,000 physical qubits, in under a week —
`FormalRV/Audit/Gidney2025/Semantic/Reports/PreviousOverview.md:1,3` (arXiv:2505.15917).

**There is no Gidney-2025 `Machine` preset.** `Machine.lean` ships exactly three: `ge2021_d27`,
`surface_d3`, `surface_d3_bank`. So every device number on this listing is a compiler default.
**But the paper itself is vendored** at `Library/2505.15917/source/main.tex`, and it states a cycle
time, a reaction time, a distance, a factory count, a factory period and a total qubit count — §6e
builds the block from it. See §6f — the per-paper `Hardware.lean` / `SystemZones.lean` /
`L4_Code.lean` modules its README promises are **not in this tree**.

### §6d. CainXu2026 — the machine exists, in Python, and the clock is 1000x off

**Headline, sourced:** RSA-2048 in ~10,000 physical qubits, in ~1 week with parallelisation —
`FormalRV/Audit/CainXu2026/Semantic/Reports/PreviousOverview.md:3` (arXiv:2603.28627).

The paper is vendored at `Library/2603.28627/source/main.tex` and states its cycle directly (§6e).
Real device presets **also** existed outside Lean, at `ftq_vm/backend/system_params.py:741-832` (the
Python backend, deleted on 2026-10-11; last present at commit `929effbe`), and they agreed with it:

| preset | code | `cycle_ns` |
|---|---|---|
| `cainxu-lp-d20` (processor) | `n=1122, k=148, d=20, rounds=14` | **1 000 000** |
| `cainxu-lp-mem-d16` / `-d20` / `-d24` | memory blocks; d=20 is `n=4350, k=1224` | **1 000 000** |

`rounds` is noted there as ceil(2d/3), the surgery-length convention.

**The listing is compiled at `# cycle = 1000 ns`.** The paper's own parameter file says
1 000 000 ns — a neutral-atom cycle is a millisecond, not a microsecond. **Every runtime figure on
`CainXu2026.sysprog` is optimistic by 1000x on the clock alone**, before any scheduling argument.
This is the largest numerical error I have found in the corpus, and it is one CLI flag deep.

### §6e. The three rows, as `machine { }` blocks

**First: what a paper actually gives you.** I read all three vendored sources
(`Library/1905.09749`, `Library/2505.15917`, `Library/2603.28627`). The pattern is uniform and it
decides how this section can be written at all.

| spec | GE2021 | Gidney2025 | CainXu2026 |
|---|---|---|---|
| physical error rate | 0.1% | 0.1% | 0.1% |
| **cycle / round duration** | **1 µs** | **1 µs** | **1 ms** |
| reaction / decode latency | 10 µs | 10 µs | **not stated** |
| 1q gate time | *absent* | *absent* | *absent* |
| 2q gate time | *absent* | *absent* | *absent* (200 ns quoted as today's experiment, not assumed) |
| measurement time | *absent* | *absent* | *absent* (~1 ms today, per its outlook) |
| reset time | *absent* | *absent* | *absent* |
| code distance | 27 | 25 | 16/20/24 memory, 18/20 processor |
| qubits per logical | 2(d+1)² = 1568 | 2(d+1)² = 1352 hot, 430 cold | N ~ n + floor((n-k)/2) |
| factory count | 28 | 6 | 5 blocks |
| factory period | 5d = 135 cycles | 150 rounds | 120 code cycles = 6·d_p |
| total physical qubits | 20 M | 897,864 | 9,739 … ~102,000 |
| runtime | 8 h | 12.07 h/shot | 97 days … 4x10⁴ days |
| gate parallelism | *absent* | one CCZ per 25 µs | 1 PPM (serial), or P |

**Not one of the three quotes the four atomic latencies AS MODEL PARAMETERS** — and that
qualifier is load-bearing, not hedging. CainXu *does* put numbers on the page: main.tex:175 says
"~200 ns gate operations separated by idle periods of >~200 µs", :177 says readout and motion "can
be 100 µs to several ms", :240 says faster readout "can reduce measurement times from ~1 ms to
~1 µs". They are cited as what today's experiments achieve; **no cost in the paper is a function of
them**. Say "zero papers state a gate time" without the qualifier and one grep refutes you.
Every paper gives a *cycle* and stops;
GE2021 and Gidney2025 add a *reaction time*, and CainXu gives neither a reaction time nor a decoder
latency. This is exactly what §5a predicted the block would have to carry — the datasheet the schema
asks for is not what this literature writes down.

**So the four latencies are chosen, but not freely.** `cycle_is_derived` (`Machine.lean:366`) proves
`cycleTimeNs = 4 × gate2q + measure + reset` for every preset. I keep the shipped profile shape
(25 / 50 / 550 / 250, which sums to exactly 1000) and **scale it to each paper's stated cycle**.
Values so obtained are marked `[chosen]`; `[paper]` means the paper's own text; `[repo]` means a
value `Machine.lean` already ships and marks as ours rather than the paper's.

**And across the wider literature it is starker.** I sampled eight more vendored papers
(`2410.02213`, `2410.02753`, `2410.03628`, `2503.05003`, `2503.10390`, `2407.18393`, `1905.07682`,
`2602.11457`):

| spec | papers stating it |
|---|---|
| code distance | **7 of 8** |
| qubits per logical qubit | **5 of 8** |
| physical error rate | 2 of 8 |
| cycle / round duration | 1 of 8 |
| reaction or decoding latency | 1 of 8 |
| **1q gate · 2q gate · measurement · reset · routing latency** | **0 of 8** |
| decoder throughput | 0 of 8 |

Across that sample those five never appear as *model parameters* — no quoted cost depends on
them. (They may still appear as experimental context; see the CainXu note above.) The distinction
that explains it: a *resource-estimation* paper (our three) states a clock and a reaction time; a
*code or protocol* paper states a distance, a footprint and a round **count**, and no time at all.

**The literature's machine spec is one clock plus multipliers.** Durations are quoted as multiples
of the code cycle `t_c` — `t_l = d·t_c`, `t_r = 10·t_c`, `t_me <= 26·t_c` — never in absolute
nanoseconds.

⚠ **This is the gap, and §7a.1 settles which side of it moves.** `derivedCycleNs` derives the
*cycle* from the four atomic latencies: the datasheet is primitive, the cycle is a consequence.
Every paper does the opposite. **The schema is right and the papers publish a consequence instead of
a specification** — so the four latencies stay required, the cycle stays derived and undeclarable,
and §6e's `[chosen]` rows are unfalsifiable *because the papers underdetermine them*, which is the
finding rather than a defect to design around.

#### GE2021 — cycle 1 µs, reaction 10 µs, d = 27

    machine { qubits: 12788 total, factories: 28 total, max_parallel_gates: 12788 total,
              decoders: 12788 total, classical_data_bandwidth: 9309664 bits/us,
              gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns,
              route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns,
              magic_state_latency_ns: 135000 ns }

| key | source |
|---|---|
| `qubits: 12788` | `[repo]` 10240 register + 2548 factory bank, `Machine.lean:252` |
| `factories: 28` | `[paper]` main.tex:800 (14 per addition piece, 28 total) |
| `magic_state_latency_ns: 135000` | `[paper]` factory is 5 code distances deep: 5 × 27 × 1 µs |
| `decoder_latency_ns: 10000` | `[paper]` reaction time 10 µs, main.tex:75 — ⚠ the paper *defines* it to include decoding, so this key is the reaction time, not a decoder |
| `gate1q/2q/measure/reset` | `[chosen]` 4×50 + 550 + 250 = 1000 ns = the paper's cycle |
| `route_latency_ns: 1000` | `[chosen]` one cycle |
| `max_parallel_gates: 12788` | `[repo]` one gate per patch — the preset's own comment says GE2021 quotes no control limit |
| `decoders: 12788` | `[chosen]` one decoder per patch, the same "weakest bound that is not a fiction" reasoning |
| `qubit_routing_bandwidth` | **omitted — not applicable.** GE2021 is planar: lattice surgery merges neighbouring patches and no qubit physically moves, so routing is paid in AREA (`routing_height = 6` is itemised in the paper), not in a movement rate. Charging a movement bandwidth here would double-count. |
| `classical_data_bandwidth: 9309664` | **bits/µs.** `[repo]` 12788 patches × 728 checks/round at 1 round/µs — ⚠ but see §7c: this is the load the board *generates*, so as a ceiling it cannot bind |

⚠ **Recompile at `-d 27` before using this block.** At the CLI default d=3 it describes a different
machine, and `factory_qubits` would change with it.

#### Gidney2025 — cycle 1 µs, reaction 10 µs, d = 25

    machine { qubits: 897864 total, factories: 6 total, max_parallel_gates: 664 total,
              decoders: 664 total, classical_data_bandwidth: 414336 bits/us,
              gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns,
              route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns,
              magic_state_latency_ns: 150000 ns }

| key | source |
|---|---|
| `qubits: 897864` | `[paper]` main.tex:1174, the total the "<1M qubits" headline rounds — ⚠ **PHYSICAL qubits**, and the key is `maxPatches`, logical slots. See §3.6; at 1352 physical per hot patch this is ~664 patches |
| `factories: 6` | `[paper]` six CCZ factories, main.tex:1170, 1192 |
| `magic_state_latency_ns: 150000` | `[paper]` 150 rounds per CCZ per factory. With `factories: 6` the floor `ceil(magic/6) × 150000` reproduces the paper's own system rate of one CCZ per 25 µs |
| `decoder_latency_ns: 10000` | `[paper]` reaction time 10 µs |
| `gate1q/2q/measure/reset` | `[chosen]` same cycle as GE2021, so the same profile |
| `max_parallel_gates`, `decoders: 664` | `[chosen]` one per hot patch |
| `classical_data_bandwidth: 414336` | **bits/µs.** `[derived]` 664 hot patches × 624 checks/round at 1 round/µs. ⚠ **Corrects an arithmetic error in an earlier draft of this table**, which used GE2021's 728 checks; at d=25 the rotated patch has d²−1 = 624. `qubit_routing_bandwidth` omitted, planar, as above. |

⚠ **The factory footprint is stated and we are not using it**: 3 × 4 hot patches = 16,224 physical
qubits per factory (main.tex:1170, 1186). That is the `factory_qubits` §2b.2 asks for, and it is
1.4× larger than GE2021's whole bank per factory.

#### CainXu2026 — cycle 1 ms, and the paper gives no reaction time

The paper explores a space/time family, so it needs **two** blocks. Both use the stated 1 ms cycle.

    # space-efficient: the "as few as 10,000 qubits" architecture
    machine { qubits: 9739 total, factories: 5 total, max_parallel_gates: 1 total,
              decoders: 5 total, classical_data_bandwidth: ?? bits/us, qubit_routing_bandwidth: ?? qubits/us,
              gate1q_ns: 25000 ns, gate2q_ns: 50000 ns, measure_ns: 550000 ns, reset_ns: 250000 ns,
              route_latency_ns: 1000000 ns, decoder_latency_ns: 1000000 ns,
              magic_state_latency_ns: 120000000 ns }

    # time-efficient: the 97-day RSA-2048 point
    machine { qubits: 102000 total, factories: 5 total, max_parallel_gates: 1160 total,
              decoders: 1160 total, classical_data_bandwidth: ?? bits/us, qubit_routing_bandwidth: ?? qubits/us,
              gate1q_ns: 25000 ns, gate2q_ns: 50000 ns, measure_ns: 550000 ns, reset_ns: 250000 ns,
              route_latency_ns: 1000000 ns, decoder_latency_ns: 1000000 ns,
              magic_state_latency_ns: 120000000 ns }

| key | source |
|---|---|
| cycle 1 ms | `[paper]` main.tex:164, 177 — *"assuming a 1 ms stabilizer measurement cycle time"* |
| `gate1q/2q/measure/reset` | `[chosen]` the shipped profile scaled 1000x: 4×50000 + 550000 + 250000 = 1 000 000 ns |
| `magic_state_latency_ns` | `[paper]` 120 code cycles per factory = 120 ms |
| `factories: 5` | `[paper]` five factory blocks (N_f = 367 each) |
| `qubits: 9739 / 102000` | `[paper]` space-efficient total; ~102,000 for the parallelised RSA-2048 point |
| `max_parallel_gates: 1 / 1160` | `[paper]` the serial architectures run **one PPM at a time**; the time-efficient point is P = 1,160 for RSA-2048 |
| `decoder_latency_ns: 1000000` | `[chosen]` **the paper states no reaction time and no decoder latency** — one code cycle is the least unreasonable placeholder, and it is a pure guess |
| `qubit_routing_bandwidth: ??` | **qubits/µs, and this is THE key quantity for this paper — stated nowhere.** CainXu is reconfigurable: atoms physically move, and :240 concedes transport governs by offering *"transport speeds potentially hundreds of times faster"*. Unlike the planar papers this cannot be omitted as paid-in-area. Tier 5. |
| `classical_data_bandwidth: ??` | **bits/µs.** Derivable in principle from `(n−k)` checks per block over the 1 ms cycle, but its code is per-block qLDPC rather than per-patch surface, so the Tier 4 formula in §7b does not apply unchanged. |

⚠⚠ **`derivedCycleNs` DOES NOT APPLY TO THIS PAPER.** `surfaceGateLayers = 4` is documented at
`Machine.lean:288-293` as *"a property of the code, not of the machine — the standard surface
syndrome round is four CNOT layers, one per corner of a weight-4 check … a code with a different
check weight would need its own."* CainXu is a lifted-product qLDPC stack. So the four latencies
above reproduce the right **cycle total** but their decomposition is fiction, and `cycle_is_derived`
would be the wrong theorem to prove about this machine. This is a schema gap, not a value gap.

⚠⚠⚠ **The repo's CainXu headline is wrong twice, and the paper says so plainly.**
`FormalRV/Audit/CainXu2026/Semantic/Reports/PreviousOverview.md:3` claims *"RSA-2048 in ~10,000 physical qubits, in ~1 week."*
The paper's own macros (main.tex:79-84) read `\trsaspace = 4x10^4 days`, `\trsabalanced = 1x10^4
days`, `\trsatime = 97 days`, and main.tex:164 says RSA-2048 *"constructions using 11,000 to 14,000
qubits yield runtimes roughly two orders of magnitude longer … while parallelized architectures with
~102,000 qubits can potentially achieve runtimes of 97 days."* The ~10,000-qubit figure is the
**ECC-256** regime. And the phrase "1 week" does appear in that paper — at main.tex:179, describing
**Gidney 2025**: *"Current state-of-the-art results for planar architectures estimate that RSA-2048
requires 1 million qubits and 1 week."* The README has imported another paper's runtime.

#### What these blocks buy, and what they do not

Declaring any of them turns three checks from vacuous to live:

* `machineFits` starts comparing `peak_qubits` / `peak_factories` / `peak_gates` against a ceiling
  instead of skipping every key (§5a, the `| none => none` arm).
* `unboundedAxes` goes **5 → 0**, so `capOf` caps all five scheduling axes and
  `Bounds.lowerBound`'s area half stops contributing nothing (§3.7).
* `magicSupplyFloorOf` becomes evaluable, so `runtime_ns_min` — the one schedule-invariant lower
  bound this layer has — can be written and adjudicated (§5c).

What they do **not** fix: the listings are still compiled at d=3 against `default_machine`, so a
block asserting d=27 or a 1 ms cycle contradicts the artifact it sits in until each is recompiled
with the right `-d` and hold table. **Declaring these blocks without recompiling would make every
listing state a machine it was not compiled for** — worse than declaring nothing.

### §6f. A provenance warning about how this section was produced

I sourced §6 with parallel agents under an explicit rule that every number carry a file:line. A
verification pass afterwards found that **a substantial fraction of the per-paper citations point
into another agent's git worktree, not this repository** — `.claude/worktrees/agent-a590d1db036e4f30b/`.

Cited and **absent from your tree**: `Hardware.lean`, `SystemZones.lean`, `L4_Code.lean`,
`Verifier.lean`, `L1_Algorithm.lean`, for both `Gidney2025` and `CainXu2026`. Cited and **absent
everywhere**: `LPNeutralAtomLedger.lean`, `ShorCompiledHeadline.lean`.

Nothing from those files is used above. Every value in §6b-§6e was re-opened by hand in the main
tree. But it means figures that may be circulating for Gidney2025 and CainXu2026 — 897,864 physical
qubits, 1537 logical, 6 factories, a 236-year RSA-2048 floor — **are not checkable in this
repository right now**, and I have left them out rather than cite a worktree.

---

## §7. The consolidated machine specification

§5 described the block as it is; §6 filled it for three papers. Reading the papers changed three
structural things about what the block *should* be. This section is the consolidation.

### §7a. What reading the papers changed

**1. The layering holds, and my first proposal broke it. CORRECTED.** I had proposed promoting
`cycle_ns` to a first-class machine key because that is what papers state. **That is backwards.** A
code cycle is one syndrome round *of the code*: it is a consequence of the hardware and the code
together, not a property of the hardware. `derivedCycleNs` already has the direction right. The same
argument retires the other candidate I proposed: GE2021's **"reaction time" is derived too**, from
the readout, the classical link and the decoder —

    cycle        = gateLayers(code) × gate2q_ns + measure_ns + reset_ns
    loop latency = measure_ns + syndrome_bits / classical_data_bandwidth + decoder_latency_ns

Neither may be declared. **A machine block states what the hardware IS; everything a code or a
protocol makes of it is computed.**

★ And the payoff is not tidiness. A declared `reaction_ns: 10000` is inert — a constant nobody can
contradict, which is exactly how the papers use it. **Derived**, it makes `classical_data_bandwidth`
bind: under-provision the link and the loop lengthens, and every reaction-limited operation with it.
The rate discipline §7d wants arrives as a consequence of refusing to declare a derived quantity.

**2. The four atomic latencies are unidentifiable FROM THE PAPERS — and that is a fact about the
papers, not a defect in the schema.** A surface-code round is a fixed unconditional circuit; no
duration in any of the three papers is a function of any of the four separately, only of their sum,
so infinitely many tuples summing to 1 µs give bit-identical outputs *from those papers' models*.
I previously called this a defect in our schema. It is the reverse: the schema asks what a machine
has, the papers publish only a consequence, and §6e's `[chosen]` rows are unfalsifiable **because
the papers underdetermine them**. That is the finding, stated precisely.

**3. The decomposition is code-scoped, not machine-scoped.** `surfaceGateLayers = 4` is documented
at `Machine.lean:288-293` as *"a property of the code, not of the machine … a code with a different
check weight would need its own."* CainXu's lifted-product blocks do not have weight-4 checks, so
`derivedCycleNs` is not merely unsourced for it — it is the **wrong equation**. And the scale says
so: 20 CNOT layers at the 200 ns the paper quotes for today's experiments is 4 µs, **0.4% of its
1 ms cycle**. A key that pins 0.4% of the quantity is not the one to make mandatory.

⚠ **The corollary is a warning about our own wish list.** The six quantities §2b asks for would
force CainXu to declare a 200 ns number governing 0.4% of its runtime, while never once asking for
the atom-rearrangement time that governs essentially all of it. A schema is platform-parochial
exactly when it makes the fast platform's irrelevant number mandatory and has no field at all for
the slow platform's dominant one.

### §7b. The consolidated key set — five tiers, by who can supply the number

The organising principle: **a key belongs in the tier of whoever can actually state it.** Mixing
tiers is what produced §6e's unfalsifiable rows.

**Tier 1 — from the `code` line, NOT the machine block.** Already the design (`machineTunables`
removed `d` deliberately); stated here so nothing re-adds it.

| quantity | source | papers stating it |
|---|---|---|
| code distance `d` | the `.prog` `code surface d=N` line | 7 of 8 |
| qubits per logical patch | the `CodeSpec`, e.g. 2(d+1)² | 5 of 8 |
| checks per round | the `CodeSpec`, e.g. d²−1 | implied by all |

**Tier 2 — the machine block: PHYSICAL properties of the hardware, and nothing derived.**

| key | unit | GE2021 | Gidney2025 | CainXu2026 |
|---|---|---|---|---|
| `gate1q_ns` `gate2q_ns` `measure_ns` `reset_ns` | `ns` | *not stated* | *not stated* | *not stated* |
| `decoder_latency_ns` — the decoder's OWN processing time | `ns` | *not stated* | *not stated* | *not stated* |
| `route_latency_ns` | `ns` | *not stated* | *not stated* | n/a — see `transport_ns` |
| `transport_ns` *(new, reconfigurable only)* | `ns` | n/a | n/a | *not stated* |
| `classical_data_bandwidth` | `bits/us` | *not stated* | *not stated* | *not stated* |
| `decoder_bandwidth` | `bits/us` | *not stated* | *not stated* | *not stated* |
| `qubit_routing_bandwidth` | `qubits/us` | n/a — planar | n/a — planar | *not stated* |
| `factories` | `total` | 28 | 6 | 5 |
| `factory_qubits` *(§2b.2)* | `total` | 91 tiles | 3×4 patches = 16 224 | 367 per block |
| `magic_state_latency_ns` | `ns` | 135 000 | 150 000 | 120 000 000 |

⚠⚠ **LOOK AT THE THREE RIGHT-HAND COLUMNS. Almost every machine primitive is "not stated" by every
paper — and that is the finding, not a problem with the table.** What the papers *do* state (a
cycle, a reaction time) are **Tier 3 derived quantities**. A paper that gives a cycle and a reaction
time has published two *consequences* of its machine without publishing the machine. That is the
precise, defensible form of the underspecification claim, and it survives the objection that the
cycle is the right abstraction: the cycle is a perfectly good derived column, it is simply not a
specification of hardware.

**Tier 3 — provisioned by the operator. Never a paper claim, and it is fine that we choose them.**

`qubits`, `max_parallel_gates`, `routes`, `decoders`. These are floorplan and control-system sizing.
GE2021's own preset comment already says this out loud for one of them: *"GE2021 QUOTES NO CONTROL
LIMIT … one gate per patch, the weakest bound that is not a fiction."* That is the right posture for
all four — declare a defensible bound and say it is ours.

**Tier 4 — DERIVED. Not machine keys, and none of them may be declared.**

| derived quantity | formula | GE2021 |
|---|---|---|
| **cycle** | `gateLayers(code) × gate2q_ns + measure_ns + reset_ns` | 1 000 ns |
| **classical control loop latency** (GE2021's *"reaction time"*) | `measure_ns + syndrome_bits / classical_data_bandwidth + decoder_latency_ns` | 10 000 ns |
| logical op duration | `d × cycle` | 27 µs |
| syndrome arrival rate | `patches × checksPerRound × 1000 / cycle` | **9 309 664** bits/µs |
| factory rate | `factories / magic_state_latency_ns` | one CCZ per 4.8 µs |

★ **The control-loop latency being derived is the load-bearing change.** As a declared constant it
was inert — a number nobody could contradict. Derived from `measure_ns`, `classical_data_bandwidth`
and `decoder_latency_ns`, it makes the classical link **bind**: an under-provisioned bandwidth
lengthens the loop, the loop lengthens every reaction-limited operation, and the runtime moves. That
is exactly the rate discipline §7d says the papers apply to factories and withhold from the decoder
— and it arrives for free, as a consequence of refusing to let a derived quantity be declared.

⚠ `gateLayers` must come from the `CodeSpec`, not the constant 4. `surfaceGateLayers = 4` is the
weight-4 surface value; a lifted-product block has its own, which is why the cycle formula gave a
fiction for CainXu in §6e.

**Tier 5 — stated by nobody, and NOT derivable. These are the findings.**

| key | why it cannot be derived |
|---|---|
| **`decoder_bandwidth`** *(new)*, **bits per µs** — how much syndrome data the decoder can RETIRE per unit time | a property of the classical hardware and algorithm, not of the code. ⚠ Distinct from `classical_data_bandwidth`: that is the LINK's carrying capacity, this is the DECODER's processing capacity. Both are bits/µs and both are needed — a fast link feeding a slow decoder backs up exactly as badly as the reverse. |
| **`transport_ns`** *(new, reconfigurable platforms)* — time per rearrangement layer | a property of the atom optics; CainXu:240 concedes it governs, and quantifies nothing |

### §7c. Our own model repeats the asymmetry it would criticise

`Machine.lean:262-264` declares GE2021's classical services as

    syndromeBandwidth := 9309664
    decoderService    := 9309664

under the comment *"Classical services: OURS — set to the load this board generates, 12 788 · 728."*

And 12 788 × 728 = **9 309 664** exactly. **The supply is defined to equal the demand.** So on the
one preset where a bandwidth ceiling exists, `bandwidth` can never bind — not because the board is
comfortable, but because the number was computed from the load it is meant to constrain. A ceiling
set to its own demand is not a ceiling.

This is worth stating plainly in our own document, because it is the same shape as the gap in the
papers: the quantity is named, given a number, and never made to carry a constraint.

⚠ There is also a live units hazard, already documented at `Spec.lean:1036-1040`:
`syndromeBandwidth` is *checks per cycle*, `opSyndromeRate` computes *bits per µs*, and the two
coincide only because one check is one bit and this corpus runs at 1 cycle = 1 µs. **CainXu runs at
1 cycle = 1 ms** — ⚠ **precision: its LISTING does not.** All 30 `# cycle` lines in this corpus read
`1000 ns`, `CainXu2026.sysprog:1` included, because every listing is compiled at the default
(§6a). The 1 ms is the *paper's* machine. So the coincidence has not broken yet; it breaks the
moment CainXu's real machine is declared, and every bandwidth comparison is then off by 1000×. **`classical_data_bandwidth`, in bits/µs** (§2b.4) must land before,
not after, the CainXu block is declared.

### §7d. Two decoder keys, not one — latency AND throughput

The papers give a control-loop **latency**. Feasibility also needs a **throughput**, and the two are
independent: a 10 µs deadline is unachievable if syndrome arrives faster than the decoder retires
it, however fast a single decode is.

    decoder_latency_ns   the per-decode processing time  -- stated by nobody
    decoder_bandwidth    the sustained rate              -- stated by nobody (Tier 5)

    and the loop latency the papers DO publish is derived from both, plus the link:
      loop = measure_ns + syndrome_bits / classical_data_bandwidth + decoder_latency_ns

The precedent for asking is in the papers themselves. GE2021 sizes its **factories** by exactly this
discipline, in shipped code:

    factory_pair_count = ceil(ccz_time / reaction_time / 2)

production rate matched against consumption rate, with the factory count *derived* from the match.
The same obligation for the decoder is one line of the same form — arrival rate (Tier 4, derived)
against `decoder_bandwidth` (Tier 5, declared). **The technique is the authors' own; only the
consumer is different.**

⚠ **State the obligation carefully or it is a slogan.** "The backlog grows without bound" is a claim
about `arrival / service < 1`. But the loop latency is a **deadline**, not an average, so a mean-rate
condition is necessary and not sufficient — a real statement needs the service-time tail, not just
the mean. Until that is written, the honest form of the obligation is the weak one: *this listing
demands X bits/µs sustained; the machine declares Y; X <= Y.* That is checkable today with the
machinery in `opSyndromeRate`, and it is the version to ship first.

### §7e. The consolidated block, and what changes in the tree

    machine { gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns,
              decoder_latency_ns: ?? ns, route_latency_ns: 1000 ns,
              classical_data_bandwidth: 9309664 bits/us, decoder_bandwidth: ?? bits/us,
              qubits: 12788 total, factories: 28 total, factory_qubits: 142688 total,
              max_parallel_gates: 12788 total, decoders: 12788 total,
              magic_state_latency_ns: 135000 ns }

    # DERIVED, and therefore ABSENT from the block by construction:
    #   cycle        = 4 × 50 + 550 + 250            = 1000 ns
    #   loop latency = 550 + bits/bandwidth + decoder_latency_ns
    #   the paper's two published numbers are BOTH in this comment, not in the block above.

Against §5b, the changes are:

| change | why |
|---|---|
| **`cycle_ns` is NOT added**, and the four atomic latencies stay **required** | §7a.1 — the cycle is derived; a machine block states hardware, not what a code makes of it |
| **the reaction time is NOT a key** — derived from `measure_ns`, `classical_data_bandwidth`, `decoder_latency_ns` | §7a.1 — as a declared constant it is inert; derived, it makes the classical link bind |
| **`decoder_latency_ns` KEPT, with its literal meaning** — the decoder's own processing time | it was being used for the reaction time, which is what made the name confusing |
| **add `decoder_bandwidth`** | §7d — the throughput half, which nothing today carries |
| **add `transport_ns`**, reconfigurable platforms only | §7a.3 — the term that governs CainXu and has no field |
| **rename** `bandwidth` to **`classical_data_bandwidth`**, unit **bits/µs** | §7c — the checks-per-cycle vs bits-per-µs hazard becomes a 1000× error at CainXu's clock |
| **replace** `routes` with **`qubit_routing_bandwidth`**, unit **qubits/µs** | §2b.5 — a concurrency count becomes a rate; applies only where qubits physically move |
| `factory_qubits` | §2b.2, and now §3.10 makes it urgent |

`derivedCycleNs` stays, and generalises: `cycle = gateLayers(code) × gate2q_ns + measure_ns +
reset_ns`, with `gateLayers` read from the `CodeSpec` rather than fixed at the weight-4 surface
value. A qLDPC listing then derives its own cycle from its own check weight instead of inheriting a
false equation. Nothing declares a cycle; every listing computes one.

**What this does NOT change.** Tier 3 stays ours and stays honest: `qubits`, `max_parallel_gates`,
`routes` and `decoders` are provisioning choices, no paper states them, and declaring them with the
preset's *"weakest bound that is not a fiction"* reasoning is the correct posture, not a compromise.

**Ordering.** These land before any listing declares a block, because §6e's warning stands: a block
asserting a machine the artifact was not compiled for is worse than no block. The sequence is
(1) settle §3.6's unit question, (2) land the units-in-syntax change and the two bandwidth renames,
(3) generalise `gateLayers` off the `CodeSpec`, (4) recompile each paper at its own `-d`,
(5) then declare the blocks, (6) then the `k_min`/`k_max` bounds of §5c.

### §7f. The two bandwidths, and why each needs a latency beside it

Renaming the two `bandwidth`s apart makes a symmetry visible that the single word was hiding. There
are exactly **two things that move** in this machine, and each needs *both* a latency and a rate:

| what moves | LATENCY — a deadline | BANDWIDTH — a rate | unit of the rate |
|---|---|---|---|
| classical data (syndrome out, corrections back) | `decoder_latency_ns` | **`classical_data_bandwidth`** | **bits per µs** |
| qubits (routing, transport) | `route_latency_ns` / `transport_ns` | **`qubit_routing_bandwidth`** | **qubits per µs** |

The two columns are independent and neither implies the other. A 10 µs reaction deadline is
unachievable if syndrome arrives faster than the link carries it, however fast one round trip is;
equally, a fast corridor does not help if the machine can only move a few qubits at a time.
**Every paper in §6e states at most the left column.** Both right-hand entries are Tier 5.

Both rates are computed the same way — **payload ÷ hold, peaked over the program** — which is
already exactly what `opSyndromeRate` does for the classical side (`bandBits o.reads` over
`opHoldNs`). The routing side needs the same function with the qubit-width of a `route`'s operands
as the payload. One shape, two instances.

⚠ **`qubit_routing_bandwidth` is per-architecture, and that is the point of §7a.3.**

* **Planar surface machines (GE2021, Gidney2025): omit it.** Lattice surgery merges neighbouring
  patches; no qubit physically moves. Routing is paid in **area** — GE2021 itemises
  `routing_height = 6` — and charging a movement rate as well would double-count.
* **Reconfigurable machines (CainXu): it is the governing term.** Atoms are physically transported,
  gates are ~0.4% of the 1 ms cycle, and the paper's own outlook concedes motion dominates by
  offering *"transport speeds that are potentially hundreds of times faster"*. It states no number.

A single `bandwidth` key could not express that split, because it had to mean one thing for both
platforms. Two named rates with stated units can: each architecture declares the ones that move it,
and omission becomes a claim ("nothing moves here") rather than an oversight.

### §7g. Units are part of the syntax — the rule, the vocabulary, and the refusals

**THE RULE. Every value in a `machine { }` block carries its unit, with no exception for keys whose
name already implies it.** `measure_ns: 550` is refused; `measure_ns: 550 ns` is the syntax.
The redundancy is the point: a name is a convention and a unit is a claim, and it is the claim that
the checker can act on.

**THE VOCABULARY.** Six unit tokens, and only six.

| token | dimension | used by |
|---|---|---|
| `total` | **dimensionless count** | `qubits`, `factories`, `max_parallel_gates`, `decoders`, `factory_qubits` |
| `ns` | time | `gate1q_ns`, `gate2q_ns`, `measure_ns`, `reset_ns`, `decoder_latency_ns`, `route_latency_ns`, `magic_state_latency_ns`, `transport_ns` |
| `us` | time | accepted spelling for a listing that prefers microseconds — see the conversion rule below |
| `bits/us` | classical data rate | `classical_data_bandwidth`, `decoder_bandwidth` |
| `qubits/us` | qubit movement rate | `qubit_routing_bandwidth` |

A count is `total`, never the plural noun. `decoders: 12788 decoders` reads as though the unit
carried information; it does not — the key already says what is being counted, and the unit's only
job is to say the value is a bare count rather than a rate or a duration. One token for every count
makes "is this a rate?" answerable by looking at one field.

**THE REFUSALS.** Each is a distinct failure and each must be reported as itself, not folded into a
generic parse error:

| input | verdict | why |
|---|---|---|
| `measure_ns: 550` | **REFUSED — missing unit** | the enforcement; a bare number is no longer a machine value |
| `measure_ns: 550 total` | **REFUSED — wrong dimension** | `ns` is a time; `total` is a count |
| `classical_data_bandwidth: 9309664 checks/cycle` | **REFUSED — unknown unit** | this is the exact historical bug (§7c): `syndromeBandwidth` is documented in checks/cycle and consumed in bits/µs |
| `route_latency_ns: 1 us` | **accepted, converted to 1000** | same dimension, exact integer conversion |
| `gate2q_ns: 1500 us` where ns precision is needed | **REFUSED — lossy conversion** | see below |

**⚠ CONVERSION IS ALLOWED ONLY WHEN IT IS EXACT.** `us` → `ns` multiplies by 1000 and always is;
`ns` → `us` divides and usually is not. A conversion that rounds is refused rather than truncated,
because silent rounding is the same class of defect as the silent unit mismatch this whole change
exists to prevent. If that proves annoying in practice the answer is to write `ns`, not to relax the
rule.

**WHAT THIS BUYS, CONCRETELY.** `Spec.lean:1036-1040` already documents that `syndromeBandwidth` is
*checks per cycle* while `opSyndromeRate` computes *bits per µs*, and that the two coincide only
because one check is one bit and this corpus runs at 1 cycle = 1 µs. **Both halves stop being true
at the 1 ms cycle CainXu's paper specifies** — ⚠ not at its listing, which is still compiled at the
1 µs default like all 30 in the corpus (§6a), so the hazard is pending rather than live. Today nothing in the language can express the difference, so
the mismatch lives in a docstring and is discovered by reading. With units in the syntax it is a
refusal at parse time, on the listing that has the problem.

---

### §7h. The decoder's latency as a function of its input (`decoder_latency_model`, 2026-10-10)

`decoder_latency_ns` is one number for every decode, whatever it reads. A decoder's work grows with its
input, so the machine may instead declare the latency as a function of a job's input bits `n`, with the
decoder's complexity and its constants (owner decision 2026-10-10):

    machine { ..., decoder_latency_ns: 10000 ns, decoder_latency_model: 10000 + 1000*n/624 ns }

- **Grammar.** The resource-expression grammar over naturals: decimal integers, `n`, `+`, `*`, `/` by a
  positive constant (floor), `^` by an exponent that does not read `n`, parentheses, and `log2(x)` =
  ⌈log₂ x⌉ (0 for x ≤ 1; printed `log2[x]` in a listing). `-` and `%` are refused, so the latency never
  falls as the input grows. Examples: `10000 + 2*n` (linear), `5000 + n*log2(n)/4` (n log n),
  `10000 + n^2/1000000`.
- **A batch decode** of `n` bits lasts F(n) after its input. As with the constant, the input is taken
  during the latency when it fits at the decoder's rate (`decoder_bandwidth`, else the link's), and in an
  input phase before it otherwise (`input_ns`).
- **A streamed decode** (`decode_syndrome rounds=R bits=N streamed window_ns=W`, the staged compiler's
  opt-in `stream-decodes`; `docs/design/STREAMED_DECODE.md`) takes its syndrome while the rounds run, in
  jobs of `decoder_window_rounds` rounds (all R without the field). After the last round it lasts F of the
  last job's bits, ⌈N·min(w, R)/R⌉, and holds ⌈F / (W·w/R)⌉ decoders so that the jobs keep pace (more when
  the bandwidth needs them).
- **Without the field** every decode lasts `decoder_latency_ns`, as before; `decoder_latency_ns` stays
  required.

The staged compiler (`compiler/lib/inputs/decoder_latency.ml`, `Sysc_machine.decode_latency`,
`streamed_decode`) and the resource VM (`decoder_latency_model` in `ftq_vm/ocaml/resource_vm.ml`) read the
same text and compute the same numbers (`compiler/test/decoder_latency.ml`,
`ftq_vm/ocaml/test/cases/decoder_latency_model.cases`).

## §4. Decisions needed, in the order they unblock each other

**A. The one that blocks everything — §3.6.** Is `qubits` **logical patch slots** or **physical
qubits**? Supply maps to `maxPatches` (logical); `peakLive` counts undifferentiated register indices
over registers the artifacts index physically; the compiler sizes factory workspaces in *data*
qubits (`code.n = d²`) while the papers quote footprints (`2(d+1)²`). Three units, one comparison.
Every number in §6e and §7e moves depending on the answer.

**B. Adopt §7's tier structure?** ✅ **Settled — the machine block states hardware only.** The cycle
and the classical control-loop latency are both **derived and undeclarable**; the four atomic
latencies stay **required**. Remaining work is mechanical: generalise `gateLayers` off the
`CodeSpec` so a qLDPC listing stops inheriting the weight-4 surface equation.

**C. The renames, which are cheap now and expensive later.**

| from | to | why |
|---|---|---|
| `decoder_latency_ns` | **kept, meaning restored** — the decoder's own processing time | it was carrying the reaction time, which is what made the name unreadable; the reaction time is now derived |
| `bandwidth` | **`classical_data_bandwidth`** — *bits per µs*: how much classical data can be transmitted per unit time | checks/cycle vs bits/µs coincide only at 1 cycle = 1 µs; **CainXu's paper specifies 1 ms**, so this becomes a 1000× error the day its real machine is declared (its listing is still at the 1 µs default) |
| `routes` | **`qubit_routing_bandwidth`** — *qubits per µs*: how many qubits can be moved per unit time | a concurrency count and a rate are different quantities; and the rate is only meaningful where qubits physically move (§7f) |

**D. The new keys.** `factory_qubits` (§2b.2) is **already load-bearing** — the compiler emits
819-qubit workspaces today from a default no artifact declares (§3.10). `decoder_bandwidth` and
`transport_ns` (§7b Tier 5) are the two quantities no paper states and none can derive; adding them
is what makes the omission visible rather than assumed.

⚠ **`physical_error_rate` is deleted, not deferred.** It is a property of the *physics and the code*
— it is what sets the distance — and `d` is already deliberately excluded from this block for the
same reason (`machineTunables`: *"a code distance is a QEC-layer parameter and the system layer
knows hardware latencies and service capacities, not codes"*). Adding it would have reopened exactly
the layering §7a.1 just closed.

**E. Tier 3 posture — confirm.** `qubits`, `max_parallel_gates`, `routes`, `decoders` are
provisioning choices no paper states. I propose declaring them with the preset's own reasoning
(*"the weakest bound that is not a fiction"*) and labelling them ours. Confirm that is acceptable
rather than a gap to close.

**F. Defects to fix or keep as deliberate modelling:** §3.1 (`measure` bounded by nothing),
§3.3 (two route cost models), §3.4 (`ppm_rotate` reaches no factory supply check).

**G. §7c — the ceiling set to its own demand.** `syndromeBandwidth := 9309664 = 12788 × 728` is the
load the board generates, so that check cannot bind. Fix by declaring an independent supply, or keep
and document it as a derived column rather than a ceiling?

**Ordering, because it is not free.** A `machine { }` block asserting a machine its listing was not
compiled for is worse than no block. So: settle **A**, then land **B** and **C**, then recompile each
paper at its own `-d` and clock, then declare the §6e blocks, then the `k_min`/`k_max` bounds of §5c.
