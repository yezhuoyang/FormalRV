# `.qec` → `.sysprog` as a chain of verified passes

Status: design adopted 2026-09-28 (user decisions: new staged compiler beside R2; every
two-qubit gate routed; core path first, optimizations later as separate passes).
OCaml: `compiler/lib/qec_to_sys/sysc_*.ml`, executable `compiler/bin/qec_sys_staged.ml`.
Lean rulebook: `FormalRV/Compile/SysPasses/`.
Companion documents: [QPPM_TO_QEC_PASSES.md](QPPM_TO_QEC_PASSES.md) (the layer above, same
method), [SYSTEM_LAYER_DESIGN.md](SYSTEM_LAYER_DESIGN.md) (historical; its opcode table predates
the current `.sysprog` dialect).

## 1. Why

The production lowering `Rules2` (`compiler/lib/legacy_r2/rules2.ml`, 7,473 lines) is one recursive walk.
It threads a mutable clock, four cursors and about twenty global tables, and does everything at
once:

- protocol expansion (stabilizer rounds, surgery ladders, readouts, resource-state requests);
- system-call insertion (`request_ancilla`, `route`, `release_ancilla`);
- allocation (ancilla bases, invented records, loop pitches, call frames);
- scheduling (a serial clock ticked during emission).

About fifty `FORMALRV_*` flags change these jobs from inside the same walk. No Lean theorem relates
a `.qec` program to the `.sysprog` R2 emits. The existing Lean results about system listings are
checker lemmas, applied to small artifacts at one witness with loops and calls expanded.

Defects and gaps found while surveying R2 (2026-09-28; `file:line` refers to that date):

| # | Finding | Where |
|---|---|---|
| R2-1 | "Route before every 2q gate" is checked nowhere on the `qec_sys` path. The scheduler's route check raises `Unsupported`, which `optimize` catches, and it then keeps the input schedule. The OCaml VM has no route rule. Only the Python VM (`ROUTE_REQUIRED`) checks it, and it cannot run paper-scale listings. | `resource_schedule.ml:585-614,1191` |
| R2-2 | Opt-in paths emit two-qubit gates with no route: `--local-checks`, `FORMALRV_STANDARD_ROUND`, `FORMALRV_LOCAL_ENCODER`, the shared `|Y+>` encoder gadget, and the fan cat-tree helper CNOTs. | `rules2.ml:911,1036,4092,1153,2353` |
| R2-3 | "Request before use" (`Ssa_check.check_requests`) runs only from `bin/main.ml`, not from `qec_sys`. | `ssa_check.ml:1513` |
| R2-4 | A release that cannot be placed is written into `unreleased`, a table nothing reads. The leak is silent. | `rules2.ml:6306` |
| R2-5 | `check_representative` (a merge representative must commute with every check) is defined but never called. | `rules2.ml:1733` |
| R2-6 | Machine fields `routes`, `bandwidth` and `decoder_bandwidth` are copied to the output and never read. `max_parallel_gates`, `decoders` and `qubits` are enforced only by the scheduler, and only on concrete programs. Otherwise admission is deferred to the VM. | `rules2.ml:138`, `resource_schedule.ml:1137` |
| R2-7 | `FORMALRV_REPRESENTATIVE_LOGICAL` maps every symbolic logical index of a k>1 code to representative 0. This is a different operator unless the index is 0. | `rules2.ml:1660,1696` |
| R2-8 | `factory_autoccz` is never set, so every AutoCCZ request is refused. | `rules2.ml` |
| R2-9 | Idle maintenance inside a gadget maintains every data block of the program's header width. The callee reads caller state (`base + 2*n` in `GadgetLoop`), which breaks the encapsulation rule. | `GadgetLoop.sysprog` |

## 2. Inputs

The compiler has three inputs. All three are required.

- the `.qec` file: program, gadgets, declared codes and merged-code declarations;
- the machine `M` (`machine { … }` plus `spec factory…:` contracts):
  - latencies: `gate1q_ns gate2q_ns measure_ns reset_ns route_latency_ns decoder_latency_ns magic_state_latency_ns pauli_frame_update_ns`;
  - capacities: `qubits max_parallel_gates decoders factories classical_data_bandwidth qubit_routing_bandwidth ancilla_bandwidth`;
- the system specification `K` (`spec g: resource {…}` per gadget and `spec program:`).

Scheduling reads every latency. Route bundling reads `qubit_routing_bandwidth`, and preparation
batching reads `ancilla_bandwidth`. Admission reads every capacity. A machine field the
compiler does not read is refused, so no field can be ignored silently.

## 3. The pass chain

```
.qec,M,K ─P0─► QEC ─P1─► QEC✓ ─P2─► VPC ─P3─► VPC ─P4─► VSC ─P5─► ASC ─P6─► TSC ─P7─► .sysprog
          parse     admit      expand     maintain   syscalls   allocate  schedule   assemble
```

| Pass | Responsibility | IR out | Contract (checked by) |
|---|---|---|---|
| P0 parse | text → AST; machine and contracts typed | QEC, `M`, `K` | none (syntax) |
| P1 admit | code well-formedness (commuting checks, symplectic logicals); every merge representative commutes with every check; every logical index is below `k` with a declared representative; surgery protocol order; SSA of records and ports | QEC✓ | the program is unchanged; invariants `A1`–`A5` hold (§4.1) |
| P2 expand | each QEC statement → one **template instance**: physical gates and measurements on **virtual qubits**, plus classical ops | VPC | **quantum**: each template implements its statement up to a Pauli frame fixed by its records (`C2`, per code) |
| P3 maintain | policy: stabilizer rounds for idle live blocks | VPC | inserted ops are stabilizer measurements of live encoded blocks; ideal-semantics identity with fresh records |
| P4 syscalls | `request_ancilla` at each group's definition; `release_ancilla` after its last use; `route` before every two-qubit gate | VSC | judgement `⊢wc` (`C4`, §4.4) |
| P5 allocate | virtual groups → `ancilla` indices (SSA cursor, loop pitch, call frame); invented records → bands | ASC | injective in each namespace; within the declared totals (`C5`) |
| P6 schedule | start times and loop periods from `M`; list scheduling under capacities | TSC | per-qubit and per-record program order preserved; each trip fits its period; every capacity ≤ `M` (`C6`) |
| P7 assemble | gadget headers, spans, census, machine and spec blocks, printing | `.sysprog` | headers = computed totals; text round-trips |

Optimizations are separate passes (`O*`). Each rewrites one IR and has its own validator.
Examples: coloured rounds (P2 output), merged rounds (P2), concurrent extraction (a P6 policy),
parallel trips (P6). None is part of the core.

### 3.1 VPC: the virtual physical circuit

VPC keeps the control skeleton of `.qec`: sequence, ascending loop, runtime guard and call.

```
q      ::= D(e)              physical data qubit e of the data register (e = block·n + i)
         | G(g, e)           qubit e of virtual group g
g      ::= a fresh name, defined once (SSA)
gdef   ::= Group(g, w, kind)          kind ∈ {Phys, Port, Workspace, Helper, Check}
r      ::= Rec(c|syndrome, e) | Inv(c|syndrome, g, e) | Src(creg, e)
op     ::= G1(H|S|Sdg|X|Z, q)  | G2(CNOT|CZ|CY, q, q)
         | Meas(X|Z, q) → r     consumes q if q is a group qubit
         | Decode(rounds, r̄)   | Frame(r̄, [(q, P)])   | Parity(v, n, mask, r̄, r)
         | Magic(state, g)      | Rotate(±, e, magic, rounds, bits, [(q, P)])
v      ::= skip | op | gdef | v;v | for x∈[a,b) v | when r̄ v | call f(ē)
```

A group is a set of fresh physical qubits in `|0⟩`. It is named, not indexed, so "every ancilla is
allocated before use" is a property of names (§4.4). Indices are chosen only in P5.

### 3.2 VSC, ASC and TSC

- **VSC** adds three operations: `Req(g)`, `Rel(g)` and `Route(q̄)`.
- **ASC** replaces `G(g, e)` by `ancilla[base_g + e]` and `Inv(·, g, e)` by a band. Loop bodies are
  laid out at `base + (x − a)·W` and calls at the caller's cursor (`rv_pabase`, `rv_synbase`).
- **TSC** gives every operation a start time `@t` and every loop a period. Times inside a segment
  (a maximal run of operations with machine-literal durations) are `base + literal`. A loop, call or
  guard is a barrier between segments. Symbolic time therefore never needs a symbolic maximum.

## 4. Rules and contracts

### 4.1 P1 admission invariants

- **A1** Every code passes `Code.check_wf`: the checks commute pairwise, the logicals commute with
  every check, and `X̄ⱼ, Z̄ⱼ` form a symplectic basis.
- **A2** Every factor `P[F[b][ℓ]]` has `ℓ` literal and below `k`, or it is refused. For Y, `i X̄ Z̄` is
  Hermitian.
- **A3** Every merge representative commutes with every check of its block (the R2-5 fix).
- **A4** Surgery protocol order: `merge; extract; decode(syn); decode(c); split`, with the declared
  band sizes (`manc` 1, `mcheck_anc` 2r, `mout` 2r, extraction `parents·r·|S|`).
- **A5** Records and ports are SSA (`Ssa_check` over the QEC).

### 4.2 P2 templates (obligations 1 and 2)

Every template is a function of the code and the logical operands only. Here `r = d` is the
declared repetition count and `S` the declared checks. Each template:

- **Check `h`, uniform X:**
  `Group(a,1); H a; CNOT(a→d_i) for i∈supp h; Meas X a → s`.
- **Check `h`, uniform Z:**
  `Group(a,1); CNOT(d_i→a); Meas Z a → s`.
- **Check `h`, signed or mixed:**
  `Group(a,1); H a; [Z a if h<0]; C-P_i(a→d_i); Meas X a → s`.
- **Extract `r` rounds on parents `B̄`:** for each distinct parent and each round, every check of `S`
  in declared order.
- **Merge `P̄ = ∏ P_f`:** helper `h` in `|+⟩` from `prepare |+>`. Then, for each round:
  - joint check `c₀`: `H c₀; C-P_f(c₀→rep_f)`, plus `Z c₀` for a negative factor; `CNOT(c₀→h)`; `Meas X c₀`;
  - helper check `c₁`: `H c₁; CNOT(c₁→h); Meas X c₁`.
- **Split:** `Meas Z h`.
- **Destructive logical readout of `P[F[b][0]]`:** `Meas P` on every site of the representative.
  The outcome is the XOR.
- **Encoded preparation of `|0⟩` or `|+⟩` on a fresh block:**
  - `|0⟩`: the fresh physical `|0⟩` qubits, then `r` rounds of `S`;
  - `|+⟩`: a transversal `H`, then `r` rounds of `S`.
- **`|Y+⟩` on a fresh block:** a resource state, requested as `|T⟩` is: `Magic(|Y+⟩, g)` on the
  block's `n` qubits (`request_magic state=|Y+>`), no rounds. It is served by the machine's
  `spec factory_y` when declared, otherwise by `spec factory` (the `|T⟩` contract, one block out).
- **Magic:** `Group(g, n·k_state, Port); Magic(state, g)`. The delivery is the factory contract.
- **Frame / conditional frame:** `Frame(r̄, rep)` on the representative's sites with their axes.

**Template theorem (per code, checked once by `C2`).** Simulate the template on the
stabilizer state `|0⟩^{groups} ⊗ Φ(data, ref)`, where `Φ` is the Choi state of the data qubits.
Each measurement gets a symbolic outcome, so every sign is an affine form over GF(2) in the
outcome bits. The final group on `(data, ref)` must equal the specification's group after tracing
out the consumed groups:

- extraction: each check outcome equals the declared signed stabilizer on the input;
- merge: `c₀` measures `P̄ ⊗ X_h` and `c₁` measures `X_h`. The source outcome is the parity of the
  last pair;
- readout: the XOR of the transversal outcomes is the eigenvalue of the declared representative;
- preparation: the block is stabilized by `+L̄` and by every `±S` whose sign is affine in the check
  outcomes, i.e. up to a Pauli frame.

The equality may differ only by a data-side Pauli frame whose value is an affine function of the
outcomes. The frame is what an ideal decoder applies. Noise and fault tolerance are out of scope.

### 4.2a Symbolic logical indices, encoders and synthesized rotations

At the system layer everything is a concrete Clifford circuit; the `.qec`'s declared basis (its
`logX[j]`/`logZ[j]` rows) is what every logical operation is built from.

- **Representative helpers.** A merge or frame whose logical index is symbolic calls a helper
  holding every declared representative once: `logicalLadder<K>` (alternative j: the controlled
  ladder of row K[j] from the check qubit `cq` onto the block at `dbase`) or `logicalFrame<K>_<reads>`
  (alternative j: the frame update of row K[j]).  The alternatives are the IR's `Cases`, printed as
  the listing's `case sel:` (docs/design/DECLARED_TRIP_CLOCKS.md): exactly one arm runs, so its
  services are a maximum.  Size: linear in the declared basis (LP24: 1,480 rows per kind).
  C2 checks every alternative against the declared row (letters, targets, sign; a Y row recomputed
  from the X and Z rows).  A merge with a symbolic factor is simulated at one instance (distinct
  blocks; two symbolic factors on one block at different representatives, so the product is not
  the identity).  Every other instance follows by the **template lemma**: the ladders of the
  factors compose to the control of their product (`Ladder.ctrl_list_prod`; a negative row is a
  `Z` on the control, `ctrl_neg`), and for any non-identity Hermitian Pauli P commuting with the
  checks there is a data-only Clifford U with U P U† = Z on one qubit, which commutes with the
  round's gates on the check and helper qubits (`ctrl_conj`), so a round verified for one such P is
  verified for all.  The product must be Hermitian at every instance: the `.qec`'s
  `commuting=proved`, otherwise a reported side condition.
- **Synthesized rotations** (`--opt synth-rotations` upstream).  Each word item is an ordinary
  `.qec` gadget (surgery with magic states and frames).  A rotation calls the word walk
  `synthRot<sign><shape>(e, wires, db)`: a loop over the word's positions whose body is a `Cases`
  on the listing table `synthCode`, each arm a call of that item on the wires; each position's
  record groups and the widest item's ancillas are placed by P5 per trip.  P6 declares the loop's
  per-trip step exactly (a derived listing table of the item spans at each position, `step` in the
  listing) and its span as the sum over the word's positions.  A wire is the factor's
  flat qubit index (`LogicData[(db + W)/k][(db + W)%k]`).  Without items in the `.qec`, a rotation
  is still the opaque `ppm_rotate`, and one with a symbolic logical factor is refused.
- Helpers the compiler introduces (round helpers, when no contract is authored for them;
  representative helpers; walks) get derived headers and contracts: their own span
  (a walk's with its tables at their maxima), their measured peak services (the machine's for a
  service an operation of symbolic demand may use), and the qubits they may borrow (block and
  checks for a round helper; the machine's for a walk).

### 4.3 P3 maintenance (policy)

In the core path, blocks are maintained where they are **owned**. A unit maintains only blocks it
allocates or receives as operands, while they are idle during that unit's extractions. A caller
maintains its own blocks across a call. A callee never names caller state (fixes R2-9). The pass is
selectable. Disabling it removes cost but not correctness, and the report says so.

### 4.4 P4 system calls (obligation 4): the judgement `⊢wc`

The state is `(L, R)`:

- `L` is the set of live groups;
- `R` is the set of live routes, each a set of qubits.

The rules walk the program in order:

```
Req(g):     g ∉ L                     ⟶ L ∪ {g};  R minus routes touching g
Rel(g):     g ∈ L                     ⟶ L \ {g};  R minus routes touching g
Route(Q):   every group qubit in Q is live ⟶ R minus routes meeting Q, plus Q
G2(q₁,q₂):  q₁,q₂ live;  ∃ρ∈R. {q₁,q₂} ⊆ ρ
G1(q), Frame, Rotate:   every group qubit is live
Meas(q) → r: q live;  if q ∈ G(g,·) is consumed, then g's use ends here
for x∈[a,b) v:  ⊢ v from (L, ∅) to (L, _); every group defined in v is released in v
when r̄ v:       ⊢ v from (L, ∅) to (L, _);  after the guard R := ∅
call f(ē):      L unchanged;  R := ∅   (routes never cross a call boundary)
end of unit:    L = L_entry            (no leak)
```

A route is invalidated by any later route, request or release touching one of its qubits. This is
the same rule as the Python VM's `ROUTE_REQUIRED`.

**Contract.** At every parameter point, every trace of a `⊢wc` program satisfies four properties:

- every two-qubit gate is preceded by a completed route covering both operands, with no
  invalidation in between;
- every group qubit is used only between its request and its release;
- every request has exactly one release;
- nothing is used after it is consumed.

Because loop bodies and guards start with `R = ∅`, the judgement is local: the checker needs no
arithmetic over symbolic loop bounds.

### 4.5 P5 allocation (obligation 3)

The widths are fixed by the templates:

| Construct | Physical ancillas | Records |
|---|---|---|
| check | 1 per check per round | 1 syndrome bit per check per round |
| extraction | `parents·r·\|S\|` | `parents·r·\|S\|` |
| merge | helper 1, checks `2r` | `2r` |
| magic | `n·k_state` for the port | none |
| readout | none | `\|supp rep\|` (the declared band) |
| rotation | its declared `ancilla[..)` | its declared `c[..)` |

`C5` recomputes every width from the code and the template, independently of the allocator. It
checks equality with the declared band, disjointness within each namespace (SSA), and that every
access lies below the unit's header totals.

### 4.6 P6 scheduling (obligation 5)

Every operation has a duration from `M` (the same table the VM uses). Operations are ordered by
dependences:

- two operations sharing a qubit, in program order;
- a record writer before its readers;
- `Decode` before a frame or parity that reads the same records;
- a route before the gates it licenses.

Inside a segment, a resource-constrained list scheduler places each operation at the earliest time
at which every service stays within `M` over the operation's interval. The services are the VM's:

- gates 1 per gate;
- decoders 1 per decode;
- factories 1 per magic request;
- classical `⌈1000·bits/dur⌉`;
- routing `⌈1000·qubits/dur⌉`;
- ancilla `⌈1000·qubits/reset⌉`.

A loop's period is its body's span, so trips do not overlap. A call occupies its callee's declared
span.

**Contract (`C6`).**

1. For every dependence `a ≺ b`, `start(b) ≥ start(a) + dur(a)`.
2. Every loop body fits its period.
3. At every instant, every service is at most its capacity, and live qubits are at most `M.qubits`.
   This is checked symbolically where the peak is binder-free, and at the file's witness otherwise.

Two consequences:

- **Semantics.** Rule 1 preserves the order of every pair of non-commuting operations (they share
  a qubit or a record), so the timed program has the program-order semantics.
- **System calls.** `⊢wc` is a per-qubit-order property. Rule 1 preserves per-qubit order, so every
  timed trace still has each route before its gates, each request before its uses, and so on.

### 4.6a Optional passes (`--opt a,b`)

Each is off by default, is selected by name (`qec_sys_staged … --opt pack-calls,late-items`),
and changes only cost, never semantics. An unknown name is refused.

**`pack-calls` (P6).** By default a call is a barrier. With this pass a call is placed inside its
segment like an operation, when the VM's judgement of overlapping calls can be met from facts P6
already has:

* **Footprint.** Every qubit and record band the callee (and its callees) may touch, summarized
  once per unit in its formals and instantiated at the call by substituting the arguments.
  Loop-dependent addresses are hulled over the loop range (`Gexpr.extremes`), and the literal
  offsets of one signature are merged into runs. Every qubit is a write, so the call waits for
  every earlier access to its footprint, and every later access waits for the call's whole window.
  The VM requires disjoint child footprints and ready borrowed qubits; both follow.
* **Span.** A literal at the call.
* **Services.** The contract profile that the VM reserves over the call's whole window: authored
  where a contract exists, otherwise derived exactly as the helper's printed contract is.
* **Private ancillas.** The callee's measured live-ancilla peak (through nested bodies and its own
  calls), or every address it may open instantiated at the call, whichever is smaller. They are
  live over the window, against the unit's live-ancilla budget. A unit without a budget packs only
  calls that hold none.
* **Routes.** A call routes and opens qubits of its footprint, so it starts after the last gate of
  every route it may touch (the route shadow), as a route or request does.

Anything not summarized stays a barrier: a recursion, a symbolic hull, a missing or over-capacity
contract, a call that does not fit the room. C6 re-checks every segment with the calls' profiles
and reservations included. An authored contract whose profile exceeds the machine is refused in
every mode: the VM would reserve it for every call.

**`unroll-small` (between C2 and P4).** A loop whose trip count is a literal n is replaced by its
n bodies with the index substituted: always when n = 1 (one copy, nothing grows), and when
1 < n ≤ 8, the body has at most 64 statements and defines no group. A loop of 0 trips is dropped.
Every loop is a barrier in P6, so an unrolled body joins its segment and overlaps independent work.
C2 has already checked the body; substitution does not change a template.

**`pipeline-loops` (P6).** A loop whose body schedules as one segment (no barrier, every time a
literal offset from the trip's start) may start trip k+1 before trip k ends. The period P is the
least one at which three conditions hold:

1. **Program order across trips.** Every pair of operations x in trip k and y in trip k+d that may
   touch a common qubit or record (one of them writing) stays in program order:
   d·P + start(y) ≥ end(x). A route counts until the last gate it licenses, so no trip opens,
   routes or releases a qubit while another trip's route over it is in use. Trips are compared
   with the index written lo + w (w ≥ 0), because an address `c·(v − lo)` is a truncated
   subtraction, opaque to the linear forms until then.
2. **Exact capacity.** The superposed overlapping trips keep every service and the live ancillas
   within the machine and the budget. C6 re-checks the superposition, and its peaks are the unit's.
3. **The VM's rule.** The VM admits overlapping trips by charging each of the ⌈S/P⌉ overlapping
   trips its whole peak (services and private qubits) for the whole trip. P also keeps that
   product within the machine, a coarser condition than 2 and reported to the VM's owner. Where an
   authored contract reserves a whole service, no overlap is admissible.

The loop lasts (n−1)·P + S for n ≥ 1 trips of span S. The VM checks the overlap itself
(`LOOP_RECORD_NOT_READY`, `LOOP_BORROW_OVERLAP`, `LOOP_PRIVATE_ALIAS`). Example: 18 trips of a
Steane round plus its decode take 364,520 ns instead of 704,520 ns, admitted by both VMs, on a
machine whose routing and ancilla bandwidth exceed the round contract's.

**`colour-rounds` (P2).** A round's checks are emitted colour by colour: a greedy colouring, largest
degree first, of the graph in which two checks conflict when their supports share a qubit. In declared
order, neighbouring rows share data qubits, so program-order list scheduling chains them row after row.
On GE2021's paper system machine that is 29 waves, and a d = 27 round spans 35,525 ns. In colour order
every check of one colour runs together, and the round spans 5,625 ns. The stabilizers commute (A1), so
the order of their measurements is immaterial. Each check keeps its index j (ancilla `abase + j`,
outcome `cbase + j`). C2 now identifies a check by the one outcome it writes and requires every declared
check exactly once. R2 has the same pass (`--colored-rounds`). What remains of a round is the machine's
route latency (1 µs), paid once per colour, plus reset and measurement.

**`route-rounds` (P2, P4, C2).** A round requests every check ancilla first, then runs every
preparation, every ladder (in colour order) and every measurement. Its gates are then one run, and P4
covers that run with one route over the union of its qubits when the union fits the machine's route
capacity (instead of one route per ladder bundle). The grouped round is emitted only when the round
helper's contract has room for every check ancilla at once; otherwise the round keeps one check at a
time. C2 returns every operation of a grouped round to the one check ancilla it acts on and requires
that every qubit sees its operations in the checks' order. The grouped round then has the dependency
graph of the checks run one after another, and each check is simulated against its row as before.
GE2021 system machine, d = 27: a round goes from 5,625 ns to 2,575 ns. The rest of the round is one
route (1 µs), the reset, the measurement and the ladder chain.

**`parallel-decode` (P2).** A syndrome decode whose band is k whole block slots (k · rounds · |S|
bits, as an extraction lays them out) becomes k decode jobs, one per block, in a loop whose trips read
disjoint slots. With `pipeline-loops`, the jobs run on separate decoders at once. Every job is still
charged its input transfer at the decoder bandwidth, its latency, one decoder and the classical rate,
so the machine's decoder count bounds the parallelism.

**`cell-decode` (P2, P6; 2026-10-12, F73).** Off unless named; with `parallel-decode`.
- **Cells.** `Code.decode_cells` derives the decode cells of a list of checks: the run length c when
  the checks, in their declared order, fall into two or more runs of c consecutive checks, each run
  connected through shared qubits, with no qubit shared between runs. A cell's syndrome comes from
  qubits no other cell's does, as a block's does: the inner patches of a concatenated or yoked block,
  extracted without the outer checks that join them. Nothing is declared and no syntax is added.
- **Jobs.** An extraction whose parents are all surely present keeps its syndrome layout for its
  decode (`Sysc_expand.decode_plans`), whatever the parents' codes. Its decode is then one job per
  parent block and, for a block with cells, a loop of one job per cell whose trip reads the cell's
  bits of every round (a decode with one band per round, the VM's own form). The jobs read exactly
  the bits the one job read. It applies when the rounds are a literal of at most 256 and some block
  has cells; otherwise the decode is as without the option.
- **Windows.** Each of these jobs names the round helper whose calls wrote its bits (the staged IR's
  `Decode` carries it). With `stream-decodes` its window is the rounds times that helper's span, not
  the rounds times the shortest round helper's span of the compile (STREAMED_DECODE.md): a block
  with slow rounds is charged the decoders its own rounds need.
- Idle maintenance and its contract are unchanged.

**`memory-tails` (P6; 2026-10-12, F75).** Off unless named. A listing compiled with it is admitted only
by a VM run in the mode `--memory-tails` (VM_PEAK_STAIRCASE.md §9): without the mode the VM charges
a loop whose trips overlap one whole peak per trip in flight, and a call its peak until it returns.
- **Tail.** The tail of a level is, at each time, the largest level from then on: a curve that never
  rises. Under the VM's mode a trip in flight is charged what its body still holds at its age, the
  tail at that age, and a call laid at an exact time its callee's tail.
- **Units.** A scheduled unit records its tail, read from its own listing (`unit_tail`): its requests,
  releases and factory workspaces at their times, a call as its callee's tail (a box at its live peak
  when the callee has none), a loop of literal count and period as its trips. A unit has no tail
  when a time or a count that holds ancillas is not a number.
- **Pipeliner.** The trips in flight at period P are bounded by the sum of the trip's tail at 0, P,
  2P, … (`tail_sum`) instead of ⌈S/P⌉ peaks, and the loop adds that sum to its unit's live peak. A
  call that is an item of the trip counts by its callee's tail (`call_events`). Not with
  `adaptive-pitch`.
- **The compile is not the judge of the qubit budget.** The scheduler counts the ancillas a unit
  requests; the VM also charges each held patch its maintenance (its measure qubits). A listing whose
  trips overlap more than the VM's rule admits on the machine is refused by the VM, as before.

**`late-prep` (P6; 2026-10-12, F76).** Off unless named; with `late-items`.
- **What moves.** The late pass (§4.6d) moves an item to the latest start no later item forbids, but
  not an item that holds ancillas of its own. The rounds that follow a preparation hold their measure
  qubits, so they stayed where the list scheduler put them, as early as possible, and with them the
  patch's request. With the option the late pass also moves those rounds (the loop
  `Sysc_expand.reencode` writes, known by its binder `Sysc_expand.reencode_binder`), when the block is
  no data block, to the latest start before the first later item that conflicts with them: the
  block's first use. The request follows by the existing rules.
- **Bounds.** The rounds move only toward a later use (rounds nothing later uses stay), within every
  service and the unit's contract at the new place, and within the live budget with their own
  ancillas counted there. They still end before each later item that depends on them starts.
- **What does not move.** The rounds of a merge's extraction: they are the rounds of one merged block
  on its parents and stay together. No other item that holds ancillas.
- The segment's end and every other item are unchanged, so no unit is slower; a fresh logical
  ancilla is held, and maintained, from just before its first use instead of from its unit's start.

**`wide-loops` (P6; 2026-10-13, F77).** Off unless named; with `pipeline-loops`.
- **The bound.** The pipeliner overlaps the trips of a loop when no two of them conflict, and it
  compares the items of two trips pair by pair: its work grows with the square of the body's size.
  A body of more than 256 items was therefore left as it is, one trip after another. With the option
  the bound is 1,024 items.
- **Nothing else changes.** The conflict proofs, the service bounds and the live budget are the
  pipeliner's own; a body under 256 items is scheduled as without the option.
- **Cost.** The compile time of a loop over the old bound: on Gidney2025 the whole compile takes
  about 16% longer (an AND of 496 items, compared pair by pair).

**`guard-windows` (P6; 2026-10-13, F78).** Off unless named; with `pack-loops` and `pipeline-loops`.
- **The window.** A packed guard is one item of its segment, and the pipeliner took it as touching
  every entry of its footprint from its start to its end. Two trips whose guards meet on one block
  then ran a whole guard apart, however short the time each guard spends on that block. With the
  option a packed guard has what a packed call has (call port windows, below): while its body is
  scheduled, the items of the body's top level are logged with their accesses and intervals (a
  barrier with the footprint of its source statement, over its whole span), and each entry of the
  guard's footprint gets the hull of the logged intervals of its own signature. An entry that no
  logged access meets keeps the whole span; a guard with a logged time that is not a literal offset
  from its start has no windows. A logged access that matches no entry of its space, or whose
  length is symbolic, widens every entry of that space (F80: it failed narrow before). The
  guard's read of its selector opens the entries it meets at the guard's start and closes none:
  an entry only the selector meets is held for the whole guard.
- **What the pipeliner reads.** Two trips' guards on entries that may overlap: the later trip's
  window opens no earlier than the earlier trip's window on that entry ends. A window that opens
  with its guard opens at the read of the guard's selector (F67). Nothing else reads the windows:
  the guard is placed whole in its segment, and its span, its services and its live ancillas are
  those without the option.
- **The check is not the windows.** The order of two trips on a common cell is proved by C6 trips
  on the listing, operation by operation, inside guards too (F32); a pair it cannot prove is listed,
  and so is a loop it cannot read (F79), whose order is then the VM's to judge.
  For that, C6 trips reads the ranges of the loops around the loop it compares (always, not an
  option): each enclosing index v with lo ≤ v ≤ hi − 1. An inner loop's address
  `(k + a − (1 + v)) − 1280` is linear only once v ≤ k − 1 is known; until then its block was not
  proved apart from any other, and every overlap on it was listed `C6 trips unverified`.

**`cat-checks` (P2).**
- **Family merges.** A family merge's product check (`* PROD v … . F[v]`) is measured through a cat
  state: one check qubit per member plus a root, prepared in ⌈log₂ m⌉ doubling layers (layer l:
  CNOT k_i → k_{i+2^l}). Each member's ladder runs from its own cat qubit. Every cat qubit is read
  in X into an invented record band, and one record parity writes the declared outcome. The layer
  count is read from a listing table indexed by the cat size (the syntax has no logarithm). C2
  certifies the family at one member (a cat of two, one layer); the members' ladders compose
  (`Ladder.ctrl_list_prod`) when their blocks are distinct, which is reported as a side condition
  (the canonical product's `blocks=distinct`).
- **Literal merges.** A merge of literal factors only, whose product has more than 8 sites, is
  measured the same way. Its ladder, in factor order, is cut into chunks of 4 gates, more when the
  cat's parity (m + 1 bits in one frame update) would exceed the machine's classical capacity. The
  cat has literal size and literal depth, and C2 simulates it as emitted. On GE2021 a Z⊗Z merge of
  two d = 27 patches goes from one 54-gate ladder (4.35 µs per round) to 14 chunks.

**`round-major` (P2).** An extraction over several parent blocks runs round by round: in each round,
every present block's round, the always-present blocks first. Previously it ran all rounds of one
block and then the next. The present slots name distinct blocks (a later slot on an equal block has
presence 0), and every call keeps its own ancilla and syndrome slice. The two orders therefore differ
only by commuting operations on disjoint qubits and records, and with `pack-calls` the blocks' rounds
run together.

**`trip-clocks` (P6).** A loop whose trip span depends on its index declares that span as its trip
clock (`step S(v)`, DECLARED_TRIP_CLOCKS.md), and lasts the sum of its trips instead of trips × the
largest. Trips stay serial; only the clock is exact. It applies only where the VM sums the steps in
closed form: the index occurs in sums, products, table reads and bounded sums, never under `/`, `%`,
`^`, a table maximum or a conditional. A bit of a constant, `c / 2^i % 2`, has no closed-form sum:
`GE2021Masked` then gets `NONUNIFORM_LOOP`, and such a loop keeps its uniform period. On GE2021 the
IQFT's rotation loop charged every one of the nE·(nE−1) pairs the longest synthesized word: 1.44×10¹⁶ ns (166 days) at the A.2 point. With the clock,
only the depth ≤ 32 pairs cost anything.
Sum binders in spans are numbered across units: a callee's span is substituted into its caller's, and
a per-unit numbering captured the caller's binder of the same name (found on the IQFT).

**`peel-first` (after C2).** A loop whose first trip differs from the others only through
presences (`1 - (1 - (1 - k))` for the first trip, `1 - (1 - k)` for the rest) becomes its first
trip, guarded by the loop being nonempty, followed by the loop over the rest with its index written
`lo + 1 + v`. A truncated difference `a - b` is folded to 0 where `b ≥ a` at every natural
valuation, so both copies get literal presences. The two forms run the same trips in the same
order, and the peeled copy's groups are renamed. On GE2021 the spacelike MAJ and UMA chains charged
every step both variants: 8.86 ms became 4.43 ms per MAJ step.

**Cat readout (with `cat-checks`).** A literal cat is written out straight-line, so its round is
one run and one route (nested layer loops also triggered a VM hull imprecision reported as
`DOUBLE_ALLOCATION`). Its X readouts go into one invented band for the whole merge. One decode reads
that band, because a record parity consumes decoded records only (Python VM `DECODE_REQUIRED`). One
parity per round then writes the declared outcome. The decode and the parities are deferred past the
merge's extraction and flushed before any other statement, loop, guard, call or scope end, because
they touch only the invented band and the outcome records. The cat size is capped so that its parity
(m + 1 bits in one frame update) fits the classical capacity.

**`local-rounds` (P4, C4, L1, L2b; formalrv-39, applied 2026-10-05).** The owner decision of
2026-10-04: syndrome rounds inside one planar patch are not routed; only gates between patches are.
- *Rule.* It applies to a round helper whose every check lies in one patch, read from the code's
  declaration and the helper's phase alone (`Sysc_expand.local_round`, 2026-10-20: for some tile width w
  whose square divides n, the block is tiled into w x w patches in index order, and every check the helper
  measures, its code's or its phase's, is exactly the data qubits of one face of one tile's row-major grid,
  no two checks on one face of one tile). One planar patch is the case w*w = n (`Sysc_expand.planar_patch`);
  a yoked block's inner phase, its checks inside d x d patches laid out patch by patch, is tiled with w = d,
  and its outer phase, whose checks join patches, is not local. Before 2026-10-20 the rule was read per code
  (every phase's checks one planar patch), so the yoked inner rounds kept their routes and the outer rounds
  their checks' routing: under `derive-contracts` Gidney2025's seven yoked blocks needed 1,260,140 of the
  machine's 121,680 qubits/us. The exemption rests on C2 as before: C2 holds every gate of a round helper
  to its check's template, a measure qubit and the data qubits of its face. In such a helper a two-qubit gate with
  both operands in the helper's own extraction (the block `dbase + i`, i < n, and the ancilla groups
  it requests itself) needs no route. This includes gates between two of its ancillas (cat checks):
  the decision treats the whole extraction as local, and no checker derives their adjacency.
- *Who checks.* P4 emits no route for those gates. C4 derives the same set from the helper's name,
  code and definitions, and only for a body with no route operation at all. L1 does so on the listing.
  L2b proves that every call of such a helper names one block of its code that the caller holds: a
  data-family block (`b = base + k*n` within the family's extent, or aligned only in a single-code
  layout), or a block of a `patch`-tagged request not released before the call ends. A call it cannot
  prove makes the helper keep every route (the compile runs again) or the listing is refused.
- *A data call in a multi-code layout (2026-10-10).* A gadget placed in a family addresses its wires
  from its data base, and a round call on the strided wire `base + 3*k` is inside the family only
  if `rv_database + base + 3*k` is below the family's end at every trip. The `.qec` states the lower
  end of a placed gadget's footprint always; with `prepare_qec --opt family-extents` it also states
  the upper end, quantified over the trips the footprint was bounded over
  (`∀ t1 < W . rv_database + (base + 3*t1) + 1 ≤ 1695`; `Lower_passes`). Both hold at every call
  because each call site's footprint is proved inside the family when the gadget is placed
  (`Data_footprint.assign`). L2b reads a unit's unquantified conjuncts first; for a data call they
  do not prove, it instantiates the unit's quantified conjuncts with no premise at the binders of
  the loops around the call whose trips are proved below the bound, and tries again. Test:
  `compiler/test/family_extents.ml` (a two-family fixture, with two controls: a conjunct over one
  trip fewer, and one ending a wire later, prove nothing).
- *The names L2b makes (2026-10-11).* To compare a call with another statement L2b renames the other
  statement's loop binders apart and names the two trips of a loop both are in. These names are numbered
  by the loop's node in its unit (`rv_l2br<node>_<binder>`, `rv_l2bw<node>`, `rv_l2bd<node>`; the bound
  name of a sum over a loop's steps is `rv_l2bstep<node>`), not by a counter over the listing: the names
  made in a unit do not depend on the units read before it, and two statements compared twice get the
  same facts. A made name is tested new among the facts and scopes it joins (`Sysc_listing.made_name`:
  another name is taken otherwise, and counted in the `SYSC_L2B_STATS` lines, where it reads 0 on every
  reference); a unit in which the listing itself has a name of the form `rv_l2b...` proves nothing, as
  before. Test: `compiler/test/pass_state.ml`.
- *Rests elsewhere.* "Inside the register" for an aligned-only data call rests on the VM's register
  bound and on K6; the `patch` tag is trusted (K6 ties it to the compiler's block).
- *Always on.* L1 checks that the program header prints the data width of the `.qec` layout, and
  refuses with both widths named; the VM bounds every data operand by the printed width.
- *Scheduling.* A planar round helper with an authored contract is scheduled within it
  (`Sysc_schedule.round_contract`): an unrouted round packs its gates densely.
- *Effect and gates.* GE2021 with the option: 13.604 d against 16.304 d (compiler-checked, not
  VM-admitted). Option off is byte-identical on the corpus in both maintenance modes; 157 route
  mutants on four examples, with and without K6, are all refused. Not done: the Python VM's
  exemption and the Lean syscall judgement; under `--maintenance none` or `explicit` the
  logical-ancilla rounds keep their routes (no `patch` tag is printed there).

**`derive-contracts` (P3, P6, printing; formalrv-39, applied 2026-10-05).** The user rule of
2026-10-05: proven specs are printed per gadget, tight, with no placeholder contract.
- *What it prints.* For every gadget a call reaches at the parameter point, one block of literals
  immediately before the gadget: `qubits`, `runtime`, `service_window: lo .. hi ns` and the six
  service peaks, each a bound over the called instances derived from P6's own tables
  (`Sysc_box`). `spec program` gets `qubits` and `runtime`. A gadget no call reaches gets no spec.
  The machine file's canonical text is printed first.
- *Rule.* Under the option the schedule depends on the machine file, `--point` and the options
  only: `--system-spec` and `--limits` are refused, `actual-services` is implied, and `--budgets
  FILE` is checked after derivation and read by nothing before.
- *Maintenance.* One declaration line (`maintenance background`, `explicit <round call>` or
  `none`). In background mode `spec maintenance` carries the round body, the loads of
  `Sysc_schedule.maintenance_services` (routing included when the round routes:
  `maintenance_routing`), and `decoders: k total, decode_batch_rounds: r total` (`derive-decoders`
  is implied, F44). The batch needs the machine field `decoder_window_rounds`: the VM refuses
  `decode_batch_rounds` on a machine without it (MAINTENANCE_DECODE), so `derive-decoders`, given
  or implied, under background maintenance on such a machine is refused at the start of the
  compile (finding S7 of `docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md`, 2026-10-11).
- *`qubits` (round 6, formalrv-39/92, applied 2026-10-06; `Sysc_qubits`).* Derived from the listing: the live peak of the scheduled body plus the sites the caller lends, per called instance, and at least every callee's value; guards, selections and loop trips are closed regions holding their peak over their extent. Option `region-qubits` gives the per-region figure today's VM measures, until the VM's per-instance check is installed. An always-on self-check (under the option) refuses a gadget printed above all its callers. The root figure is reported as an upper bound; the compile refuses only when background maintenance alone exceeds the machine. Replaces the scheduler's printed live count, which printed three GE2021 callers below their callees. Open: lent data counted as an address hull (11 GE2021 gadgets above 1.5 times the VM's figure); `spec program` qubits can be below the VM's root peak for a pipelined loop of k = 3 trips (2 in flight counted against the VM's 3); the scheduler's `live_peaks` of `synthItemZZ6` is suspected one cat block (21) short, which `private_bound` still reads for packing room.
- *The cost of the derivation (2026-10-10).* None of this changes a printed value. A sum of a known trip count is evaluated term by term; inside the contract derivation a sum met again at the same trip count and the same intervals of its inputs (the subterms of its body that mention no binder: every place where the body reads the environment) has the interval found the first time (`Sysc_box.with_sums`, `inputs`; `SYSC_BOX_CHECK=1` evaluates it again and compares; test `box_sums`). GE2021's inverse-QFT span, 2.5 million terms, was evaluated eight times: `C1 contracts` 363 -> 121 s. The instances of a gadget that calls nothing and differ only in addresses share one walk of `Sysc_qubits` (`address_formals`: a formal is an address when every occurrence of it is a term, by itself, of a site's index or of the base of a record band, a range carries it at both ends alike, and neither the folded width nor the span mentions it; `SYSC_QUBITS_CHECK=1` walks every instance and compares; test `qubits_shared`). A loop walked trip by trip whose body and step read nothing of the binder (it stands in addresses, at any stride: `trips_alike`) has its first trip walked and that region laid again at each trip; the same switch walks every trip. GE2021: `C1 qubits` 121 -> 16 s, the one-pass title compile 527 -> 169 s. Test `derive_checks` compiles two corpus programs with both switches on and requires the same listing and report. A round helper compiled alone for `reserve-maintenance` and again for its maintenance contract has its template check (C2) and its system-call check (C4) asked once in a pass (`Sysc.checked_once`: kept with the unit, taken only for an equal unit, the same `local_rounds` argument and no fact in force; test `checked_once`). Gidney2025's maintenance-contract stage: 25 -> 5 s a pass.
- *Not tight, declared.* `qubits` of a recursion that calls itself while holding ancillas is the
  machine's value; `runtime` and the window end are interval bounds past 64 trips of an argument
  loop, 1,024 instances, a recursion, or `%` and `/` of intervals.
- *Gates.* Option off is byte-identical on the corpus in both maintenance modes (owner's run) and on
  330 of 330 cases in five configurations (author's run). Option on was gated by the author with a
  prototype VM in strict mode (every printed field at least the measured one; every tight field
  minus one refused). That VM is not installed, so no printed contract is VM-checked by an
  installed tool yet, and the Lean reader does not parse the new blocks.

**`over FAM[PLO, PHI)` on a family merge's extraction (P2, L2; R1 clause by formalrv-54, owner decision 2026-10-06; S1 phase 2 step (i)).** R1 prints the clause for family merges on codes with k > 1: the members are extracted per BLOCK of the block range [PLO, PHI), not per member, and the band is (fixed parents + PHI - PLO) x rounds x checks.
- *Lowering.* Per round, one call of the round helper per block b of the range, on block PLO + b, in slot P + b of the band; the blocks of one range are distinct, so their rounds may run together. A block of the range that no member names, or whose members are all unselected, is extracted too: an over-count of at most the range's width per round, never an omission.
- *Coverage, the authoritative check.* P2 proves, under the unit's carried requires, that every member's block lies in the range (`range_covers`): from the bounds of the member's block index over the family (interval arithmetic, divisions tight), with (a + b)/k <= a/k + b/k + 1, or by numerators under a common literal divisor k (PLO = y/k, PHI = y/k + X/k + c with c >= 2: x_min >= y and x_max <= y + X; or PHI = y/k + c, the width folded to a literal in a copy of the gadget with the family's size pinned: x_min >= y and x_max <= y + (c - 1) k, the exact bound, test `family_range`). A member outside the range would lose its block's checks from the merged code; P2 refuses. The second proof relies on R1 printing PHI in that shape (R1 commit 8aae09d3 notes it). P2 also refuses `over` on a non-family extraction or naming another family; in a multi-family file it is refused (not lowered yet).
- *Checks.* L2 takes the members' rounds as rounds x (PHI - PLO), read off the clause; L3 matches the band's writes syntactically. A round on a wrong block (the block argument of a round call) is checked only by K6, as for every round call today.
- *Effect.* The small shared-block test: 55.3 ms per member removed. CainXu's lookup (unaryQROMSegCoh, paper point, 3 blocks): the merge's closed form 34,368,000 W ns to 11,544,000 W ns + the block rounds, about 70.4 s to 23.9 s per merge at W = 2,048 (compiler-checked through P6 of that unit, not a full compile). Controls: the range shifted by one block refused; 220 of 220 listing mutants refused. GE2021 and Gidney2025 get no clause (their .qec unchanged): the GE2021 listing compiles unchanged (md5 2c7f56a5); Gidney2025 was not recompiled.

**`mask=input` lowered as run-time selection (P2, L2, C2; 2026-10-07, S1 phase 2a part 1).** A family whose mask reads a table carries `finput` and, since formalrv-54's source frame (a94c2bf7), a source cell base `fsrc`: member v of an execution reads host-input cell `fsrc + (v - flo)`. Until now P2 ignored `finput` and lowered the mask like any other (`when_present` on the table read, a loop counted by the bit); the declared spans were already the upper bound (the member loop has a literal pitch, every member charged its slot; M6 l.7786), but the selection was the paper-point table at compile time. Now every member runs under a guard on its own source cell (`Sysc_expand.member_present`), in the merge ladder and in the members' extraction rounds; L2 counts every member of such a family (`member_weight`: guards are charged as taken); and C2's family reference takes member i's mask from the same source-cell bit the simulator gives the emitted guard, so the check covers every host input the instance modes draw. A `mask=input` family without a cell is refused (the installed CainXu .qec predates the source frame; the next CainXu compile uses a94c2bf7's output). Families without `finput` are unchanged by construction (GE2021 and Gidney2025 have none). On formalrv-54's CainXu .qec with source cells (a94c2bf7 frame, `srcframe/cx.qec`), at the paper point with the paper's options: P1-P5 pass and C2 checks the families as emitted (unaryQROMSegCoh 28 instances, 1.51 M operations, 3,557 s; cPrepMasked 31 instances, 577 s; all measure the declared product with each member's mask from its source cell), and P6 schedules unaryQROMSegCoh (SYSC_P6_ONLY, C5 off; 7,629 s in all). The full listing and its VM run are not done.

**`prefetch-magic` (`.qec` pass, P1, P2; user decisions 2026-10-07).** The papers run their factories continuously; a gadget that requests its own state when it starts makes a chain of calls pay the factory latency per link. Measured on GE2021 (same build, options and point): 16.304 d, and 14.711 d with every factory at 1 us, so at most 1.59 d (9.8%) is magic latency on the critical path, all of it in call chains (lookup recursion 52%, MAJ/UMA chains 42%, unlookup 6%); the factory-throughput floor is about 0.15 d. Syntax and admission are formalrv-54's (6591f030, 35cbe7cd): a header clause `magic_in |K> -> LogicalAncilla[lo, hi)` says the gadget's frame blocks [lo, hi) hold a delivered state on entry, and `Qec_magic_in.validate` accepts only the delivery shapes it documents. The pass (`Prefetch_magic`, `prepare_qec --opt prefetch-magic`) is the BASE CASE: a gadget whose body opens with its request (only `alloc`s before it), one state into a band it allocated, gets the clause and loses the request; every call is preceded by `alloc` and `1 magic |K>` into the callee's band at the call's logical-ancilla base. No statement moves across another, so no commutation law is needed (`alloc` is a no-op; Lean `enter_logical` makes the bands coincide). The pass keeps only what the validator accepts. Moving a request that is not first, or one trip ahead in a loop, needs the delivery half of the locality law (Lean, not proved yet; the Pauli half is proved, `FormalRV/Compile/Passes/Locality.lean`). Staged lowering: every `alloc LogicalAncilla` is a group of its own unit, so a clause's blocks are the CALLER's group. The callee gets one address formal `rv_magicin<i>` per clause and addresses the blocks as absolute qubits `QP(rv_magicin<i> + j*n + q)`; a call appends the address of the caller's group holding `LogicalAncilla[base + lo]` (every block checked contiguous in it). The address names the group's base variable, so P4 keeps the group live across the call and releases it after. P1 runs the validator and refuses the loop double buffer (a group living across two trips, which the staged IR does not have). Without clauses nothing changes (no argument, no formal). GE2021 base case: synthItemZ7, synthItemZZ6, cuccaroUMA, spacelikeFirst/Trip_cuccaroMAJ rewritten and validated; the lookup, the UMA spacelike variants, powerProduct and cuccaroMAJ wait for the delivery law. Test `compiler/test/prefetch_magic.ml` (7 checks).

**Fast P6 (formalrv-70, reviewed and installed by the staged-compiler owner, 2026-10-08).** P6's pipeliner compared every item pair, access by access (`pipeline all_free`: 5,511 s on Gidney2025's powerProduct), and the late placement scanned every later item for each movable one (5,056 s on the yoked round). Now: `conflict_matrix` answers `conflict` for all pairs at once (accesses by space; same-signature literal intervals swept; symbolic and negative lengths by class; the prover once per distinct cross-signature span pair, and below a bisected threshold where `Sysc_lin.rising` makes `provable_ge` monotone in the constant); `Late_index` answers the scan's least conflicting start; the live profile changes only on [t, t'); one substitution memo per shifted item; exact memos in `Sysc_lin` (`merge` by sort, `sig_terms`, lazy `two_facts`, `geq_by` keyed by the constant difference). Each returns the old answer (a check mode recomputed the old pair test and scan on every case during development). Gidney2025 fan8: 15.2 h to 6,018 s with `keep-routes`; the 66-case corpus identical in three option sets; LP24 window0 byte-identical (55 s to 24 s). The fan8 listing equals the old one up to 4 fresh binders offset by 27 (the global name counter no longer advanced by the discarded first run); a run without `keep-routes` to confirm the exact md5 is formalrv-70's. GE2021 (S-ACCX .qec, title machine, 23 options) compiled with it by formalrv-92 is byte-identical to the listing of the e9cea870-era binary (md5 a65ecc9b; 3,214 s, of which C1 contracts 2,349 s); CainXu has not been recompiled with it.

**`maintenance-routing=K`, `maintenance-classical=K` (with background maintenance; 2026-10-20).** The VM
charges every maintained block its contracts' services for the whole run (resource_vm.ml, maintenance
load), and `reserve-maintenance` reserves the same: B blocks times one block's load. A block's load is its
round helper's measured peak (or its checks' bits over its round), and a background round helper was
scheduled alone against the whole machine, so B blocks of a code whose round is bursty needed B times a
machine's worth. With the options, each round helper of a maintained code is routed (P4's route size), and
scheduled (P6, and checked by C6), within K qubits/us of routing and K bits/us of classical data as well as the
machine (`Sysc_schedule.background_caps`, read through `round_contract`); its printed contract and the body
the VM measures (`round_body`) are that schedule. The shares are inputs of the compile, chosen per machine,
and printed in the listing's options: a narrower share lengthens the round and leaves more to the program.
The helpers' names carry their codes from the families (a multi-code file), so the shares are set before P2.
Gidney2025 (q1054k, `derive-contracts`): with `local-rounds` per phase the yoked inner round is unrouted but
measures its 34,680 checks at once (classical peak 58,956 bits/us a block); with
`maintenance-routing=1000,maintenance-classical=20000` the outer round takes 27,750 ns at 1,000 qubits/us and
the inner 2,675 ns at 20,000 bits/us, and the reserve fits (classical 658,788 of 922,272, routing 7,000 of
121,680). Test: `compiler/test/local_round_tiles.ml` (the yoked fixture: tiles, a moved check, the shares on
the inner and outer contracts, a multi-code file).

**`keep-routes=H1+H2..` (with `local-rounds`; 2026-10-08, compile time).** L2b judges the final listing; a round helper with a call it does not prove keeps its routes, and the compile is run again from P1 with it routed (`Reroute`). Gidney2025's fan8 compile (15.2 h) ran twice for `surfaceRound__Surface` (`mxDescending`), the first run (4-5 h) discarded. The option names such helpers so they are routed from the first run. L2b still judges the final listing and still reroutes any other helper it does not prove, so nothing is assumed; naming a helper whose calls it would prove only routes more gates (an over-charge, never an under-charge). A name that is not a round helper of the listing, or the option without `local-rounds`, is refused. Off unless named. Open: run Gidney2025 with it and compare the listing with the double run's (byte-identical expected); deciding the routed helpers before P4 without naming them.

**The round-block check's kept judgement (with `local-rounds`; 2026-10-11, compile time).** A pass with no helper routed yet is judged by L2b twice: before the contract block is derived (so that a pass it does not prove is abandoned early) and on the finished listing. The two listings have the same parameters, gadgets, body and totals; they differ in the machine block and the contract block, which L2b does not read. The second judgement is now the first one's when that is checked, not assumed: `Sysc_listing.round_blocks_reads` takes a digest of everything `round_blocks` reads (of the listing its parameters, gadgets, body and totals; of the .qec its codes, its gadgets' names and requires and the program's formals; the machine and the code; and, outside its arguments, the file's codes, `local-rounds`, explicit maintenance, the units' requires, the listing tables, the prover's three switches and `Gexpr.tight_division`), and `round_blocks_or_kept` returns the kept judgement only for a listing with the same digest (Marshal writes sharing, so the comparison can only err towards judging again). Any difference, a diagnosis switch of the check (`SYSC_L2B_ALL`, `SYSC_L2B_TRACE`, `SYSC_L2B_STATS`) or a value that cannot be marshalled runs the check again; the replay tool always runs it. The report's `L2 round blocks` line ends with which of the two happened ("judged on the final listing", or "judged before the contract block was derived, the final listing equal in everything the check reads"); its counts are the kept judgement's. Test `compiler/test/round_blocks_trips.ml`: the compile of the test's program keeps its judgement and says so; the same listing with another machine and contract block is kept; a listing with the round call at other addresses, and one with a loop at half its period, are judged again, and the second is not proved. A pass that keeps a helper's routes from the start (`keep-routes`, or the second pass after a `Reroute`) has no early judgement and is judged once, as before.

**The round-block check's order of attempts (with `local-rounds`; 2026-10-11, compile time).** For a round call on a held block, L2b asks of every operation that may give ancillas back whether it is apart from the call's window in space or in time, and each answer is a disjunction of attempts. Four changes put the cheap or likely attempt first; none changes a disjunction's value. (1) A context (the facts of the call's and the operation's scopes, normalised) is built when a goal is first put to it: most operations are answered from the kept answers or by the plain comparison of the bounded times, before any goal. (2) "Apart in space" is two goals, the operation's range above the window or below it. A goal that fails costs a proof search (the prover splits on up to eight truncated subtractions) and one that holds does not, so the side the operation was last proved on (by operation and trip case; else the side of the attempt before) is put first (`quick_which`, `side_of`). (3) For an operation in another trip of a shared loop, when "in sequence" is already known (`within_trip` without slack is kept as true for the call, or for the operation: `within_trip_known`), the space attempt that the disjunction puts before it is not made. (4) In the same trip, after the quick space attempt: the bounded times in the shared scopes' facts, then space deeply, then the bounded times in all the facts, and last the times themselves, quick and deep (before: bounded quick, times quick, bounded deep, space deep, times deep). The quick attempt on the times held for no operation of either program measured and cost a search each (GidneyEkera2021: 98 attempts, 4.6 s); the bounded times in all the facts fail where space, deeply, then holds (Gidney2025 accx: 105 of 109), and a deep space answer is kept for the operation's later questions. The order in (4) is a choice by measured cost on these two programs, not a rule: a third program may measure differently, and any order of the five attempts gives the same answer. What the order can and cannot change: the prover's tables (atom names, sum classes, kept refuting points) are filled in the order goals are asked, so an order could change a later answer from "proved" to "not proved" or back, never its soundness; that it does not on the reference programs is measured, not argued (the check's counts, the listings, and the simplex line of the report). Measured on the judgement before the contract block, replayed on the dumped listing (`sysc_listing_replay`, `SYSC_REPLAY_L2B='*'`; two runs each, taken in turn on a machine that was also building Lean): Gidney2025 `Counterfactual_q1500k_accx` 54.2 and 59.0 s before, 23.9 and 26.2 s after (contexts built 37,459 to 9,894, quick goals 17,036 to 14,296); GidneyEkera2021 without `keep-routes` 35.5 and 33.1 s before, 14.9 and 16.0 s after (contexts 8,850 to 3,821, quick goals 7,574 to 6,084). The replay's output (counts and refusal text) is the same line for line: accx 5 data calls inside a family's extent, 369 logical-ancilla calls on a held block, 1 helper not proved; GidneyEkera2021 118 data calls aligned only, 183 logical-ancilla calls on a held block, none not proved. Tried and not kept: asking "in sequence" before the space attempt in every case (accx 46.5 s against 20.3 s: it fails 7,832 times, each through the costly tiers), and space deeply before the bounded times in the shared scopes' facts (GidneyEkera2021 31.8 s against 13.3 s: it fails 126 times, 20 s).

**Expansion on a code of many logical qubits (2026-10-11, compile time).** CainXu2026's LP24 is [[5278,1480,24]]: 1,480 logical qubits, rows of weight in the hundreds, and a |Y+> encoder of about 930,000 gates. Two things in the expansion grew with the square of such numbers and now do not. (1) `Sysc_expand.factor_row code kind j` (the declared signed row of logical j; a Y row is folded from X and Z) was computed again at every use: by each helper that spells a ladder or a frame out, once per logical index, by the dispatch limit, and by `fan_width`, which reads every index of the code at every merge with a symbolic index. Reading one row walks the code's representatives up to j and a Y row looks each site of X up in Z. The rows are now kept by (the block itself, kind, index) and `fan_width` by (block, kind, fan cap); a refusal is not kept, `Sysc_expand.reset` empties both, and a kept row is the immutable value the function returned. (2) `Css_prep.verify_y_plus` pulled each required observable (every check, logical Y0, every other logical Z: 5,302 on LP24) back through the encoder word, one at a time, 12 s at the expansion and again at the listing check. `Css_prep.pulls_back_packed` does the same pull-back for all observables together, one bit each, with the same formulas on sets of observables; `verify_y_plus` returns `Ok ()` when it says yes and otherwise runs the row-by-row function (`verify_y_plus_rows`, unchanged, the specification), which decides and names what failed. So no refusal or refusal text comes from the packed form; it can only confirm a yes. Test `compiler/test/css_prep_validation.ml`: the two agree on every one-gate change of four codes' encoders, on blocks refused before any pull-back, and on refusals that live beyond the first word of the packed form (surface codes of distance 9 and 13, a late check made negative or replaced by Z on one qubit). Measured on the decoded program, the compile stopped at the end of its expansion: 62.95 s, 27.72 s with the kept rows, 17.41 s with both (`synthItemZ21` 36.79 to 8.63 s, `synthItemZ5` 11.18 to 1.38 s); the heap at that point 1,389 to 1,483 MB (the kept Y rows). Found with a CPU profile sampled at allocation points (`Gc.Memprof`, as the VM's `FORMALRV_VM_MEMPROF_TIME`), in a private build.

**A heap budget (`FORMALRV_HEAP_BUDGET_MB=N`; 2026-10-11, compile memory).** CainXu2026's decoded program did not compile on the 32 GB machine: the compile was stopped at an 11 GB working set while its fan ladders were scheduled, and at 12 GB in the listing checks. Measured, the data were never that large. After a full collection the heap is 1.4 GB after the template check, 2.5 GB when the scheduler starts, 5.3 to 5.8 GB when it ends, 5.9 to 7.4 GB in the listing checks and 8.0 GB in the render; the rest was garbage the collector had not reached. Its pacing is a target, not a bound: with the space overhead set to 40 the heap still ran at 2.3 times the live data while a ladder was scheduled (10.0 GB against 5.2 GB; a collection forced in the middle of the ladder brings it back to 5.2 GB). `Compile_profile.heap_budget` (installed by `qec_sys_staged`, off unless the variable is set) makes a full major collection when the heap may have passed N MB, and after it only once the heap may be a fifth above what that collection left, so a compile whose live data exceed the budget slows down and does not collect without end. Two facts of the runtime shape it. The heap size it reports (`Gc.quick_stat`, and so the `heap N MB` of every `SYSC_PROFILE` line) is the size at the end of the last major cycle, not the size now, and says nothing while a cycle is long; the words given to the major heap are counted as they happen. So the heap is taken to be at most its size at the last cycle's end plus what the major heap was given since: exact right after a cycle, an upper bound until the next. And nothing in the compiler calls the test: it runs where the runtime's statistical profiler samples an allocation (`Gc.Memprof`, one sample a million words, no call stack), on the main domain, so no stage is without it (the worker domains of the template check are not held to it). It changes when memory is reclaimed, never an output. CainXu2026's installed stage (`.qec` e0363e2d, the committed machine, contract and point, the regenerate script's options) with a budget of 8,500 MB and the default space overhead: compiled for the first time, 779 s, peak working set 10.0 GB, 21 collections forced (79 s); expansion 16 s, template check 104 s, scheduler 229 s, listing checks 275 s, render 86 s; listing 706 MB (0d49e288). The variable's value is a positive whole number of megabytes; a value that is set and is not one (`8.5G`, `8500MB`, 0) refuses the compile at its start, because a budget that was asked for and is not in force would be learnt of at the memory it was meant to prevent. The right N depends on the machine (8,500 suited 16 GB free; on a larger machine it would only slow the compile), so it is a choice of the run and is in no recorded command; the regenerate script passes its caller's environment through. Test `compiler/test/heap_budget.ml`: 750 MB allocated over 25 MB live with the collector told to be lazy, heap up to 281 MB without a budget and 76 MB with a budget of 50 MB (at four times the sizes: 1,151 MB and 233 MB with 200 MB), the same result; and the refusal of five malformed values. How the sizes were found: a private build that samples allocations by call stack and counts the samples still reachable after a full collection, as the VM's `FORMALRV_VM_MEMPROF_LIVE` does; only the main domain's allocations can be followed that way (a sampled block's release is reported on the domain that allocated it, and the template check's worker domains are parked after it).

**Shared folds and bounded identity memos (2026-12-01, IonQ's P5 and K5 memory).** IonQ's staged compile (`.qec` of 124 MB, 335 units) never finished P5: it was stopped at 19.4 GB, and at 22 GB after eleven hours, on a 24 GB computer. Sampling the running process (`sample PID` on macOS) showed four causes, each fixed without changing an output. (1) `Sysc_lin`'s memos of `poly`, `simplify_exact` and `exact` were `Hashtbl.Make` tables keyed by identity and hashed by `Hashtbl.hash`, which reads the first ten values of a node: similar expressions (the atoms of every cursor) shared a hash, the chains grew without bound, and walking them was 85% of P5's time. They are now `Sysc_lin.PhysMemo`, `Gexpr.BoundedIndexMemo` underneath: a hash that reads each child with its own budget, the 32 most recent nodes of a hash, at most 2^18 hashes; a miss computes the same result again. (2) `simplify_exact` built every node again; it now returns a node whose children it kept, simplifying them in the order the constructor evaluated them (right to left). (3) `Gexpr.fold` builds every node again, so each placed address `base + k` held its own copy of its group's base. `Gexpr.fold_node` is `fold`'s rules at one node; `Gexpr.fold_shared` applies them returning a node that folds to itself as it is (a bounded memo of such nodes, under one `wide-powers` setting, main domain only). `fold_shared e` and `fold e` are the same expression (test `compiler/test/fold_shared.ml`: 20,000 random expressions with shared subterms, overflow refusals included). P5's addresses, cursors and `subst_bases` use it, and P5 passes it to `Sysc_lin.geq`, `simplify_exact` and `normalize` as `~fold`; other callers keep `fold`. (4) `normalize` built each cursor's sum of up to 128 terms again at every group: `~share:true` (P5 only) builds its sums and products through `Sysc_lin.Shape`, one node per constructor and children. In K5, `Sysc_keep.ck` and `exact_of` read operands through `fold_shared`, and `at_base` compares two addresses built on one base node by their offsets (x + d1 + e0 = x + d0 + e wherever d1 + e0 = d0 + e), the whole expressions when the shapes differ: a base near the normal form's 256 terms made each operand's sum a fresh opaque atom, every pair went to the prover, and K5 grew 6 GB in three minutes. `Sysc_prove`'s memo of a context's normal forms is bounded the same way (the compiler sets no deadline, so the prover's answers are a function of its inputs). C1 (`derive-contracts`) evaluates loop bounds and call arguments with `Sysc_box.eval_in`, one memo for every evaluation under one environment of a unit's walk, where each evaluation had its own: the frame cursors of consecutive calls share their terms. In P6 the pipeliner's `conflict_matrix` answers in a `Bitmat` (a bit a pair; a `bool array array` is a word a pair, 8 n^2 bytes for a loop body of n items), and `need` reads the pairs in decreasing order of x's end less y's start through a heap of one entry per item, where it built the list of all n^2 pairs and a sorted copy (56 n^2 bytes each): a pair's need is at most its value, so `m` is the most of the needs in any order. `Sysc_ir.vars_memo` (`expr_vars`) is bounded the same way, and `occurs`'s memos share one budget of 2,000,000 entries over all their variables (each could hold as many before). Atom names (`atom_name`, the printed atom) and span signatures are interned in a weak set, so the prover's memos keyed by them (`geq_by`, `separated`, `farkas`, `along`) hold one copy of each; those four memos are emptied at 250,000 entries (1,000,000 before), and `Sysc_lin.PhysMemo` at 500,000 entries (a hash keeps up to 32, so a bound on hashes alone let the facts memo reach 833 MB). On IonQ's `iqPfStep` the four prover memos went from gigabytes to 10, 30, 74 and 10 MB. `Gexpr.extremes` keeps a sum, product or difference whose operands bound to themselves (the pair it built before, the node kept instead of two copies; test `fold_shared` compares 12,000 bounds with the version before), and `bound_over` folds its bound with `fold_shared`: in IonQ's P6 the bounds of a large unit held 1.9 GB, each a copy of its expression. P6's `clean_memo` is emptied at 50,000 entries (200,000 held a gigabyte of clock normal forms), and the heap budget compacts the heap (`Gc.compact`) when a full collection leaves it above the budget: the collector does not move blocks, and on IonQ's P6 a heap of 13 GB after a full collection held 8.4 GB of live data. `SYSC_MEMPROF=FILE[:RATE]` (with or without the heap budget, which then shares its Memprof session) writes every ten minutes and at exit the words sampled and still reachable, by the stack that allocated them. `SYSC_C1_STATS=1` prints each unit's walks and time in C1; with `SYSC_PROFILE_LIVE` each live line of P6 is preceded by the sizes of the scheduler's and `Sysc_lin`'s memos. Measured on IonQ (`OCAMLRUNPARAM=b,o=40`): P2 258 s to 75 s; record extents 387 s to 3.7 s; P5 from more than eleven hours to 206 s, the heap at 9.7 GB at its end where it had grown 0.9 GB a unit of 340,000 operations; K5 169 s, 12.1 GB. The compiler's test suite passes. Other listings are byte for byte the ones before: AliceBob (`fe23439b`, its installed listing; 505 s to 341 s), CainXuFixedSmallerCode (`d34576ae`, its installed listing, by its `reproduce.sh listing`; 109 s to 69 s) and Gidney2025's System recipe (`f11b8251` with the compiler before and after; the installed `2bc9b096` was compiled by `115b66508`). `SYSC_P5_STATS=1` prints a line per P5 and K5 unit (operations, seconds, heap) and the memos' sizes every minute; `=2` adds the memory each memo reaches every ten minutes; `=3` what a placed body, its P4 body and its groups' bases reach, for units of 50,000 operations or more.

**`program-room` (P6; 2026-10-09, formalrv-e1, Gidney2025 on the paper's machine).** An authored gadget is scheduled within its contract's `qubits` (the VM checks borrowed plus private against that number), and the program within the room the machine leaves: its `qubits` less the data register and, under background maintenance, its blocks' measure qubits. A paper machine's loose system specification (`make_paper_machine.py`: `qubits: 10¹²` for every gadget) bounds nothing, so P6 packed each gadget as if qubits were free, and the program then refused the call: Gidney2025's register-reuse variant at 1,000,000 qubits, "a call of `gQftMeasure` holding 70216 ancillas exceeds the live-qubit budget 49359". With the option, an authored gadget's budget is also capped by the program's room; no call of it can hold more private ancillas than that. The cap only restricts P6; C6 and the VM judge the result as before. On that variant every checker passes at 1,000,000 and the VM validates 994,486 peak qubits (`FormalRV/Audit/Gidney2025/Resource/Reports/GAP_ATTRIBUTION.md` §3.4). Off unless named: the budgets, and so every listing compiled without it, are unchanged.

**High-rate surgery windows, first lowering (P1, P2, L2; owner decision 2026-10-07 "Parallel surgery lowering").** The `.qec` statements are formalrv-54's (their design of 2026-10-06, section 3.2): `SYS W = surgery P.. on B.. with ancilla[..) -> c[..)`, `extract surgery W rounds=r using U -> syndrome[S)`, the decodes, `P.. = split W -> c[..)`. P1 now runs the certificate (`Qec_surgery_certificate.validate`, A-S1..A-S6, A-T1, A-T3, A-T4, A-T6) on every file; it acts only on `part`/`system` blocks and surgery statements, so files without them are unaffected. P2 (`Sysc_expand.open_window`, `extract_window`, `decode_window`, `split_window`): the window band (an `alloc ancilla`) holds every slot's part ancilla in slot order, then the bridges; a slot's rows in a round are its code's checks in declared order (a deformed check times Z on its ancilla site) and then its part's new checks (data site, X on its ancilla sites, X on every bridge that names it), slot after slot, so U has one check qubit per row and S holds r x rows bits (A-T3, 21d3cd28). One round is a generated unit `surgeryRound_<unit>_<W>` (one per extraction; formals `sbase` the window band, `cbase` the round's absolute syndrome base, `dbase<k>` slot k's block), its rows written as `check_circuit` writes a check with one check qubit each in its own frame; the caller calls it once per round. The unit has a header (`Sysc_expand.window_units`), a derived contract in both contract modes, and the L2 demand `rounds` calls per `extract surgery`. Written inline, the rounds made C6's trip check compare every two operations of consecutive rounds on a common qubit: LP24 window0 (4,004 rows) spent more than 2,000 s there and 2,966 s in the listing checks in all; a call is compared by its footprint. Inside the unit the window band is `ancilla[sbase + k]` and its check qubits `ancilla[rv_anc + j]`; P6 could not tell the two apart and serialized every row on the band against every check qubit (window0 1.09 ms a round, 19x). The unit therefore carries the frame fact `rv_anc >= sbase + |band|` (the table P6 and C6 already use for the .qec frames), and after P5 every call is proved to place the callee's frame above the band it passes, or the compile is refused. With it, window0 spans 113.3 us as inline, compiles in 63 s, and is RESOURCE_VALIDATED by the OCaml VM at 13,377 qubits (machine capacities widened in the listing header: the derived window contract and the background maintenance each reserve the whole gate and routing capacity). L3 lists the unit under `open unit`: its syndrome writes go to the caller, whose decode band they tile. The six LP24 windows of formalrv-54's generator (lpw2, certified at ff410c38) on a scratch machine: Z[0] 4,004 rows, 63 s, 13,377 qubits, 113.3 us; Z[0..8) 4,461 rows, 81 s, 14,380 qubits, 159.1 us; Z[0..64) 4,519 rows, 100 s, 14,438 qubits, 159.7 us; X[0..64) 4,157 rows, 86 s, 13,530 qubits, 122.4 us; Z pairs 4,518 rows, 108 s, 14,468 qubits, 665.8 us (new checks of weight 24); Z[700..764) 6,894 rows, 1,019 s (786 s of it the certificate in P1). The first five are RESOURCE_VALIDATED by the OCaml VM; the sixth's OCaml VM run did not finish in 3 h (no verdict; its listing is 27.9 MB). Form B' (2026-10-08): the round unit is per slot SHAPE (part, port or data block, bridge pattern), `surgeryRound_<part>[_port][_n<i>b<j>..]` with formals `dbase`, `pbase` (its part ancilla), `cbase`, `wtop` (end of the window band) and `bq<j>` (its bridge sites), shared by every slot and window of that shape; each round calls each slot's unit. The unit's row commutation and its C2 simulation run once; rows of two slots share only bridge sites, where both carry X. The product check is sparse (the rows read, not the window's qubits). Facts `rv_anc >= wtop`, `wtop >= pbase + |part ancilla|`, `wtop >= bq<j> + 1`, `bq<j> >= pbase + |part ancilla|` (and `rv_anc >= dbase + n` for a port block, plus the port block's order against the band when every call agrees) are proved at every call after P5, then read by P6 and C6. The test windows validate as before with fewer qubits (bridged ones: 49 to 40); LP24 window0 is unchanged (55 s, 113.3 us, 13,377 qubits). A run of consecutive slots of one unit whose arguments advance by one literal step (formalrv-54's `ALL v . LogicalAncilla[f(v)]` families, f affine; eb260d2e) is one loop over the run each round; its trips run together only when every argument advances by at least what one call covers (block, part ancilla, rows, bridge sites) and `wtop` stays: from literals. The facts are proved at each call under the ranges of the loops around it. Test: windows with equal parts merged (the certificate re-checks them); the star window (5 slots, one bridge) is one loop, run in order, and the VM gives the same figures as separate calls (40 qubits, 32.6 us). Not built: the orbit-family units of O6 step 6. The decode of S is followed by product j's outcome c[lo + j]: the parity of the last round's rows its `gives` rows name. A record parity's band list is a CONJUNCTION of the bands' parities (`Qec_ast.ParityRec`), so scattered bits are one band when contiguous and otherwise a masked parity over their hull with a 0/1 listing table (`surgeryMask<k>`, `parity_of_bits`); the first draft passed one band per bit, i.e. the AND of the bits, and the unit test caught it. Before the parity is emitted, P2 multiplies the rows it names (Z4 phase) and checks the product is the statement's declared product on the bound blocks with no ancilla or bridge support (`check_window_product`: a planted off-by-one row index is refused), and `open_window` checks that every two rows sharing a qubit commute as placed (a deform or bridge site on the wrong row or qubit). The round count must be a literal of at least 1 (the outcomes read the last round). C2 (`Sysc_templates.check_window`, line `C2 surgery windows`) simulates each emitted row's circuit alone, every qubit but its check qubit carrying data, and requires it to measure exactly its signed row (`against`, as for round helpers); the new checks' mixed letters take `check_circuit`'s general path, which no helper exercised. A planted row on the wrong qubit is refused there. The split measures every window qubit in Z into its band, decodes that band, and for each `by` row (the parts', then the system's) writes the parity of its readout bits to a fresh record and applies the frame of its logical rows on that record (a frame's reads are also a conjunction). A split before the syndrome decode, a decode over other rounds (both also refused by admission's A-T4 since ff410c38), a signed `gives` row (no constant record flip in `.sysprog` yet) are refused by name. `qec_extents` counts the window's record bands (its wildcard had hidden them: the readout overlapped the next invented record, which the OCaml VM refused as REGISTER_BOUNDS), and L2 counts the split's readout decode. Open: per-part helpers, an L1 rule for windows in the final listing, the census entry `rounds:surgery:<SYSTEM>` and the maintenance of bound blocks during a window (decision D4), routing (D6). Test `compiler/test/staged_surgery_window.ml` (42 checks: four one-block and four bridged generated windows, two refusal controls); the eight listings compiled with `derive-contracts` are RESOURCE_VALIDATED by the OCaml VM (11-49 qubits). The Python VM refuses these listings at the maintenance spec's `blocks:` field, which it does not know; the installed Gidney2025 listings carry the same field, so this is not specific to windows.

**`layered-windows` (P2, P4, P6, C2; 2026-10-10, formalrv-e1, Gidney2025 merged surgery rounds).** Off unless named. A window's round unit wrote its rows one check circuit after another, so a part on a 25 x 25 patch waited row of faces after row of faces: 26 waves, 8.9 us a round against a round helper's 1,175 ns. With the option the unit is one layered round, as `layered-rounds` makes a helper's: every row's preparation, the rows' ladder gates by step (`layer_ladders`, the helper's candidate orders), every measurement; with `route-rounds` P4 covers it with one route. C2 (`Sysc_templates.window_rows_of_body`) then reads the rows from the unit's body as emitted: every operation acts on one row's check qubit, the rows' order on every shared qubit (operations of different Paulis) has no cycle, and each row's operations, simulated alone, measure its row. A body whose rows' gates cross is refused (test control). Two scheduling changes come with it. (1) P6 read a record parity over more than 16 members as its whole signature; a window's outcome parity reads its bits through an offsets table (`parity_of_bits`), so every later syndrome write in the unit waited for it, and the windows of an adder cell ran one after another. Under the option a family whose base reads its binder only as `c + t[v]`, `t` a listing table, is read as the band `[c + min t, c + max t + len)` over its members (`Sysc_schedule.table_hull`), a superset of its bits. (2) With `parallel-decode` too, a window of several slots lays out its syndrome slot by slot and decodes one job per slot, as `parallel-decode` decodes an extraction block by block; its outcome parities read each slot's last round (offsets form, never the masked hull). Test `compiler/test/staged_surgery_window.ml`: every window again with the options (112 checks). Measured on Gidney2025 (`merge-windows` at the QEC stage): see `FormalRV/Audit/Gidney2025/Resource/Reports/GAP_ATTRIBUTION.md` section 2.9.

**`transversal-layers` (P2, P6; 2026-11-01, feature closure).** Off unless named. A transversal gate whose pairing a relabelling made non-affine (CZ and XCX through H̄ on the rotated surface code) is written out op by op, and two data blocks with symbolic addresses could not be told apart, so its 729 route and CNOT pairs ran one after another: 442 ms a phase leaf on Zhou2025. With the option the gate declares its two blocks apart (`Sysc_lin.declare_apart`, one gate names two blocks), and the scheduler's dependence (`apart`), route validity (`route_bound`) and conflict tests (`may_overlap`) read that, inside the blocks only. The pairs start together: 4.6 ms a leaf. It tells the scheduler only; the VM decides every overlap itself. A nested loop over rows and columns was tried first and refused (`LOOP_BORROW_OVERLAP`: the second block's hulls interleave across outer trips); a `%`, `/` closed form was refused too (`QUBIT_BUSY`). Test: `compiler/test/transversal_gates.ml`.

**`late-holders` (P6; with `late-items`; 2026-11-01, feature closure).** Off unless named. The as-late-as-possible pass also moves packed calls and loops that hold ancillas, so a cell's Cliffords and their rounds wait for the state the cell waits for anyway, and the next cell can overlap the wait. Measured per paper: on Zhou2025's transversal MAJ chain the pitch falls from 37 ms to 6.2 ms; it is the variant §4.6d withdrew for GE2021's surgery cells, where it raised the MAJ pitch, so a recipe selects it only where it was measured to help.

**Feature-closure System options (2026-11-02).** Each is off unless named. A scheduling claim among them is unproved: the VM decides every overlap, so a wrong one is a refused listing, not a wrong figure. `reset-once`: a destructive readout followed at once by a `prepare` of that block keeps one re-encoding. `frame-layers`: a loop that only updates Pauli frames overlaps its trips. `merge-prep`: a fresh block prepared right before a merge keeps only its physical layer. `clone-requires`: a clone-by-value copy reads its `requires` at the values its name records. `case-windows` (needs `pack-loops`): a `case` or presence loop with a numeric span becomes a segment item with per-block windows. `call-windows`: a packed call's accesses sit at the callee's windows, and source records are published at their decode. `exact-clocks`: a `dyadic-clocks` step keeps a subtracted constant it is proved to reach. `stream-records` (needs `stream-decodes`): a record band written over at least two rounds decodes streamed. `div-blocks`: L2 accepts a block argument (x/m)·n when x < count·m, in a family at base 0. `magic-in-apart`: delivered blocks are apart from the unit's own ancillas. `late-requests`: a request moves toward its use, one factory latency ahead. `patch-loads`: P6 charges a patch's maintenance from request to release, and the contract sweeps patches with services. `replan-once`: admission control stops when a replan repeats its finding. `seam-layer` (with `cat-checks`): one cat qubit per product site, so the data contact is one layer. `seam-rounds` (`Sysc_seam_rounds`): a merge's checks and rounds in one loop, the next cat prepared inside the trip. `merge-batches`: a `mergebatch` is one loop of rounds, each parent extracted once, in the round-major layout. `software-frames`: a frame update touches a table, not its qubits, so surgeries do not wait for it and guards do; the listing prints the update as `table` with its targets. A guard's footprint carries the ledger's write, so no table update starts at a guard's read, and a request or release of a block is ordered against the table updates of its qubits (`target_space`); with `frame-layers`, a loop holding a guard or a zero-target update is not frames-only. What follows a loop that writes the ledger starts one ns after it plus its trips' lead (`ledger_lead`): a leading loop of guards that runs no trip (the guards on earlier outcomes of a semiclassical readout, none in its first trip) moves the trip's first operation by its ns, and the VM lays a loop's last region from that operation for the sum of its steps (#34). `independent-decodes` (with `parallel-decode`): a merge's per-block decode jobs start together. `factory-supply`: a machine whose factory contract declares `output_period` and `delivery` is compiled under the VM's supply rule, a request held for its whole slot window (`Sysc.op_hold`). `site-blocks` (with `local-rounds`): L2b reads a formal that every call of its gadget passes as one literal, so a call the streaming pass moves into a hot family names one block. `point-ends` (with `point-checks`): C6 compares ends and spans closed at `--point` by value. `record-cases` (`Sysc_record_cases`): a guard and the negated guard on one band, each after its band's read, become one case of two arms laid from one start and printed `case record <band>:`; it needs the VM's record case, a draft awaiting the owner's approval (`docs/design/VM_RECORD_CASE_DRAFT.md` in the round-4 VM patch), and no figure uses it. `literal-members`: at a point, a family over a literal range whose member patch is R + h(v), h naming only v and literals, has its members counted distinct (`Sysc_expand.members_enumerated`, up to 4,096), so it goes through the cat in one layer. `set-bits`: a `case` or presence loop on a bit of a table the point gives entry by entry lasts its selected arm, read through a printed bits table `rvBits_T_w`; with `trip-clocks` a word costs its set bits, and a bits table that disagrees with T is refused (`STEP_FIT`). `merge-maintenance`: a call of a block's round helper is charged without that block's maintenance load in gates, classical data, routing and ancilla bandwidth, since it is the block's maintenance round; today's VM refuses such a listing, and its rule is a draft awaiting the owner (`docs/design/VM_MERGE_MAINTENANCE_PROPOSAL.md`, round-4 VM patch). `contact-rounds`: in a fused merge, the cat's contacts with a block run first inside a variant of its round helper (`__ct<hash>`, C2 `without_contacts`, L1 `check_round`), sharing its route; slower at today's scheduling, since a call holds the cat over its whole span. `guard-cuts`: a guard on one record band is a barrier of its unit, never a packed segment item, so nothing overlaps it and a reactive run that skips it starts what follows earlier (the VM's draft `--reactive-uniform`, `docs/design/VM_REACTIVE_EXPECTED_TIME.md`, awaiting the owner); the worst case can lengthen. `spacelike-trips` (with `pipeline-carry`, `call-windows`, `case-windows`): a spacelike trip keeps a fine footprint (up to 4,096 runs), publishes at once the records no item of it reads (the carry's exported frame conditions), and logs its own port windows inside a presence loop, so the next trip starts once the carry is handed over. `level-clocks` (with `dyadic-clocks`): a loop whose trip span is a count falling by a constant per trip times a power of two rising by one per trip (a copy tree's levels) gets the step P(v + 1) − P(v) with P = (L + 2d)·2^E, which sums to P(hi) − P(lo); it also lifts the `pipelined_plain` veto for such a loop, leaving an inner pipelined count that reads the index to the VM's step check (CainXu2026's `decQROMCopies` at d = 4: 5,368.2 → 1,978.9 ms, VM). `monus-keys`: the allocated program and the listing key a magic request's depth min(i mod n + 1, 32) in one form, `(1 + (s ∸ q)) ∸ 32` and `s ∸ (31 + q)` both rewritten exactly for truncated subtraction. K6 also compares a listing operand range's two ends by summands, blind to how sums and products associate and to (a − b) − c against a − (b + c) (`Sysc_keep.canonical_width`, always on: it only accepts ranges K6 refused). `premise=NAME` ([premise layer](PREMISE_LAYER.md)): a construction a paper relies on and does not demonstrate lowers to one `premise` operation priced by the machine file's `spec premise.NAME` (`bridged_measure`, `in_block_measure`, `one_round_prep`); L2 takes no rounds from what it replaced, L3 counts its records written at its end, and a verdict that uses it is conditional on it, never the audited figure. `table-cert` (Pinnacle F22; `Sysc_table_cert`): a word of a table known only by its bounds, written bit by bit (`for k < W: for r < T[e]/2^(W-1-k)%2: B(k)`), runs one trip per set bit, `for t < rvPop_T[e-b]: B(W-1-rvPos_T_W[(e-b)*W+t])`, from the set-bit certificate the point gives beside T (`Tpop`, `Tpos`, `TcertBase`, `TcertWidth`, `TcertMd5`, made by `compiler/analysis/residue_instance/gen_table_cert`); each set bit's trip keeps its bit index, so its qubits and records are the original trip's. The listing prints the two tables and a `certificate T …` line, which the VM's table-certificate rule checks; the certificate's agreement with T rests on the evaluator, named by T's digest. The record of what each achieved is `docs/maintenance/FEATURE_CLOSURE_2026-11-01.md`.

**`wide-powers` (2026-11-26; off unless named).** A power whose value leaves the native integers stays a power when expressions are folded (`Gexpr.keep_wide_powers`, as under `seam-layer`), so a listing may carry a constant such as IonQ's `2^256 - K`, which its gadgets read bit by bit (`for r < K/2^q % 2`); the VM evaluates such an expression exactly. Without it, a fold of the constant refuses the compile (`peel-first` met it first).

**The storage cadence (2026-11-02).** A machine file whose `spec inputs.maintenance` declares `idle_period: P ns` (a paper's storage cadence, a model input with its source in the paper's Inputs README) gets `idle_period: P ns` on `spec maintenance`, and the field is listed among the required machine inputs (`Sysc_machine.idle_period`). The VM's idle cadence then counts each maintained block's storage rounds across its idle stretches at the program frame (`docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md`, rule 3). A phased code is refused with it. No schedule changes: the listing differs only in that field. Idle stretches are seen only at the program frame, so the QPPM option `root-inline` lays the program's phases there.

**One check basis (2026-11-02, CainXu2026 F22).** A machine file whose `spec inputs.maintenance` declares `check_bases: 1 total` is the one-basis model: one ancilla set measures a CSS code's X checks in one round and its Z checks in the next. A code without phases whose checks are all X-type, then all Z-type, gets the check phases `x` and `z` of period 1 (`Code.with_basis_phases`); its round helpers are the phases' helpers, C2-checked as any phase's, and its maintenance contracts are `spec maintenance` (the X round, with `check_bases: 1 total`) and `spec maintenance.z` (the Z round, its period both rounds). The program's background-maintenance measure qubits are the larger basis a block (`Code.measure_count`). The VM's rule that charges the two rounds' pool once is a draft awaiting the owner (`docs/design/VM_ONE_BASIS_DRAFT.md`, round-5 VM patch); without it the VM refuses the field. The program's own merges still measure both bases each round. Test `compiler/test/one_basis.ml`.

**`factory-holds` (P2, P6, C6; 2026-10-07, asked by formalrv-53 and formalrv-54).** A `request_magic` of a kind holds for that kind's factory contract `latency` (`spec factory`, `factory_ccz`, `factory_autoccz`), not for the machine-wide `magic_state_latency_ns`, which then serves only a contract without a latency (`Sysc_machine.magic_hold`). Without it a machine whose factories differ in latency is refused or overcharged: CainXu's |CCZ> factory is the paper's 240 ms batch and its |T> factory 1 us, and one global hold either refuses every |CCZ> request (hold 1 us) or charges every |T> request 240 ms. Off by default, because the resource VMs time a request by the global hold: a listing compiled with the option checks only under a VM that charges each request its chosen factory's latency. That VM rule is compatible with every existing listing, since P2 has always required every factory latency to be at most the global hold. Test (2026-10-07, scratch): `ResourceComposition/MultiLogical` is byte-identical with and without the option on its own machine (factory latency = hold); with a 2 us factory against the 5 us hold the program ends at 3,000 ns instead of 6,000 ns, and today's Python VM refuses that listing (`QUBIT_BUSY`, ready at 6,000 ns), as it must until its rule changes.

**`fan-ladders` (P2, 2026-10-05).** A merge factor with a symbolic logical index calls the
representative helper; with this option the helper is `fanLadder<K>[LogicalAncilla](sel, cq, dbase,
cw)` instead of `logicalLadder<K>`. Arm j still measures nothing and writes no record: it is
controlled-(±K[j]) from `cq`, with the workspace `[cw, cw + M)` returned to |0>. The fan tree is
rooted in the workspace: CNOT cq → cw; ⌈log₂ m⌉ doubling layers CNOT cw+i → cw+i+2^l; the row's
sites cut in order into m chunks of ⌈w/m⌉, chunk c controlled by cw + c; the layers reversed;
CNOT cq → cw; Z on cq iff the row is negative. Rooting at cq would serialize every layer against
cq, because P6 does not relate the signatures cq and cw. m is the power of two up to
min(256, `max_parallel_gates`) that minimizes 2 + 2·log₂ m + ⌈w/m⌉; m = 1 is the plain ladder.
M is the largest m over the helper's arms. Each merge defines one workspace group of width M
before its rounds and passes its base to every fanned call. The header's ancilla total adds
`cw + M`, and the derived contract adds M qubits.

Checks:
- **Arm rule** (`Sysc_templates.fan_arm`, run by C2 on the IR and by L1 on the listing in time
  order). It walks the arm's operations and keeps a bit s(x) per control: s(cq) = 1 and every
  cell 0 on entry.
  - A CNOT between controls (never onto cq) xors s.
  - A controlled Pauli onto a block site needs s = 1 at its control.
  - The only other operation allowed is Z on cq.

  At the end every cell must be 0, the sites must be the declared row with none twice, and Z on
  cq must appear iff the row is negative. This is exact on the controls' computational basis: in
  the branch cq = c every control holds s(x)·c.
- **Callers' rule** (`check_fan_callers`, C2 and L1). The `cw` argument must be the base of a
  group (C2) or a `request_ancilla` (L1) defined earlier in scope (in L1 also a request batched by
  the ancilla bandwidth: a loop of literal trips whose literal pieces tile the range), of literal width at least the
  cells the arms use, and released only in its own scope. Nothing else in the unit may name that
  group, or a cell at a literal offset from that base. A request is fresh |0>, and each call
  returns it to |0>. Disjointness from cq and the blocks is C5's, as cq's is.
- **Controls** (`sysc_listing_mutants --fan`).
  - 16 judgements of the arm rule on operation lists, independent of timing.
  - Listing faults in three arms per helper and at each fan call.
  - All are refused with K6, and refused by L1 alone with `--no-k6`.

Measured on the ZZ merge example recompiled for LPProc (k = 148, so the logical index is symbolic):
- On the CainXu machine (gate2q 20 µs, routes 1 µs, unbounded bandwidth), `logicalLadderZ` took
  6.16 ms per call and `fanLadderZ` (M = 64) takes 0.381 ms. The program goes from 368.2 to 137.0 ms.
- On a machine with 16 qubits/µs of routing bandwidth the fan does not pay: 41.89 ms against
  41.55 ms. The size m is chosen by gate layers only, so the option is for machines whose
  two-qubit gate dominates the route.

The OCaml VM validates both listings. The Python VM refuses every dispatched helper (`case` is
unsupported), with or without the option. Off by default; with it off, the corpus listings are
byte-identical (66 of 66). Not fault
tolerant, like the serial ladder it replaces: one control fault spreads to up to m chunks
(compiler verification scope is ideal).

**`fan-literals` (P2, 2026-10-13; with `fan-ladders`; off unless named).** In a merge that dispatches
a symbolic factor, a factor named by a literal representative was still inlined as the plain ladder:
one controlled Pauli after another from the check qubit. Cain-Xu's logical CNOT measures
X[LogicalAncilla[i][0]] X[LogicData[sym][sym]], and the ancilla factor's ladder is 1,670 gates of
20 µs in series in each of 24 rounds, 824 ms of the CNOT's 985.5 ms (listing `d6405bac`).
- **What it does.** Such a factor, when m > 1 for its row, is measured by the fan tree above inline in
  the round (`Sysc_expand.fan_tree`, the same construction as a helper's arm), from the check qubit,
  on a workspace group of its own (`fanl`, defined before the rounds, width the largest m). Not
  through the family's helper: inside a helper the workspace and a port block are two symbolic
  offsets of the ancilla register, which P6 cannot tell apart, and the tree's chunk gates ran in
  series there (measured: a 64-site port row took 1,481 µs in the helper against 281 µs for the
  same width on a data block). Inline, the two are distinct groups. The fan calls' workspace is not
  reused, since the callers' rule forbids any other operation on it.
- **What checks it.** The merge certificate carries the same tree, so C2 simulates the gates that
  are emitted (planted control: one site dropped from the tree is refused, "the observable acts
  on a site the emitted circuit never touches"). C2 checks one merge per shape; the shape now
  includes how each fixed factor is measured (`mc_build`: inline ladder, inline tree, dispatched,
  and whether the rounds are a cat check), so a merge measured by the tree is never taken as
  checked by one of the same product built otherwise (an independent review found the hole on
  the first form of the option; the key had the same gap between a dispatched merge and a cat
  check before). A merge of literal factors only is untouched (cat check or plain ladder, as
  before). In a family merge the fixed factors follow the same rule, and C2's family check
  simulates the emitted rounds of every instance. Nothing checks that the tree's workspace is
  back in |0> at the end of a round (the arm rule runs on helpers only); the construction
  returns it, and a request gives fresh qubits.
- **Measured** (`compiler/test/fan_literals.ml`: two logicals with 64-site X rows, Cain-Xu's gate and
  route times): the merge's rounds every 1,013 µs where they were every 2,013 µs, the gadget
  34.28 ms where it was 37.28 ms; without `fan-ladders` the listing is the same text. On Cain-Xu
  (a cut of `cxCascade` with n = 1 from the one-zone cold `.qec` `7c6f8b0a`, the committed machine,
  contracts and paper point, the step compiles' options with `distance-loops` and `call-ranges`):
  one logical CNOT is 144,724,000 ns where the listing of record has 985,514,000 (the cut without
  the option reproduces that figure); C2 matches 7,644 helper checks and 3 merges, C6 trips leaves
  nothing unverified. The cut peaks at 3.1 GB.

**`cat-labels` (P2, C2; 2026-11-10; with `cat-checks` and `seam-layer`; off unless named).** A family merge whose
members are several logicals of one block (a code with k > 1) was measured through the check qubit one member
after another: the cat of a family needs its members proved distinct blocks, and a member's label
`(c - j) % k` is symbolic, so each member was a `fanLadder` call. Cain–Xu's table write on `[[468, 36, 20]]`
measures X on an ancilla and on the set bits of a 2,048-bit word (59 blocks of 36 labels): 2,048 calls of
221 µs, 452.6 ms a round.
- **What it does.** For a `mask=input` family over a literal range whose members are literal blocks and labels
  once the index is written out, no block and label twice (`Sysc_expand.labelled_members`), the round is the
  cat's: a cat qubit for every site of every member, as `seam-layer` gives a family of distinct blocks. The
  members of one label whose index and block move by constant steps are one loop
  (`Sysc_expand.label_runs`): its trips act on different blocks and different cat qubits, with the same row in
  each, and P6 starts them together. The loops of different labels act on the same blocks and follow one
  another. Each member runs under the guard on its own source cell, as before. A family that names
  `rv_database` has no literal member: the QEC option `literal-families` writes it without, where the program
  passes 0 through every call ([QPPM to QEC passes](QPPM_TO_QEC_PASSES.md)).
- **What checks it.** C2 simulates the statements emitted for the merge at the family's own size, at four
  patterns of its source cells, when its members take at most 1,600 cat qubits
  (`FORMALRV_LABELLED_SIM_CELLS`). A larger family is simulated at its first members, emitted by the same
  function, and its whole emission is read gate by gate (`Sysc_templates.check_contacts`): in every round each
  member has, under its own source cell, the controlled Paulis of its declared row on its declared block, each
  once from a cat qubit and nothing else, and every member of the range is there. What is then not checked on
  the whole merge is that a cat of its size is prepared and read as the simulated one is.
- **A gap this closes.** C2 took no instance of a family whose mask does not evaluate, and a copy of a gadget
  with the word width pinned has the mask `T[..]/2^(W - (j + 1))`, past a machine integer from `W = 63`. Such a
  merge was compiled with the side condition `no instance of the family merge was found to simulate` and no
  refusal: so the table write of the windowed Cain–Xu listing of 10 November. For a merge that carries
  `mc_sim` (this option's) the instance is now taken, since a `mask=input` family reads its source cells and
  not the mask's value. A merge lowered without the option is as before.
- **Measured** (a lookup of 8 words of 80 bits cut from the Cain–Xu program on `[[468, 36, 20]]`, the study's
  machine with lifted bandwidths; VM `0a2ebfcc`, `RESOURCE_VALIDATED`): the product's round 0.756 ms where it
  was 17.68 ms, one address of the write 101.8 ms where it was 440.4 ms; at 150 bits the round is the same
  0.756 ms. The 36 loops of a round, one a label, take 15 gate layers: P6 starts together the loops
  whose rows share no data qubit.
- **Test** `compiler/test/cat_labels.ml` (the toy code `[[100, 26, 4]]`, 20 wires a block): the members and
  their runs; the listing with and without the option; a family simulated whole and one simulated at its first
  members; four controls (a contact dropped, a run on the wrong blocks, each refused by the simulation and by
  the reading).

**`frame-widths` (P2, L1; 2026-11-12; off unless named).** A frame update on a logical whose label is symbolic
(a wire `a + j` of a code with k > 1, or any wire read through `rv_database`) is a call of the frame helper,
`logicalFrame<K>_c(sel, dbase, r0, n0)`: alternative `sel` updates the frame of row K[sel] on the band
`c[r0, r0 + n0)`. The width `n0` is a formal, so the update's classical traffic is not a number and the
helper's classical demand is symbolic. P6 reserves a unit of symbolic demand at the machine's capacity
(`Sysc_schedule.derived_services`), a caller's peak takes its callee's reservation, and a unit reserved at the
capacity is never a packed call (`pack`: "contract above capacity", against the capacity less the background
reserve). Every gadget that updates a frame through the helper was therefore a barrier of its caller: one
after the other, whatever they touch, and each frame call a barrier inside its own gadget.
- **What it does.** A read band whose width is a number at the call is read by the helper of that width,
  `logicalFrame<K>_c<w>(sel, dbase, r0)`, whose update reads `c[r0, r0 + w)`
  (`Sysc_expand.frame_widths`, the read kinds `RRecW` and `RSynW`). A band of symbolic width keeps the formal.
  The helper's demand is then a number, and so is the demand of the gadgets that call it.
- **What checks it.** L1 reads a helper's update against the bands its caller passes: read i is
  `[r_i, r_i + n_i)`; in a helper without the formal `n_i`, `[r_i, r_i + w)` with w a number at least 1
  (`Sysc_listing.check_dispatch`). The rows are checked as before, and K6 compares the call with the allocated
  program's.
- **Measured** (the study's cuts of the Cain–Xu program on `[[468, 36, 20]]`, VM `0a2ebfcc`,
  `RESOURCE_VALIDATED`), with `call-windows`, which places a packed call's accesses at the callee's own
  windows: an addition of 8 bits, 14 Toffoli layers of one call each, 5.917 s where it was 11.076 s. A layer's
  first 240 ms are the wait for its `|CCZ>` states and touch no data, so the next layer starts that much before
  the one before it ends; inside a layer the frame calls no longer follow one another (617 ms where it was
  764 ms). The VM's bound on the qubits is the sum of the peaks of the calls in flight: 378,436 against 82,320.
- **Test** `compiler/test/frame_widths.ml` (the toy code `[[100, 26, 4]]`, 20 wires a block; a gadget that
  measures four wires and updates their frames, called on two blocks): off, the helper with the formal and the
  two calls one after the other; on, the helper of width 2 and the two calls together; L1 on the helper, and
  three controls (a band of another base, of a width that is not a number, of no width).

**A block laid over logical rows (2026-11-16).** `transversal CX F[e] X[G[b][j]] ..` (and the mirror with Z
rows) is expanded by `Sysc_expand.expand_cover` ([COVER_ACCESS_PROPOSAL](COVER_ACCESS_PROPOSAL.md)).
- **Rows named by numbers.** The pairs `Sysc_transversal.realise_cover` certifies, one CNOT each, in one moment;
  P4 routes each pair.
- **One row that is not a number in its unit.** A call of `coverLayer<K>__<Code>(sel, cw, dbase)`, a dispatch
  helper with one alternative a row: covering qubit `cw + i` and the row's i-th site. Every alternative is
  certified for the cover's code before the helper is emitted; C2 and L1 check each alternative against the
  declared row (`Sysc_templates.check_dispatch`, `Sysc_listing.check_dispatch`). Its header and contract are a
  fan helper's, the covering block its workspace of the heaviest row's width.
- **The cover's blocks.** `alloc LogicalAncilla@CODE[lo, hi)` defines a group of `|CODE|` qubits a block,
  numbered in `LogicalAncilla`'s frame. It is not a maintained patch: the VM charges patches to the one code of
  `LogicalAncilla`, so the rounds of these blocks are the listing's own extractions. A cover of the file's own
  code is a `LogicalAncilla` block and a patch as before.
- **Its preparation.** A `prepare` that the layer follows is the physical layer alone; the extraction after
  the layer is its rounds, as `merge-prep` has it before a merge. L2 counts it so.
- **A family of rows under masks** (`transversal CX F[e] PROD v from lo to hi if mask . X[G[b][j]]`,
  `Sysc_expand.expand_cover_fan`). The pairs are those of `Sysc_transversal.realise_cover_union`: covering
  qubit `i` and the `i`-th qubit of the union of the family's rows, every row certified through its own pairs.
  The CNOT of a pair is the one arm of a `case` on the parity of the masks of the rows that hold its data
  qubit (`case (T[0]/4%2 + T[0]%2)%2: 1: CNOT ..`); a pair one row holds reads that row's mask. The bounds, the
  block and every row are numbers in the unit, the mask a parameter expression; anything else is refused. A
  `case` is a barrier of the scheduler, 200 ns a pair with its route; with `pack-loops` and `case-windows` the
  cases are items of one segment and the layer is one moment.
- **Not done.** Several rows of which one is not a number; rows under record selectors; an extraction of the
  cover and of the block in one loop of rounds (they run one after the other in the basic schedule).

**`cat-gates` (after C2; 2026-11-15; off unless named).** A bias-preserving qubit, such as the dissipative cat
qubit of arXiv:2610.37839, is prepared in |0> or |+>, takes CNOT gates and is read in X or Z; it has no
Hadamard and no CZ gate. P2 measures a Pauli product through a control qubit (a Hadamard on a fresh qubit, one
controlled Pauli per site, an X readout), and a merge's own qubit starts with a Hadamard, takes a CNOT from
each control and is read in Z: for a product of Z letters the controlled Paulis are CZ gates.
- **What it does.** `Sysc_cat_gates.apply` rewrites each unit by `H_x CZ(x, q) H_x = CNOT(q, x)` and
  `(H_x H_a) CNOT(x, a) (H_x H_a) = CNOT(a, x)`. A window (the Hadamard on a fresh control, its gates, its X
  readout) that holds a CZ loses its Hadamard, has its gates conjugated and is read in Z. The groups of fresh
  qubits its CNOTs target, the merge qubits, are conjugated for the whole unit: the preparing Hadamard goes and
  the readouts change basis. A merge of a Z product on `k` blocks is then, per round, `k + 1` CNOTs onto a
  check qubit read in Z and one CNOT onto a second one, and at the end an X readout of the merge qubit.
- **What it refuses**, naming the operation: a window with a CZ and a CNOT onto a data qubit (a product with X
  and Z letters on the data, such as the target coupling `X_t Z_z` of the Toffoli templates), a CZ, CY, S or
  S-dagger outside a window, a Hadamard on a data qubit, a control used again after its readout, a merge qubit
  that no Hadamard prepares or that one prepares after its first use. A window of CNOT gates only (a product of
  X letters) is left: its Hadamard on a fresh qubit is the preparation of |+>, counted in the report line.
- **What checks it.** C2 has checked the unit as P2 wrote it; the pass applies the two identities and no
  other change. `compiler/test/cat_gates.ml` runs a merge before and after the pass on a state vector, over
  every branch of the readouts: the same records have the same probability and leave the same state on the
  data (products `ZZ`, `-ZZ`, `ZZZ`, `Z`, two rounds, five entangled inputs each), with a control that the
  comparison tells two different products apart, and the six refusals.
- **The listing's own check.** `gate_alphabet LISTING.sysprog --cat` (`Gate_alphabet`, a reading of the
  listing's text that shares nothing with the compiler) counts the instruction lines by gate and the readouts
  by basis, and exits 1 on a gate other than CNOT, X, Z and a Hadamard on an ancilla qubit. An instruction's
  start may be an expression written with spaces (`@200*(T[0]%2) + 550 ns  CNOT ..`); until 16 November the
  census read only a start of one word and passed over such lines, so its counts were low on a listing with
  symbolic starts (AliceBob's standard listing: 488 CNOT lines counted of 533). No listing it had passed
  holds a gate outside the alphabet when read again.
- **Rotations (`cat-rotations-outside`, with `cat-gates`).** The item gadgets of a rotation's Clifford+T word
  (`synthItem..`) hold Hadamard, S and Y-controlled gates on data qubits. A cat qubit has none of them and the
  pass refuses such a unit. With this option those units stay as P2 wrote them, are counted in the report, and
  the census names their gates outside the alphabet: an explicit hole, for a program whose paper does not say
  how its rotations are made (AliceBob's phase gradient).
  On a block with several logical qubits an item names its row by a parameter, so its factor on that row is a
  call of the row's ladder, and the ladder decides (`Sysc_cat_gates.left_as_written`). An item that calls a Z
  ladder is not kept: that ladder's alternatives are conjugated for every caller, so the item is rewritten with
  them like any unit; kept as written it would call CNOT gates onto its control where it wrote CZ gates from
  it. A Y ladder (`logicalLadderY__<code>`) is kept as written when every call of it is in an item that is
  kept: the Y-controlled gate of such an item is that call, as its own `CY` is on a block with one logical
  qubit, and the census counts the ladder's `CY` lines, one an alternative. A Y ladder another unit calls
  goes to the pass, which refuses its `CY` as before. The report line reads `N rotation item gadgets left as
  written, .., with M Y ladders they call`.
  A ladder kept this way has its contract printed over every alternative (`Sysc_schedule.every_arm`). A
  printed contract bounds the instances the program calls, so under `derive-contracts` an alternative no
  instance selects is charged nothing; the VM bounds a `case` whose selector is a parameter of its walk by
  all its alternatives, and a ladder reached at the rows of a few rotations can have none of the heavy rows
  among them (a rotation on one light row of a toy block: 30 qubits/µs of routing printed, 40 charged,
  `GADGET_PROFILE_NOT_ADMITTED`). The other dispatch helpers keep the rule of the called instances.
  Tests: `test/cat_gates.ml` (the selection; an item that calls a Z ladder, rewritten, against the written
  one on a state vector; the census on a ladder's text) and `test/cover_lowering.ml` (a rotation on a qubit
  of the toy block, the commands as a user runs them: accepted, the ladder's `CY` lines outside the
  operations, its contract at the heaviest row's routes, and refused without the option or when the program
  calls the ladder too).
- **Not done.** The Hadamard that prepares |+> stays a one-qubit gate of the listing (the listing has no
  preparation in the X basis), and the VM does not check a machine's gate alphabet.
- **Measured** (a joint Z parity of two blocks of the repetition code `[[5, 1, 5]]` with Z checks): 15 CNOTs,
  8 Z readouts and 2 X readouts where there were 12 CNOTs, 3 CZ, 6 H, 6 Z readouts and 4 X readouts; the VM
  admits both listings.
- **A factor whose index is not a number.** Such a factor is coupled by a call of the row's alternative of
  `logicalLadder<K>(sel, cq, dbase)`. For `K = Z` the helper's every `CZ(cq, q)` becomes `CNOT(q, cq)` and its
  sign `Z` on `cq` an `X` (`Sysc_cat_gates.conjugate_ladder`), and a window whose control is the `cq` of such a
  call is rewritten as one that holds a CZ. The helper is rewritten whenever the option is on, so a call of
  it outside a rewritten window is refused. L1 accepts a Z ladder in either form and refuses a mixture
  (`Sysc_listing.check_dispatch`).
- **A whole program.** A source lowered with the Toffoli form `TofAndOpen` (`CCZ_SELECTION_PASS.md`, section
  8.17) has no product of mixed letters, so the pass accepts every unit: the listing of
  `FormalRV/Audit/AliceBob` (45 units on the repetition code `[[15, 1, 15]]`) has 144 conjugated product
  measurements and 72 conjugated merge groups, and the VM counts 1.0·10¹³ CNOTs and no CZ, CY or S on it.

**`cover-overlap` (a check: read after P4, decided after P6; 2026-11-16; off unless named).** On the LDPC-cat
chip of arXiv:2610.37839 the qubit that faces a data qubit is one fixed qubit (Sec. `sec:ldpc-cat-zaccess` of
its source). Two covering blocks ([COVER_ACCESS_PROPOSAL](COVER_ACCESS_PROPOSAL.md)) that face one data qubit
hold that same qubit, so they cannot be alive together. The listing gives each cover ancilla qubits of its
own, and the VM keeps two gates on one data qubit apart and no more. The option checks the rule on the
schedule P6 wrote and refuses the compile otherwise (`Sysc_cover_overlap`). It changes no unit: an accepted
listing is the listing written without the option, byte for byte. The rule is a property of that machine and
not of the statement, so a listing for another machine is compiled without the option.
- **The words, as the compiler holds them.**
  - *A cover*: a group of qubits a unit requests (`alloc LogicalAncilla[..]`, `LogicalAncilla@CODE`) that holds
    a covering block. P2 records it at the statement (`Sysc_expand.cover_groups`: unit, group, statement); a
    copy of the group that a loop pass makes is a cover too (`Sysc_ir.group_origin`).
  - *Its support*: every qubit of another block that a two-qubit gate couples to one of its qubits, anywhere
    in the unit, taken or not. For rows named by numbers these are the certified pairs; for a family, the
    pairs under every arm of its `case`s; for a row that is not a number in the unit, the sites of every row
    of the code (every alternative of `coverLayer<K>__<Code>`) on the block the call names. A gate with a
    qubit of a plain group, such as the check qubit of a merge, is not a coupling to a block.
  - *Alive*: from the start of the `request_ancilla` of its group (the reset of its qubits) to the end of the
    last readout of its qubits (its printed start plus the machine's `measure_ns`) when every qubit of the
    group is read in the sequence of the request; otherwise to the group's `release_ancilla`, which follows
    every use of its qubits. A release that `late-items` moves after the readout does not prolong the cover.
  - *At once*: by the printed starts of P6's schedule. An operation in a loop runs at its printed start plus
    the trips before it times the loop's period; a callee's operations at the call's start plus their own.
- **Where it runs.** After P4, where a group still has its name and has its request and release,
  `Sysc_cover_overlap.roles` reads each unit that holds a cover: which operation, by its place in the unit's
  order, is the request, the release, a readout or a coupling of which cover, and which call is the layer of
  a row that is not a number. After P6, beside C6's idle cadence and before P7, `Sysc_cover_overlap.check`
  walks the scheduled units, callees first, each under its carried precondition as P6 scheduled it.
- **What it decides.**
  - In one sequence: two lifetimes in one frame of time. One ends no later than the other starts, or their
    supports share no qubit, or the compile is refused.
  - A loop: the covers of one trip against those of the next, a period later. The loop then stands in the
    sequence around it for its covers, from the first trip's start to the last trip's end; a time that reads
    the index (a loop inside whose trip count reads it) is bounded over the trips (`Gexpr.extremes`).
  - A call: the callee's covers at the call's arguments, moved to the call's start. So a cover the caller
    holds across a call is compared with the covers inside it, and two calls packed together with each other.
  - The alternatives of a `case` exclude each other and are not compared; a guard's body is taken as run.
  - Supports: two addresses of one register with one symbolic part (`Sysc_lin.split`) are compared by their
    constants; others are apart only where one provably lies above the other (`Sysc_lin.geq_by`). Times: by
    their constants when their symbolic parts are one, else by `Sysc_lin.geq`.
  - An end that reads a count written as a minimum. `[x >= 1]*a + [x = 0]*b` with `x = b - a` is the lesser
    of a and b; `Sysc_keep.min_arms` proves the identity under the facts in force. Where one arm is a number
    and the end grows with the minimum (a sum, a product, the left of a truncated subtraction, a dividend),
    the lifetime has a second end with the minimum at that number (`raised`). A cascade of
    `min(6, 1280 - 6j)` trips, a cover a trip, then ends by the sixth trip's end at every `j`. A minimum
    with no arm that is a number, a choice on another condition and a count that is a parameter stay as they
    are: undecided where the times are not ordered. A refusal that still stands names the bound: `.. ; with
    `<minimum>` at most 2, the cover of `A` in cascade ends by 5550 ns`.
- **What it refuses as undecided**, never accepting on a guess: times the provers do not order; supports not
  shown apart (two rows that are not numbers on one block share every row; an address that reads the index of
  a loop whose range is not a number is any qubit, and so is, between two trips of a loop, an address that
  reads its index); the trips of a loop with a declared step; a unit that
  calls itself and holds a cover; a cover that is a stored block and not one its unit requests; a cover handed
  to a unit other than a round helper or a dispatch helper, or to a premise; a cover whose request and
  release are not in one sequence.
- **What an acceptance rests on.**
  - P4, P5 and P6 keep each unit's operations in the unit's order (K4, K5 and K6 check the content), so the
    n-th operation after P4 is the n-th of the schedule. The walk checks this as far as it reads: the kinds
    agree one by one, and every operation of a cover names qubits of that cover's request. A difference is
    refused.
  - One operation that P6 lists twice is read as the one it is. A decode whose width is not a number is listed
    under its presence; where the width may pass the widest band whose input fits the decoder's latency
    (`Sysc_schedule.decode_fit`: `decode_cap * decoder latency / 1000` bits) P6 lists both forms, the plain
    decode under `[bits >= 1]*[bits <= fit]` trips and the decode with an input phase under `[bits > fit]`
    trips, one after the other at one start, as one barrier after the segment before is flushed: nothing
    stands between the two and nothing around them is reordered. The check takes the pair for the unit's
    decode only where the two loops follow each other and hold one decode each, the decodes read the same
    records over the same rounds from the same start, and the two counts are P6's for the width of those
    records at the machine's threshold, computed again in the check (`split_decode`); the counts exclude
    each other at every width. A pair that differs in its records, its counts or the threshold is two
    operations, and the walk refuses it. A cover's own operations are never decodes: only positions shift.
  - A unit's carried precondition holds at its calls, as P5, P6 and C6 take it.
  - The VM runs the printed schedule: it starts no operation before its printed start. The VM is not
    changed and does not see the rule: a listing edited after the compile, or compiled without the option,
    is not checked.
- **The refusal** names the unit, the two statements, their lifetimes and the qubit:

      cover-overlap refused: program: the cover of `transversal CX LogicalAncilla[0] X[Data[0][0]]` is alive from 0 ns to 6125 ns and the cover of `transversal CX LogicalAncilla[1] X[Data[0][4]]` from 0 ns to 16365 ns: both face data[7]

  Where the supports are not shown apart it ends `they are not shown to face different qubits (..)`; where the
  times are not ordered it says so; a cover of a callee is named `.. in <callee>`; two trips read `in the loop
  over v, a trip every P ns, .. and .. of the next trip from T ns`.
- **What the schedules do** (the toy block of `cover_lowering`, logical X rows 0 and 4 sharing data qubit 7).
  - In the basic schedule a cover's request waits for nothing, so it is placed at the start of its segment:
    two covers written one after the other in one sequence are 550 ns alive together, the second requested
    while the first is read (`.. alive from 0 ns to 25325 ns and .. from 24775 ns to 59890 ns`). Refused.
    With `late-items` the request moves to the cover's first use and the compile is accepted.
  - Under the packing options (`pack-calls`, `pack-loops`, ..) both covers are requested at the unit's
    start. Refused on rows 0 and 4; accepted on rows 0 and 2, which share no qubit.
  - Two trips of a loop, one cover a trip: a trip's cover ends before the next trip starts. Accepted.
- **On the audit's program** at its small point (`COVER_ACCESS_PROPOSAL`, section 11, "E: the overlap rule"):
  the basic schedule is accepted on the three layouts; `pack-calls` is refused alone (a cover requested while
  the one before is read) and accepted with `late-items`; `pack-loops` and `unroll-small` put two covers of one
  repetition block alive together on some layouts. The installed listing of the LDPC-cat chip (the current
  program, wires `[0, 1379)` on the block, the options `pack-calls,late-items,pipeline-loops,colour-rounds,
  parallel-decode,layered-rounds,factory-holds,derive-contracts,cat-gates,cat-rotations-outside,pack-loops,
  case-windows,min-arms,cover-overlap`) is accepted: `[sysc] cover-overlap: 52 covers in 36 units, no two that may face one qubit alive at once; 0 pairs alive together face different qubits`; the same bytes as without the option. Without
  `late-items` it is refused on the two chains of the adder's first cell. The split decode is in the adder's
  cells on the block (a product on two rows not placed in one block, at a decoder rate of 3,611 bits/µs); the
  minimum is the count of the cascade that copies exponent qubits onto the address.
- **Test** `compiler/test/cover_overlap.ml`: the commands on small sources (the cases above; an accepted
  listing compared byte for byte with the one written without the option; a refused compile writes none; the
  sources of `cover_lowering` and the family form at each table word under the packing options), and units
  with their schedules built by hand for what the lowering does not write: trips that overlap, a callee's
  cover inside the caller's, two calls at once, the alternatives of a `case`, a guard, rows that are not
  numbers on one block and on two, a release after the readout, times that are not numbers, a loop whose
  range is not a number, and refusals of undecided cases (a declared step, a unit that calls itself, a cover
  handed to a gadget, a stored block, addresses not told apart, a schedule in another order); a decode in its
  two forms between two covers (accepted one after the other, refused alive together, and two operations
  where the records, the counts or the threshold differ or none is given); a cover whose end reads a callee's
  trip count (accepted and, where the bound does not suffice, refused with the bound named, for a minimum
  with the arm 2; undecided for a parameter and for a choice on another condition).
- **Not done.** Two rows that are not numbers on one block are never told apart, so two such covers are
  accepted only one after the other. The ranges of the loops around a point are not given to the provers as
  facts. The rule is applied to every covered block, a repetition block under a repetition block included.

**`extractors` (P2, C2, L3; 2026-11-13; with `layered-windows`; off unless named).** A `mask=input` family merge
of literal blocks and labels, with fixed factors on encoded ancillas and one Pauli letter throughout (the table
write of a lookup: X on an ancilla and on the bits of a word that a table's entry selects), went through a cat
state under `cat-labels`: 20 rounds of the product on cat qubits, then the 20 rounds of the word's blocks, 33.7 ms
an address on `[[468, 36, 20]]`. With the option it is measured by the merged code of the code's canonical
extractor ([Canonical lifted-product codes](CANONICAL_LP_SURGERY.md#the-extractor)), whose rounds are the blocks'
own.
- **What it does.** Every block of the product is a slot: its copy of the extractor's graph on 360 edge qubits,
  joined to the next slot's by one bridge qubit (`Sysc_expand`, the section "the canonical extractor").
  - *The merge* defines the edges and bridges and computes the guards' cells: for a slot of members, each of the
    extractor's 252 guards is the parity of the source cells of its labels (a table of offsets, or a run). A run
    of slots whose blocks follow one another with one set of labels is one loop, a trip a slot.
  - *The extraction* calls, in each round, a round unit a slot (`extractorRound<L>..`): the block's 432 checks,
    the deformed ones with their connected edges, into the declared syndrome band; the 108 vertex checks and the
    360 flux rows into an invented record band. A slot of fixed factors has its rows resolved in its unit; a
    slot of members has each connected site's gate under its guard's cell. Then the band's decode, a slot a job,
    and each round's outcome: the parity of the vertex checks of every slot.
  - *The split* reads every edge and bridge in Z, decodes the readout and applies the corrections: for each
    logical of a slot and each site its conjugate row meets, the logical's own row under the site's guard and
    under the parity of the readouts on the path from the first slot's bridging vertex (the bridges before the
    slot, a record a slot; the path inside it, a record a slot and vertex).
- **What it had to work around.** Each is a rule of the passes after P2, kept as it is:
  - a guard ends a route (P4, C4 and the VM's protocol rule), so a gate under a guard is routed on its own. In
    the round's one run every guarded gate cut the run and re-routed its two qubits: 30 ms a round. The unit
    runs the vertex checks' data gates before the run and the deformed checks' edge gates after it, and the run's
    order places the vertex checks first: on every qubit the rows of different Paulis keep one order, which C2
    reads from the body. 0.98 ms a round;
  - two syndrome bands named by two formals are not proved apart, and their measurements followed one another:
    the vertex and flux rows go to the record register, and L3 follows an extractor unit's record writes to its
    caller's decode (`extractor_unit_records`);
  - two neighbouring slots hold their bridge in each one's route, so one follows the other: the even slots are
    called first, then the odd ones, and a round is two waves whatever the product's width;
  - the cells of one guard over a run of slots lie a slot's width apart, which the scheduler and the VM read as
    one range: a run is a loop over slots, not over guards;
  - a parity over a path reads its band by offsets of a listing table, a read whose upper end is not evaluated:
    the records the corrections' parities write are defined below the readout band.
- **What checks it.** `Lp_extractor.certify` on the rows, once per code and letter. C2
  (`Sysc_templates.check_extractor_unit`): every guard of a unit is one two-qubit gate under one of its cells,
  and at no cell, at every cell and at four sampled valuations the unit with its guards decided is read as a
  window's round unit (each row's circuit measures its connected sites; the rows' order on every qubit).
  `check_extractor_merge` runs the merge as emitted on a stabilizer state at four patterns of its source cells
  (its first three slots when it has more than four): the guards' parities, one round at the operands the calls
  pass, the outcome's parity, the readout, the corrections. Then the outcome is the product's value, every
  logical's conjugate row is as it was (alone where it commutes with the product, in products of two where
  not), a check of the product's letter has its first value and a check of the other letter the parity of the
  readouts of its connected edges. Three planted faults are refused (`SYSC_EXTRACTOR_PLANT`: a gate under the
  wrong cell, a guard cell flipped, the corrections left out).
- **Measured** (the study's machine with lifted bandwidths, VM `0a2ebfcc`, `RESOURCE_VALIDATED`): a lookup of
  8 words of 80 bits, 2,901,949,000 ns where the cat's listing has 3,009,547,000; of 8 words of 400 bits,
  2,946,769,000 against 3,015,003,000, on 121,355 qubits against 140,293. An address is 20.5 ms at either
  width: 20 rounds of 0.891 ms (the pitch of the range's one block without a member, whose round helper does not
  overlap its rounds), 0.36 ms for the second wave, and 2.2 ms after the last round for two decodes one after
  the other (the invented band's, then the outcome's and the readout's) and the corrections.
- **Not done.** The corrections sit in the address's trip, after the readout's decode, and the next address
  waits for them though they commute with its product. The paper's lighter matching of a check's edges is not a
  parity of the mask (see the design note).
- **Test** `compiler/test/extractor_merge.ml` (the toy code `[[100, 26, 4]]`, 20 wires a block, two lines on one
  graph and residual logicals whose conjugates cross them): the fan-out with and without the option; the units
  and the guards' parities in the listing; C2's two checks; a word on six blocks run at its first three slots,
  taking 0.7% longer than one on three; the three controls. `compiler/test/lp_extractor.ml`: the extractor
  itself.

**`bit-slots` (P6; 2026-11-13; off unless named).** An operation under a bit of a parameter table (`if (T[e] >> s)
% 2 = 1: ..`) is a loop of `T[e] / 2^s % 2` trips, and its span is that count times its period. With
`trip-clocks` the loop over the bits has the span as its step, `step 2000*(T[base + l + tOff]/32768%2) ns`, the
unit a span that sums the bits it reads, and every unit above it a span with those sums and time stamps after
them. The resource VM, given a table by its bounds only (`T=bound[extent, lo, hi]`: any table of that size, the
only form a table of 5×10⁸ words has), charges a trip count that reads it at its maximum and fixes the table
bits of a step one value at a time, at most 64 combinations of them; a table read in a period or in a time
stamp it refuses (`VM_BOUNDED_TABLE_TRIPS_PROPOSAL.md`). In a small exponentiation (below) the loop over the
steps of a multiplication had in its step the table bits of a whole lookup, and the VM answered
`NONUNIFORM_LOOP: universally bounded table T cannot provide an exact execution value` at the program's call,
two seconds into its walk. With the option a span charges a
table bit as set (`Sysc_schedule.bits_bound`, applied in `span_bound` and `count_bound`): `x % 2` with a table
read in x is 1 where the span grows with it and 0 where it falls (the right side of a truncated subtraction),
through sums, products, quotients by an expression without a table, and bounded sums. No step, span or time
stamp then reads a table; the loop over the bits has a period; the trip count of each operation still reads its
bit, so the operations that run are the same. The schedule is that of the table with every bit set, which is
what the VM charges a table given by its bounds. Where the bit's position is itself a loop index (`T[e] / 2^(W -
1 - j) % 2` in a loop over j, the form the write of a 2,048-bit word has at the paper point) `trip-clocks` never
clocked the loop, the index being in an exponent, and its period was already the slot: the listing of one
lookup with its addition at the paper point is byte for byte the same with and without the option, and no step,
span or time stamp of the whole program's listing reads a table. The option changes a listing where a loop runs
over the table's words at a literal bit position, as in the write of 16-bit words below.

Measured on an exponentiation of four multiplications by an 18-window multiplier (`cxModExp(3, 1, 16, 18, 18,
18, 4, ..)` cut from CainXuFixedSmallerCode: 144 lookups of 16 words of 16 bits with their additions and
unlookups, the multiplications a loop of `numMults/2` trips as in the whole program), VM `0a2ebfcc` with
`T=bound[2304,0,65535]`: without the option the VM's answer above; with it `RESOURCE_VALIDATED`,
2,562,464,088,000 ns on 878,562 qubits in 87 s of cpu (the recipe of 13 November). The VM walks the lookup with its addition once for each
of its two copies (the two registers a multiplication alternates), with the table offset, the record bases and
the loop index as parameters, and takes the other 142 calls from those two walks (`FORMALRV_VM_DIAG`: `walks 1
param cxLaRunwayAt..` twice). Tests: `test/bit_slots.ml` (the bound against an evaluator at 200 random tables
for nine forms of span; a gadget with updates under table bits called at three offsets: steps and spans read the
table without the option and nothing but the trip counts with it).

**Products under selectors in a surgery window (P2, C2; 2026-11-14; with `layered-windows`).** A product of a
`surgery` statement whose factors all carry one record bit as a selector (`Z[..]^c[lo,lo+1)`, written by the QEC
option `masked-fixups`) is measured when the bit is 1 and left out when it is 0. Every product of such a window
is under a selector, and the window is unthickened; anything else is refused. Left out, the new checks at the
information vertices of the product's factors are not measured (the surgery certificate's A-T7 says what that
needs of the system). Such a check is the one a bridge site of the product is on, so `open_window` binds each
bridge site of a slot to the record of its product: the product with a factor on the slot's block whose
information qubit, where the declared X and Z rows of its label meet, is the data site of the new check that
holds the bridge site. The slot calls a round unit of its own shape, `surgeryRound_.._m`, with one more formal
`gq<j>` a bridge site, the record's address. In that unit a row that holds bridge site j has its check qubit as
the control of every gate of its ladder (`check_parts`: a row with an X on a site, as a new check with its
ancilla is), prepared by one H; that H alone is under `gq<j>`. Without it the check qubit stays |0>, every gate
it controls is the identity and its readout is a bit of no row, so the ladders stay in the round's one run and
the round takes what an unselected one does (1,321,000 ns for 1,311,000 ns on a data block with 36 products).
A guard on each gate of the row, the first form tried, took 1,816,000 ns a round (a layer of 36 Toffolis
638 ms), and one guard around all the gates of a row made that layer 1,020 ms: a guard is a barrier of the
schedule. With the preparation alone under the record the layer is 592 ms. C2 (`Sysc_templates.check_masked_window`) checks the unit's
rows with every selected row measured, with none, and at four draws: at a valuation a row whose record is 0
must be gates controlled by its check qubit and its readout, nothing else, and the other rows are checked as
a window's rows are. The outcome bit of a product that is left out is no outcome; its readers are under the
same record. The frame rows are unchanged: a bridge qubit of a product left out stays in its initial state, so
the frame read from it is the identity. A selector may also be a cell of the source register
(`Z[..]^source c[i]`, a fix-up under a stored outcome): the unit is then `surgeryRound_.._ms<register>`, the
formal `gq<j>` is the cell's index and the H is under that cell. The selectors of one window are all record
bits or all cells of one source register. Tests: `test/lp_windows.ml` (the `masked-fixups` and `shared-ports`
stages and the stage with a fix-up under a source cell compiled).

**`parity-hulls` (P6; 2026-11-14; off unless named).** P6 orders two operations that may touch a common record
with at least one write. A record parity `⊕ v < n` whose band mentions its binder is read member by member when
n is at most 16, by the hull of a listing table's entries when its base is `c + t[v]` (`table_hull`), and
otherwise as its whole signature: every address with the same symbolic terms. The outcome of a product of a
window on one block is such a parity, a run of the last round's syndrome bits under a mask
(`syndrome[v + base] ∧ mask[v]`, 65 of them for a label of LP36). Read as its whole signature it holds back
every later write of the syndrome register, so the windows that read out the shared port blocks of a Toffoli
layer ran one after another (22 windows of 9.3 ms each on a layer of 120 Toffolis), and as the trips of a loop
they were not overlapped. With the option a band whose base reads the binder only as one term `v` or `a v`, a
a literal at least 0, is read as `[c, c + a (n - 1) + len)` (`Sysc_schedule.affine_hull`): a superset of the
bits read, as the table's hull is. Nothing else changes; C6 and the VM check every overlap as before. That
layer: 435,293,000 ns for 629,755,000 ns (VM `0a2ebfcc`, `RESOURCE_VALIDATED`, 537,600 qubits both).
Test: `test/parity_hulls.ml`.

**`exact-quotients` (the provers, 2026-10-18; off unless named).** A placement map that interleaves
registers, `i ↦ (1 − i%3)·(t + i/3) + (i%3)%2·(y + i/3) + (i%3)/2·(c + i/3)` (Jacinto2026's
`jcTri`, which places MeasAdder's stride-3 adder on three separate registers), reaches the checkers
as `((k + 2)·3 + 1)/3` and its remainders. Both judges kept such a quotient as an atom, so no
wire-coincidence presence over the map's images could be decided and L2 refused the adder.
- **What it does.** `Sysc_lin.exact` and `Sysc_prove.quotient` evaluate a quotient by a literal g
  of a form whose terms all have coefficients that are multiples of g: (g·Q + r)/g = Q + r/g,
  exact for every integer Q and natural r. `Sysc_lin.exact` also evaluates n % g for such a form, a
  product with a factor of constant form, and a truncated subtraction of two constants. The flag
  is `Sysc_lin.exact_quotients`, restored by `Sysc_lin.reset` and set from the options right after
  `reset_pass_state`.
- **What checks it.** `compiler/test/exact_quotients.ml`: the map's images at `3k`, `3k + 1`,
  `3k + 2`, two of them proved apart under the register order, a presence decided under parsed
  `requires` as L2 decides it; controls: off by default, nothing new without the option, a false
  quotient and an equal pair never proved; every proved equation evaluated at 2,000 valuations;
  run under `SYSC_PROVE_CHECK=1`.
- **Measured.** Jacinto2026 at a small point: L2 passes in `jcAdder` with the option and the
  adder's register order as `requires`; the listing compiles. The options of record of GE2021,
  CainXu2026 and Gidney2025 do not name it, so their listings are unchanged.

**`table-slots` (after C2, 2026-10-18; off unless named; user decision 2026-10-18).** R1 writes an
if/else on a bit of a table entry as two loops of at most one trip, `for v < T[i]/2^k % 2` and
`for w < 1 − T[i]/2^k % 2`. P5 advanced the ancilla cursor and P6 the clock past each by its exact
trip count, so every later time and address read the table, and the VM refuses a table known only
by its bounds there ("cannot provide an exact execution value";
`docs/design/VM_BOUNDED_TABLE_TRIPS_PROPOSAL.md` lists timestamps and addresses as still refused).
Jacinto2026's coset initialiser reads its round constants from such tables.
- **What it does.** `Sysc_opt.table_presences` rewrites the bound b of such a loop (lower bound 0,
  upper bound a table bit or its complement) as R1's presence `1 − (1 − b)`, equal to b for
  b ∈ {0, 1}, so the loop runs the same trips. The existing rules then apply: P5's `reserve` bounds
  the presence by 1, so the guarded gate's ancillas are always reserved, and P6's
  `merge_exclusive` joins the two loops into one `case` lasting the longer arm. The table is left
  in the `case` selector only, where the VM charges the arms as alternatives (its bounded-case
  rule, owner decision 2026-10-08). An upper bound: the slot of the gate is kept when the bit is 0.
- **What checks it.** `compiler/test/table_slots.ml`: both arms rewritten and counted, the same
  value for 8 table entries × 8 bit indices, P5's `reserve` at the bound for the new form and
  exact for the old, bodies kept; controls: a parameter's bit, a loop not from 0 and a table read
  that is no bit test are left unchanged.
- **Measured.** Jacinto2026's listing: 25 loops rewritten; the table names then appear only in
  `case` selectors, and the VM admits the small point
  (`FormalRV/Audit/Jacinto2026/Resource/Reports/Validation.md`). The options of record of the
  other audits do not name it.

**Family merges whose members share a block (P2/C2, always on, 2026-10-05; S1 phase 1).** A
fan-out family `* PROD v . F[v]` over a code with several logicals per block (LP24's
`X[LogicData[(b+v)/1480][(b+v)%1480]]`, from R1 `fuse-fanout`) has members that share blocks,
and members whose logical index is symbolic.

What the compiler does:
- `blocks=distinct` in the canonical product means that the merged code keeps each distinct block
  once. Members on one block are allowed (`CanonicalProduct.lean`). The staged compiler used to
  read it as "members are distinct blocks" and report that as an unproved side condition.
- Now `Sysc_expand.members_injective` proves it: patch(v + d) − patch(v) must be exactly c·d,
  c ≠ 0, in Sysc_lin's linear forms. A patch read through `/`, `%` or a table fails.
- Only proved families run their members together: the loop binder is in `family_binders` (P6
  then treats its data accesses as never conflicting across trips), and the cat path is allowed.
  Every other family runs its members one after another. P6 orders them by their accesses, a
  shared block's extraction slot is extracted once per member (the `.qec`'s own band layout), and
  there is no cat. So no cat peak is held for a serial ladder.
- A symbolic member index is dispatched like a symbolic fixed factor (`logicalLadder<K>` or, with
  `fan-ladders`, `fanLadder<K>`). The merge certificate takes representative 0.

What checks it:
- **C2 families as emitted.**
  - Calls of representative helpers are inlined, with the alternative the selector names and the
    caller's group cells.
  - Instances are chosen per size, mask pattern and partition of the members into blocks, with
    values around every literal divisor of the member's patch or index, so that members straddle a
    block boundary.
  - A shape of more than 6 variables is sampled with 20,000 seeded valuations, where it used to be
    silently skipped.
  - A family with no instance found is an obligation.
- **C6 trips** (F38, F39). A serial member loop is accepted by the sequential test. Rounds that
  overlap on the merge's helper qubit are refused as a definite conflict. Members that overlap on
  a shared block, in a loop of symbolic trip count, are listed as `C6 trips unverified`, not
  refused: with one member there is no conflict. The acceptance of a fused unit therefore
  requires no such line for it.
- **Controls** (`sysc_listing_mutants --family`).
  - A member's call dropped, and its selector moved: refused by K6. With `--no-k6` they are
    accepted, because L1-L3 do not read an authored unit's gates (F20).
  - A rounds loop's period cut to 1 ns: refused by C6.
  - A member loop's period cut to 1 ns: listed.

The fused family itself comes from R1 `fuse-fanout`, which is outside the Lean-verified chain
(VQECᴿ, `QPPM_TO_QEC_PASSES.md`). It rewrites at the logical level, where a member's block and
index are only addressing, so the fused product holds for any number of logicals per block. Its
obligation "distinct targets" holds for the members `base + i`. On the R2 side, the emitted
family is checked by C2 at the instances above, against the declared product.

On the test (`cPrepMasked` through `prepare_qec --code lpproc --opt fuse-fanout`, members
`(b+i)/148`, `%148`): C2 simulates 34 instances, 28 with members sharing a block. With the family
proved injective (the same program on the surface code) the listing is byte-identical with and
without `cat-checks`, and the two side conditions are now proved facts.

**`presence-split` (after `unroll-small`, 2026-10-05; S3).** A loop whose body holds a presence
`1 - (1 - x)` with x = a − (v + k) or (v + k) − a (a, k free of the index v) is cut at the
presence's breakpoint b: `for lo <= v < b: B1 ; for b <= v < hi: B2`. B1 and B2 are B with the
truncated subtractions and presences that the piece's range decides replaced by their values. A
dispatch on a decided selector becomes its arm, and a loop left with no operation is dropped. P6
charges a symbolic presence as taken, so the uncut loop charged every trip the present
alternative. CainXu's inverse QCLA level loops paid for the level s = 0, which never runs.

Checked in the pass:
- lo ≤ b ≤ hi is proved by `Sysc_prove`. Every replacement is decided by `Sysc_lin` under the
  piece's range and proved again by `Sysc_prove`.
- The work census of the loop (calls per callee, operations per kind, as symbolic sums) must be
  the same before and after at sampled valuations.
- A cut that fails any of these is not taken, and counted.
- Nothing after P2 re-derives the cut: C2 ran before it, and K4–K6 compare from its output on.
- Control: `SYSC_SPLIT_MUTATE=1` plants a cut one trip late with forced presences. The census
  check does not take it.

**The scaled form, `scaled-presences` (with `presence-split`, 2026-10-18; general).** A window
loop's partial last window, `for 0 <= m < n: ... min(w, a - m*w) ...` (Zhou2025's exponent
windows; R1 writes the min as the presences `[y >= 1]*w + [y = 0]*(a - m*w)`, y = a - m*w - w),
has a presence of a scaled index: x = a − (c·v + k) or (c·v + k) − a with c ≥ 1 symbolic (proved
from the unit's preconditions) and c, k free of v. The option takes it as a breakpoint too:
- x is read with its subtracted terms gathered (`a - p - q` = `a - (p + q)`, an identity of
  truncated subtraction), so `a - m*w - w` is `a - (w*m + w)`.
- The breakpoint is the ceiling b = ⌈(m₀ − k)/c⌉, written `((m₀ − k) + c − 1)/c`, or
  `(m₀ − 1)/c` when k = c (m₀ = a, or a + 1 for the increasing form). Each piece gets the fact
  that reads it without a truncated subtraction: below b, c·v + k + 1 ≤ m₀; from b on,
  c·v + k ≥ m₀ (where m₀ ≤ k, b = 0 and the piece below is empty). Both are given to `Sysc_lin`
  and to the second proof.
- When b is not proved within [lo, hi) (the window count is a parameter of its own, not tied to
  the loop's bound), the cut is at min(hi, max(lo, b)): every trip below it is below b, every
  trip from it on is at least b, and a piece where neither holds has no trip.
- The near loop's window is the constant w, so its trips are alike and the span checks see one
  trip; the far loop holds the partial window.
- The other checks are those of the pass. Off by default, so no recorded listing changes.
- L2 (the listing's demand): the listing then holds two sums where the `.qec` demand holds one
  whose body has the presences. When an entry is not proved as it stands, the demand's sum is
  split the way the loop was (`Sysc_opt.split_sums`): Σ v < n . B is Σ v < p . B|below +
  Σ v < n − p . B|from p on (v := p + v), p the same cut point. The two ranges partition [0, n),
  and each piece's presences are decided by the pass's own procedure (`range_decisions`: Sysc_lin
  under the piece's range and the ceiling fact, proved again by Sysc_prove under the unit's
  preconditions). A presence's complement `1 − y` reads y's breakpoint. Only a fallback: an entry
  proved as it stands is judged as before.
- C6 (declared spans) also tries a trip's end against its step with no context: a bound that
  holds everywhere holds on the loop's range, and the range's facts can make the prover split too
  deep (Zhou2025's near window loop).
- Test: `compiler/test/distance_loops.ml` runs the window loop before and after the cut at
  a = 1..13, w = 1..4, n = 0..7 (the same operations and calls in the same order), and checks that
  the loop stays without the option and that the near window is the constant w.

**`distance-loops` (after `presence-split`, 2026-10-12; F74).** A nest whose inner trips call
word walks at the distance to the outer index,

    for olo <= t < ohi:  ... ; for lo <= v < t + k: B(t, v) ; ...

with a walk called at `t + k - v + c`, is cut so that the distance is the inner index. A word walk
is a unit whose whole body is one loop of `T[f]` trips, f a formal and T a table the compiler
registered (a synthesized rotation: its word, and with it its time and its ancillas, is a table
value read at the distance). d is the last distance at which a walk of B has a word: K - c - 1,
with K the first index from which every entry of T is zero. With cut = max(olo, lo + d - k), the
first outer index whose inner loop has at least d trips, and T = cut + t:

    for olo <= t < min(ohi, cut):  ... ; for lo <= v < t + k: B(t, v) ; ...          as it was
    for 0 <= t < ohi - cut:        ... ; for lo <= v < T + k - d: B(T, v)            far
                                         for 0 <= v < d: B(T, T + k - d + v) ; ...   near

The loops run the same trips in the same order for any d (the bounds are written with truncated
subtraction, so nothing is assumed of ohi); d only decides the cost. In the near loop the distance
is `d + c - v`, free of the outer index: the second outer loop has the same trip count, steps and
offsets at every trip, and a reader of the listing takes it as one range. In the far loop a call of
an empty walk is written at the walk's first empty index, `walk(K, ...)` for `walk(e, ...)` where
e >= K at every far trip: both are the loop of no trips. The call stays, since L2 counts one walk
per rotation of the `.qec`; its time and offsets no longer read a table at an index that changes
with the trip, and the outer step becomes affine in the outer index. The original index can lie
beyond the table's length, where a reader refuses the read; the rewritten call does not read
there, so the two listings are the same program wherever the original is accepted.

Checked in the pass:
- The inner loop has at least d trips in the second outer loop, and each rewritten call's
  `e >= K`: decided by `Sysc_lin` and proved again by `Sysc_prove`.
- The work census of the nest is the same before and after the cut at sampled valuations
  (before any call is rewritten).
- K is read from the table's entries; a table whose last entry is not zero has no empty walk.
- A cut that fails a proof or the census is not taken, and counted.
- L2 (`Sysc_listing.cut_loops_census`): two adjacent loops of the shape `for lo <= v < hi - (hi - c)`
  ; `for 0 <= w < hi - c`, with lo <= c proved and every census entry of the second at w proved
  equal to the first's at c + w, are counted as the one loop over [lo, hi): the same number at
  every valuation, written as the one sum the demand has (the prover reads a sum as an atom and
  does not split one over two ranges). Any other sequence is counted as before.
- Control: `SYSC_DISTANCE_KEEP_FAR=1` leaves the far calls as they were (the cut alone).
- Test: `compiler/test/distance_loops.ml` runs a small nest before and after the cut at n = 0..9
  (same operations in the same order, same calls with the control) and four nests that must stay.

What the cut costs. Two upper bounds: with `derive-contracts` the unit's `qubits` charges the far
calls their callee's contract although a walk at its first empty index holds nothing; and
`local-rounds` does not prove a round helper's call local when its address holds `n - (n - d)`, so
that helper keeps its routes. And two of the compiler's own checks prove less of the cut unit,
because the second loop's frame starts at an extent that is a product of truncated subtractions of
n: on textbook Shor C5 leaves 4 allocation separations of `qftInv` not proved (0 before; 3,389
proved) and C6 leaves 1,090 overlapping loops unverified (574 before; 0 not proved in either).
Neither is a refusal; exclusive use and lifetimes at the point are the VM's own checks, which pass.

**The depth form (2026-10-18; general, part of `distance-loops`).** A semi-classical inverse QFT
written over the depths of its rotations, `for 1 <= d < j % n + 1: when c[j - d]: Rz(q, d)`
(Jacinto2026's and Zhou2025's readout; Beverland2022's `.qec` has one such loop), lowers to a loop
whose trips call a word walk at its own index plus a literal, `walk(d + c)`, not at a distance to
an outer index. Its far trips are empty walks as well, but the nest rule does not see them, and a
reader of the listing sums the walk's table at an index that moves with the outer loops (the VM
then cuts the window loop into single windows). `Sysc_opt.cut_by_depth` cuts such a loop at
B = max(lo, K − c), K the walk's first empty index, when B is a literal:

    for lo <= v < min(hi, B):  B(v)                        near, as it was
    for min(hi, B) <= v < hi:  B(v) with walk(K, ...)      far

- The two loops run the same trips in the same order for every hi. Every far trip has v >= B
  (where hi <= B the far loop is empty), so a call is rewritten when `v + c >= K` is decided by
  `Sysc_lin` and proved by `Sysc_prove` over [B, hi) (`empty_walks_at_first`, as for the nest).
- The work census of the two loops equals the original's at sampled valuations; a candidate not
  taken (B not a literal, a proof, the census) is counted with the cuts not taken.
- L2: the loops meet at min(hi, B) = hi − (hi − B), the form by which `Sysc_listing.range_pair`
  joins two ranges of one loop (as for `call-ranges`); with lo <= min(hi, B) <= hi proved there,
  they are counted as the one loop of the demand.
- A unit with a depth cut is recorded with the units of nest cuts, so that `call-ranges` may cut
  a loop that calls it.
- Test: `compiler/test/distance_loops.ml` runs a depth loop before and after the cut at n = 0..9,
  m = 1..7 (same operations, same number of calls), checks the meeting bound L2 needs, and leaves
  alone a table with no empty walk, a call not at the index plus a literal, a loop that ends before
  its first empty depth and a symbolic lower bound.
- Measured: Jacinto2026's two readout loops are cut (`[sysc] distance-loops: ... 2 loops cut at the
  depth their walks are empty`). GE2021's readout is the nest form; no recorded listing has the
  depth form, so none changes.
The same bounds make C5 slower, since it falls back on its search where the prover does not separate
two frames: 0.14 s to 2.3 s on textbook Shor (the whole compile 8 min 42 s to 9 min 54 s, the
scheduler taking the rest), and 9 s to 204 s on the cut read loop of the Cain–Xu transform (that
lane's measurement). Teaching C5 that the two outer loops are one loop's trips is the repair. The transform of textbook Shor cut out of its stage (`qftInv` with the gadgets it reaches), compiled with the option at n = 4096, is validated by the VM of `3d480de4` in 64 cpu-s at the compiler's figure, 22,245,587,266,805 ns; without the option the same walk passes 1.5 GB of memory at n = 28 without a verdict.

**`call-ranges` (after `distance-loops`, 2026-10-12; S5).** A loop whose body is one call of a
unit that `distance-loops` cut is printed as consecutive loops over ranges of its index:

    for 0 <= v < hi: call g(args(v))
    for 0 <= v < min(hi, b1) ; for min(hi, b1) <= v < min(hi, b2) ; ... ; for min(hi, bn) <= v < hi

with literals 0 < b1 < ... < bn (a loop from 0 only: L2 joins the ranges back for such a loop). `distance-loops` leaves such a callee with two outer loops of
which one runs, by how far the trip is into its window; where the two loops stand in a callee
and the loop over the trips in its caller (CainXu2026: `cxIQFTRead` and `cxIQFT`), a reader of
the listing meets a callee whose loop bounds change with the argument. On a printed range where
they have one value, and where no wire of a trip changes code block, the resource VM walks the
callee once for the range; without the ranges it finds some of the points itself, one walk each,
and charges a loop that runs at some trips of a range at all of them.

The points are found at the parameter point (`--point`, required). A unit's *regime* is the list
of values that decide what it does at an argument: a quotient by a literal (a block index), a
table entry or prefix maximum (a word's length, its items), and of every loop whether it runs a
trip; each with the loops it is read under, a call's being its callee's at the arguments. For
the loop they are evaluated at every value of the index and the loop is cut where the list
changes. Only a value that reads the index counts: directly, or under a loop of a literal number
of trips whose range moves with the index (a loop whose trip count grows with the index, as the
far loop, touches the same blocks at the same trips whatever the index). The formals of the
unit that holds the loop have numbers when it is called at one place, outside any loop or `case`.

Checked in the pass:
- Each bound is at most the next (`Sysc_prove`; the first is the literal start, every other is
  min(hi, b) or hi), so the ranges are consecutive and end at hi at every valuation.
- The work census of the ranges equals the loop's at sampled valuations.
- The points are not checked and need not be: the ranges are the same program for any points.
  A point missed or one too many costs the listing's reader a looser bound or more ranges. The
  listing stays a program over its parameters, but it is the listing OF THE POINT: its cuts are
  literals chosen there, and a compile at another point prints other cuts.
- Limits, each ending in "no cut": a loop of more than 200,000 trips at the point, a unit's
  regime of more than 20,000 values, 20 million evaluations for one loop, more than 1,024 points.
- L2 (`Sysc_listing.range_pair`): two adjacent loops of the listing over the same index that
  meet at a bound of the form min(H, literal), with lo <= m <= hi proved and equal censuses
  entry by entry, are counted as the one loop over [lo, hi). Without it the listing's census is
  a sum of sums over ranges, which the prover does not join with the demand's one sum, and L2
  refuses the compile. Test `range_census`.

Tests: `call_ranges` (the ranges run the loop's calls at every upper bound; on a read gadget in
small, with windows and blocks, the points equal the description computed directly, and the
ranges are the loop at other windows and lengths), `range_census`.

**`dyadic-clocks` (P6, 2026-10-05; S3).** A loop whose trip span reads its index in a dyadic
quotient A/2^E, E moving by one per trip, has no table clock (`clockable` refuses an index in an
exponent or a divisor) and lasted trips × the longest trip. It now declares a step that
telescopes, so the loop's total is a closed form with no Σ and its ancestors keep `every`:

| trip span atom | step | summed over lo ≤ v < hi |
|---|---|---|
| A/2^E, E never decreasing | (2A)/2^E − (2A)/2^E[v+1] | H(lo) − H(hi) |
| A/2^E, E never increasing | (2A)/2^E − A/2^E | (2A)/2^E(hi−1) − A/2^E(lo) |
| (A/2^E + 1)/2, E never decreasing | A/2^E − A/2^E[v+1] | m(lo) − m(hi) |
| (A/2^E + 1)/2, E never increasing | A/2^E − A/2^(E+1) | A/2^E(hi−1) − A/2^(E(lo)+1) |

The first and third are differences P(v) − P(v+1) of one expression. The other two are
F(v) − G(v) with F(v) = G(v+1) only where a trip follows (v ≤ hi − 2), because an exponent is a
truncated subtraction that stops at 0. Nothing is read past the last trip. A constant subtracted
from the trip span is dropped, which only lengthens the step. Trips stay serial. The rule is used
only in P6's fallback (not pipelined, not independent, not table-clocked), and only when P6 itself
proves step ≥ trip span; otherwise the loop keeps its widest-trip period.

The facts the fit needs (`Sysc_schedule.dyadic_facts`; Lean `ProverFacts.dyadic_double`,
`floor_double`, `dyadic_half`, `dyadic_halves`):
- (2A)/2^(e+1) = A/2^e;
- (2A)/d ≥ 2·(A/d);
- A/2^e ≥ 2·(A/2^(e+1));
- (A/2^e + 1)/2 + A/2^(e+1) = A/2^e;
- equal exponents give equal quotients.

Their side conditions (one exponent is the other plus one) are decided by the prover on the
loop's range. The quotients are then named by fresh variables (`dyadic_abstract`), so an
exponent's own truncated subtractions cost the prover no case.

What checks a clocked listing:
- **C6 spans.** Every trip ends within its step (the fit, with the same facts), and the loop ends
  by its telescoped sum (`telescope`: both forms above, with the monotonicity and the side
  conditions proved; Lean `ProverFacts.telescope_down`, `telescope_shift`).
- **C6 trips.** A declared-step loop was counted "not compared" with no check. Now its trips are
  proved to run one after another: by the span check's fit when every item of the body starts at
  or after the fit's base (`serial_fits`; Lean `Spans.clock_prefix`), else by the sequential test
  with the step as the period, else it is listed. Every clocked loop of the Gidney2025 and GE2021
  dumps is proved serial by its fit.
- **Controls** (`sysc_listing_mutants --clocks`): the step halved, the step one nanosecond longer
  with the unit's span unchanged, the body's first item delayed by the step. 18 of 18 are refused
  on the six loop shapes of CainXu's QCLA (P, G, C levels, forward and inverse), also with K6 off.

On that test (level gadgets of spans c·(n/2^s − 1), c·(n/2^s), c·((n/2^s + 1)/2 − 1)): all six
loops are clocked and every checker accepts. The OCaml VM validates the clocked listing at
n = 16, lg = 3. It refuses the unclocked one with `NONUNIFORM_LOOP` (a call span reading `2^s`).
At a witness where a level has no trip (n = 8) the VM stops on a call of span 0 with a nonzero
reservation, which is the VM's matter. Both options are off by default; with them off the corpus
is byte-identical.

**P6 precision (always on).**
- The list scheduler compares accesses under different address signatures. It used to treat them
  all as dependent, which serialized every cat CZ onto a logical-ancilla block.
- Accesses longer than 4,096 cells are kept as intervals instead of whole-signature writes. A CCZ
  factory's 35,000-qubit workspace blocked every later ancilla request for 135 µs.
- A decode of symbolic width is charged its exact profile: one decoder, and at most one job's
  decoder bandwidth.

**Pipelining without distance limit (with `pipeline-loops`).** When no pair of accesses conflicts
between trips at a symbolic distance `1 + e` (e a fresh natural), no distance does. The period is
then bounded only by services and at most 512 superposed trips, instead of the 64-distance scan's
floor of span/64. That floor made 2,047 independent fan-out members take about 76 µs per round.

**Call port windows (with `pack-calls`).** While a unit is scheduled, each top-level item is logged
with its accesses and interval: segment items at their times, a barrier over its span with the
footprint of its source statement. When every logged time is a literal, each footprint entry gets
the hull of the intervals of the logged accesses of its own signature. The loop pipeliner uses these
windows for packed calls, so two trips' calls on a shared block may overlap where one's window on it
ends before the other's begins. An access that may alias an entry under another signature has its
own entry, and the pipeliner checks every pair of entries that may overlap.

**`actual-services`.** A packed call reserves the callee's derived profile (its measured peaks)
instead of an authored placeholder contract, and the pipeliner drops the coarse whole-trip-peak
overlap rule for the exact superposition. The listing is for the VM's
`FORMALRV_VM_ACTUAL_SERVICES=1` mode, which charges calls their actual services; the authored
contract must still cover them.

**Runway chain (open).** On GE2021 with `actual-services`, consecutive calls of the runway chain
still barely overlap: 3.91 ms per MAJ step with plain CCZ at 1,000 ns routes (R2: 49 µs). Two
things bind it:
- record footprints are merged into one run per band, so the carry records' windows span the call;
- the `.qec` and invented syndrome frames are disjoint by construction, but P6 does not know it.
An option that took data blocks under different address signatures not to alias (`distinct-bases`)
reached only 3.78 ms, rested on an assumption P6 cannot prove, and was removed at the 2026-09-29
consolidation. See
`FormalRV/Audit/GidneyEkera2021/Resource/Reports/RUNTIME_GAP_ATTRIBUTION_2026_09_29.md`.

**AutoCCZ and the runtime if/else (always on, owner-approved 2026-09-29).** `magic |AutoCCZ>`
delivers nine blocks, served by the machine's `spec factory_autoccz` (printed into the listing).
R1's `--opt autoccz` writes a Toffoli's fixups with existing statements only: negated selectors, so
a runtime if/else. P2 lowers the two general shapes that appear:
- **Frames under a negated selector.** `when … ¬m …: frames` becomes the same frames without
  `¬m`, then again under `m`. Frames compose by XOR, so together they apply exactly when `m` is 0.
- **A complementary readout pair.** `when s: measure P[k] -> a` next to `when ¬s: measure Q[k] -> b`
  (either order, each branch optionally decoding its own band) on one logical-ancilla block,
  P and Q in {X, Z}. The listing has no else, and the VM refuses consuming qubits inside a guard,
  so the pair is one unconditional readout. Every qubit of either representative's support gets
  an H guarded by `s` (when P ≠ Q), then all are measured in Q's basis. Band `a` gets the P
  support's outcomes and band `b` the Q support's; both decodes run.
On GE2021 (one-zone source): 8 AutoCCZ states, merges 163 → 115, spacelike MAJ 3.91 → 2.55 ms.

**`layered-rounds` (with `route-rounds`).** The grouped round's ladders are emitted step by step.
Each check's gates get steps greedily, in the check order that gives the fewest steps among a few
candidates: colour, reversed, declared, by least support index either way, X checks first, Z checks
first. A gate takes the least step at which its check's ancilla and its data qubit are both free,
and it follows every gate of an earlier check that acts on the same data qubit with another Pauli.
C2's grouped check accordingly asks only that, on every qubit, operations of different Paulis keep
the checks' order. The round is then the checks run one after another, up to commuting gates, and
each check is still simulated against its row. GE2021, d = 27, 10 ns routing: 1,585 → 1,085 ns.

**Symbolic-size cats.** A family merge's cat (size = members + 1) is allocated once for all rounds,
round s at offset `s·m`. Its layers stay loops, and a round loop that also allocated them was
beyond the VM's summary (`DOUBLE_ALLOCATION`). C4 accepts the indices by a new blocked rule: an
index `s·W + t`, with `s` a loop index over `[0, S)`, is in bounds of a group of width `S·W` when
`t < W` is.

**Routing latency.** With the paper system machine's parameters and placeholder factory contracts
(one-zone GE2021, plain CCZ; machines from
`FormalRV/Audit/GidneyEkera2021/Resource/Tools/make_staged_inputs.py` with the route latency varied), the program's bound is 246 d at a
1,000 ns route latency, 182 d at 100 ns, 225 d at 10 ns and 1,239 d at 1 ns. A
route's bandwidth demand is qubits ÷ latency, so below about 100 ns the routing bandwidth
(2.83 M qubits/µs) limits, not the latency.

**Pipelining facts added for these passes (P6).** `may_overlap` compares natural-valued atoms. The
compiler-built matchings (a cat layer: sources i < 2^l, targets i + 2^l) are declared independent
binders. The members of a family loop are distinct blocks (the reported side condition), so a member
access moves with the member index.

**Unlowered rotations are refused.** P6 used to give an unlowered `ppm_rotate` a fixed duration of magic
latency plus decoder latency: a uniform reaction time with no decoding cost. It now refuses such a
rotation; rotations must be lowered (`prepare_qec --opt synth-rotations`), as the VM also requires
(`IMPLEMENTATION_REQUIRED`).

**Reaction time is derived, never assumed.** No pass assumes a uniform reaction time. A decode is a
job on one decoder. It first transfers its syndrome bits at min(the job's `decoder_bandwidth`, the
classical capacity), unless they fit within the decoder latency, and then takes the machine's decoder
latency. For the job's whole duration it holds one decoder and its classical rate. It waits while every
decoder is busy, and background maintenance holds one decoder for every live block. So the time from a
merge's last round to the frame or rotation that depends on its outcome grows with the syndrome size
and falls with the decoder and classical bandwidths and the number of decoders.

On GE2021's scratch system machine (latency 10 µs, 728 bits/µs per job, 14,238 decoders), the 882
decode sites of the GE2021 listing split as:
- 406 whose input fits within the latency: 10 µs;
- 309 with a 27 µs input phase (one block's 27 rounds, 19,656 bits): 37 µs;
- 100 with a 54 µs input phase: 64 µs;
- 67 whose input depends on block aliasing.

All of these come before any queueing for a decoder. The paper's 10 µs reaction time (GE2021, line 75)
is therefore only the per-job latency in this model, not the reaction time; the difference is part of
the audit's gap.

The VM's `decode_syndrome … streamed` form is not used. Without a declared window it charges only the
latency whatever the job's size, and it never charges a decoder for the rounds during which it
consumed the stream. That is a uniform reaction time with unlimited decoders, the paper's assumption.
A briefly added `stream-decode` pass was withdrawn for this reason (2026-09-29).

No decoding window below d is invented. The papers fix none, the standard surface-code window is d
rounds, and every decode in the paper listings already covers exactly d rounds. `GE2021Preparation`
therefore stays 0.3 % over a budget taken from R2's listing, which decodes in windows of 3 rounds.

**Exact decode timing (always on).** A decode of a band whose width is symbolic used the input-phase
form ⌈1000·bits/cap⌉ + latency at every width. It is now two exclusive presences: the plain decode
while bits ≤ cap·latency/1000, and the input-phase decode above. The span is exact for every width
(`ExtractionScope`: 25,194 → 25,100 ns, R2's figure).

**The branch's rules in main's staged compiler (2026-10-26).** The merge with main of 26 October 2026 keeps main's staged compiler (owner decision). The rules of `codex/audit-logical-checkpoint` that Pinnacle's and Beverland2022's System stages need are carried over so that a compile of main's programs is main's. Eight are options, off unless named, because they can change any listing:

- `fact-contexts` (`Sysc_lin`; b50c23aa, cb69534f, 11be4ebe, f2f673a2, 176c0107, 5d4c5247, 22a65693): a fact context keeps its generation, `provable_ge` and two facts are answered per context and form, a fact in force is not added again, and a two-facts or Farkas search that cannot cancel a negative atom is not run. P6 time on Pinnacle (F85).
- `opaque-keys` (`Sysc_lin`, b4a71daf): an opaque atom (a normal form above 256 monomials) keyed by its structure, so that a rebuilt copy has the same key (C2 on Beverland2022's symbolic bands).
- `normal-keys` (`Sysc_lin.poly`, `Sysc_keep.exact_div`; 010b5e2e, dce66f39, 6dbba33b, 6c0926bf, daf7f32e): one natural, one normal-form key: a nested truncated subtraction, a literal base to a sum, and in K6 an exact quotient of a multiple (K6 on Pinnacle, F87). P6 reads these forms, and the fact contexts, too: Beverland2022's listing compiled with `fact-contexts` and `normal-keys` (9e6fcc8b) times the word walk's trips in `bvRecycled` by five times the sum at the largest index where the installed listing (9eab67df, written with neither) reads each trip's sum; which of the two changes the schedule is not settled. Opaque keys alone leave it unchanged.
- `presence-cap` (`Sysc_keep`, 6d859707): C5 reads a presence of more than 2,000 nodes as 1 in a comparison and takes no fact from such a loop bound; fewer separations are proved, never a wrong one (Beverland2022's `psspcExternalRotation0` exhausted 16 GB).
- `empty-ranges` (`Sysc_keep`, af912b2b): C6 reads a loop by its trip count: one from a maximum to a minimum that share an arm runs no trip (Beverland2022's residue split), and one of one trip at most is its body at its only index, in C6 spans, C6 trips and the count of clocked loops alike (Beverland2022's tail multiplication `for t1 < numMults % 2`, whose inner loops' periods read t1).
- `reuse-instances` (9d0536d7, F85).
- `atom-bounds` (`Sysc_prove`, 2026-10-26; in the listing checks only, C5 and C6 after P6, so that a listing does not change with it): an atom of a goal or its context whose expression has a literal interval over the naturals (`Sysc_box.eval`, every name in [0, inf)) gives its bounds as facts: `2^(4 -. q) <= 16`, so `(2^(4 -. q) -. 1) -. 1 <= 14`, and a table maximum is at most its table's largest value; bounds above 2^40 are not used. Beverland2022's `powerProductRelease` separates the trips of its loop over `qecSpecial43` only with the first (C5; test `sysc_lin_fact_atoms`, tight to 2,184 ns). A table maximum is also at least the largest entry below its index's least value (`Sysc_box`'s intervals start at 0 there), and in the strong products the goal's atoms' bounds and its quotients' floor facts come first among the facts multiplied by an atom (at most 24): `(2046 - m)*T` bounds a product of two bounded atoms, `T*((x + 1) - 2048*q)` is a remainder times an atom (test: Beverland2022's word walk at the point, tight to its 26,512-qubit margin).
- `point-checks` (`Sysc_keep.c5`, `Sysc_keep.c6_span`; user decision of 2026-10-26; needs `--point`): a C5 obligation, or a C6 span obligation (a trip within its step over the loop's range, an end within the declared span under the dispatch arms around it), the symbolic proof leaves open is decided at the parameter point. Each unit's formals over the instances called there (`Sysc_box.compute`, as C1.2) replace the names with one value, in the obligation and in every fact; a name with a range gives its bounds as facts. Such a separation holds at the point, not at every parameter value, and the report says how many (`C5 allocation: ... proved (k of them at the parameter point only)`, and so for `C6 spans`). Beverland2022: with `atom-bounds` it closes the 20 open separations of `bvRecycled` at the assumed point (replayed from a `SYSC_C5_DUMP`; test `c5_at_point`). In C6 spans an end read at the point whose remainders by a literal all lie where a larger value never makes it smaller is bounded with each at k - 1 (`remainders_at_most`; test `c6_at_point`), and a clocked loop's starts after its base are proved at the point too. Beverland2022's two-tile listing (superseded on 28 October 2026 by the single-tile stage; replayed from a `SYSC_DUMP_LISTING` at the assumed point): `bvRecycled`'s 278 open trips within their step and its 3 open serial loops close (C6 spans 436 proved, 0 not compared, 0 not proved; C6 trips 0 unverified). The strict compile of that listing with the options of the compiler that wrote it (`opaque-keys`, `presence-cap`, `empty-ranges`) and the two check options (`atom-bounds`, `point-checks`; `--point` the assumed inputs) writes that listing byte for byte (9eab67df, the one the VM validated) and admits it: C5 4,699 separations proved (20 at the point only), C6 trips 0 not proved, C6 spans 52,802 ends proved (424 at the point only), 0 not compared, 0 not proved (1,705 s). In L2 (`Sysc_listing.demand`; user decision of 2026-10-27) the symbolic attempt at an entry is cut after `l2_split_fuel` (64) case splits (`Sysc_prove.with_split_fuel`), and an entry it leaves open is decided at the point: under every environment of the unit there (`Sysc_box.envs_of`: one per kept instance, or their hull) the lower end of the listing's interval is at least the upper end of the demand's (`Sysc_box.eval`, exact where every name has one value). The report counts them (`L2 listing demand: ... (k of them at the parameter point only)`; test `l2_at_point`). At Pinnacle's point it decides no entry: pnLoop1 is called at 29,960 table offsets (one per prime), more than `Sysc_box` keeps as instances, so its environment there is their hull, over which a table read is not exact.
- `census-forms` (`Sysc_listing.census_form`, `cancel_common`; 2026-10-27; a check option: no listing changes): L2 reads the listing's census and the .qec demand in one form, the nested presences simplified at every depth (`Sysc_prove.simp_presence_deep`), the literals and like terms of every sum collected (`Gexpr.norm`), and the summands both sides share removed before the proof (addition over the naturals is cancellative; a product of names and literals with a sum is distributed first); each step is exact over the naturals. Pinnacle's pnLoop1: the listing writes the demand's presence p = `1 - (1 - y)` as `1 - ((p - 1) + (1 - (1 - (1 - y))))` and `183 + x` as `121 + (33 + (29 + x))`, inside sums the prover keys by their bodies, and both sides share a summand of 517 KB over 127 bit-count presences; with the option pnLoop1's L2 takes 387 s, without it more than 8 h. With or without the option, an L2 entry whose demand is 0 (work the compiler introduces and the .qec does not name: Pinnacle's surgery rounds, 42 of pnLoop1's entries) is met by every listing, an index expression denoting a natural (`zero_demand`); it is equal when the listing folds to 0, more otherwise. Test `l2_at_point`. The replay tool checks L2 one unit at a time (`SYSC_REPLAY_L2_EACH=1`) within a budget of processor seconds per unit (`SYSC_REPLAY_L2_BUDGET`, `Sysc_prove.deadline`), and `SYSC_L2_TRACE=FILE` times each step and writes both sides of every entry.

Always on, because they act only on programs main refuses or on statements none of main's programs has: the negated guard (bce51196, 989c98f7; main refuses a negated selector outside a Pauli frame); the graph surgery protocol and the deform rows grouped per check (3464e518; the protocol is selected by a check band wider than the baseline rows, and none of main's eight paper programs has a deform row); and the residue dispatch of native surgery readouts (9b5ad387; none of them has a native surgery statement). Behind environment variables: the P6 checkpoints (`SYSC_P6_CACHE`, F86), `SYSC_PROFILE_LIVE` and `SYSC_LISTING_CHECKS=off`. Only the refusal texts change: `derive-contracts` names every gadget contract above the machine at once (b8289bd0), and K6 names every key counted differently (cd82bf5b).

### 4.6b Passes and facts added on 2026-09-30

The owner asked to close the attribution. These change only what P6 can prove and place. C2, C4 and C6
run as before, and each item is general (none names a gadget).

**`pack-loops` (P6, optional).** A loop with a literal trip count, and a guard, can be a segment item,
as a packed call is. Its body is scheduled once from a symbolic base, so its span is a literal. Its
footprint is `summarize` of the loop, every address hulled over the trips and written over the whole
window. Its services are the peak of every service over its own schedule, reserved over that window.
Its private ancillas are the most it holds live, packed only under a live budget with room. It stays a
barrier when the body has an operation of symbolic demand, a call left a barrier, or a net change of
the live count. C6 re-checks the segment with the item's peak demand over its window, an upper bound
of the actual load at every instant.

**Carried preconditions (P2 input, P6; owner decision 2026-09-30).**
- *Carrying.* `prepare_qec --requires` prints each gadget's `.qppm` `requires` as the first line of its
  `.qec` body:
  - a clause is `(∀ v < B . P → Q)`;
  - the source's simple `define`s are expanded (`posWire`);
  - formals are renamed by position, since the lowering keeps them first and in order;
  - the spacelike trips inherit their gadget's clause.

  The option is opt-in because the Lean `.qec` readers do not read the line yet.
- *Proving.* `Sysc_lin` keeps facts: linear forms known nonnegative, and forms known nonzero. It proves
  b ≥ a + n from at most two facts, each scaled to cancel an atom, and case-splits a nonzero form into
  its two strict cases. Under facts, a truncated subtraction is linear wherever the facts show it does
  not truncate, and a product distributes over a sum (x(y + k) = xy + kx). Those results are memoized per
  fact context.
- *Facts in force:*
  - the unit's unconditional clauses;
  - its quantified and conditional clauses, instantiated at the loop indices in scope once their bounds
    and premise are proved;
  - the frame facts. An invented band lies above the `.qec` extents: rv_is ≥ rv_qsyn + E_syn(u) and
    rv_ic ≥ rv_qrec + E_rec(u). P5 establishes this: the program's invented frames are placed after its
    `.qec` extents, and every call's frames lie inside its caller's. These facts are re-derived whenever
    more facts come into force;
  - a loop's range;
  - a presence loop's condition (x ≥ 1 inside `for v < 1 − (1 − x)`);
  - the pipeliner's trip existence (lo + w + d < hi).
- *GE2021's source clauses used:*
  - cuccaroMAJ/UMA `a ≠ b ∧ a ≠ cin ∧ b ≠ cin`;
  - relocMajChain/UmaChainRev `accBase + n ≤ addBase`;
  - cxCascade/accYSwapG disjoint control and target ranges;
  - ge2021UnlookPhaseup and unaryQROMSegCoh: the injective target map (`posWire`) and the ordered
    address, ancilla and control ranges.

**Presences the facts decide (always on).** A presence `1 − (1 − e)` becomes 1 wherever the unit's
precondition proves e ≥ 1. The precondition holds at every call, so the body is the same program there.

**Exclusive presence pairs as a `case` (P6, always on).** R1 writes an if/else as `for v < [X = 0]`
then `for w < [X ≥ 1]`. P6 now schedules both arms from one entry as the listing's `case` on the
presence, lasting the longer arm. The caller's clock used to charge both. The recursion's rank presences
stay exact.

**Exact recursion span (P6, always on).** A self-recursive unit with k self calls satisfies
S(r) = T + k·S(r − 1) and S(0) = B. T and B are read from one schedule with the rank's presences exact,
giving S(r) = (2^r − 1)·T + 2^r·B for k = 2 and r·T + B for k = 1. The former bound, levels × (T + B),
remains when T depends on the rank. The VM checks every level against the span passed to it.

**Precision (always on).**
- A hulled length is exactly simplified: a 27 × 14-bit parity band had been hulled to 742 bits, not 378.
- A record-parity family of at most 16 members is read member by member, not hulled.
- Adjacent footprint runs stay apart while a footprint has at most 256 entries, so each keeps its own
  port window.
- A pipelined loop's least fitting period is found by bisection.
- Up to 8192/n trips of an n-operation body are superposed.
- A cat layer's stride is read from the table `rvPow2`, so the layer loop's trip clock sums the layers
  instead of charging each the widest.

**As late as possible (P6, always on).** After list scheduling, a parity or a decode moves to the
latest start that delays no operation depending on it and keeps the segment's end and every service. A
read of records that another trip writes then happens where it is used, which shortens the caller's
port windows.

**GE2021 trail on 2026-09-30.** Configuration: AutoCCZ, 100 ns routes, `layered-rounds`, `pack-loops`,
carried preconditions; paper system machine; A.2 point.

| Step | Program bound |
|---|---|
| 2026-09-29 | 127.3 d |
| `pack-loops`, carried `requires`, frame facts, fact-aware P6, hull precision, ALAP | 70.7 d |
| exact recursion span | 46.6 d |
| cat stride table, period bisection | 38.3 d |
| superposition cap for small bodies | 37.1 d |
| quantified clauses, product distribution | 31.0 d |
| exclusive presence pairs as `case` | 27.6 d |
| recursion's step and base spans under the unit's facts | **27.05 d** |

Effects on single gadgets:
- The spacelike MAJ trip went from 1.68 ms to 341 µs, and the MAJ chain's pitch to 166 µs.
- cxCascade went from 189 µs to 832 ns per CNOT.
- The per-bit phase-up went from 236 µs to 1.7 µs.
- The unlookup grid cell went from 760 µs to 190 µs.

Still serial at that point:
- `geCopyFoldedWindow`, about 22%. Its map `R + pieceLen·(v/gSep) + v % gSep` is injective because
  `gSep ≤ pieceLen`, which needs reasoning about quotients (§4.6c).
- The product and extraction rounds of a merge, which run one after the other.

### 4.6c VM conformance, quotients and trip counts (2026-09-30, afternoon)

The first VM runs of the 27.05 d listing were refused. Each refusal was a rule of the canonical VM that
P6 did not meet. The VM was not changed.

**Overlapping trips are charged ceil(S/P) peaks (always on).** The VM charges an `every` loop whose
trips overlap ceil(S/P) times one trip's peak, for every service and for private qubits. The
superposition that C6 checks is finer. `FORMALRV_VM_ACTUAL_SERVICES` changes only what a call is
charged, so P6 no longer exempts `actual-services` from this bound, and a pipelined loop's peaks are
reported to its unit the way the VM charges them. The `cxCascade` refusal (routing 6.67 M against
2.83 M qubits/µs) was this rule.

**No trip clock above a pipelined count (always on).** The VM walks an `every` loop whose count reads
an enclosing step loop's index as `step P`, each trip within P. A pipelined loop's trips are longer
than P. P6 therefore records the variables that pipelined counts read, and does not trip-clock a loop
whose index is among them. The cat layer loops (count min(2^l, m − 2^l)) became `every` with the
widest layer's period, costing about 15% of the GE2021 bound. A VM fallback would recover it: when a
converted loop fails STEP_FIT inside a step loop with numeric bounds, walk that loop trip by trip.
formalrv-d5 judged this sound and deferred it. A first version that refused clocking whenever a body
held any pipelined loop gave 86.7 d. An upper bound of the step (a monus in a subtrahend taken as 0) did
not help and was removed.

**Rank dispatch as a `case` (always on), and a capacity share for recursion (`recursion-share`,
optional).** The VM refused the lookup recursion: routing 4.90 M = 2 × 168 × 14,570 qubits/µs, twice
one leaf's member loop.
- *Two arms charged.* R1 writes a recursion's rank test as two complementary presence loops, and the VM
  assumes every guard is taken. P6 now emits the pair as a `case` (formalrv-d5's advice), which the VM
  merges as exclusive arms (their maximum).
  - The declared span stays exact, sel·step + (1 − sel)·leaf, so the recurrence
    S(r) = (2^r − 1)·T + 2^r·B is unchanged. `exclusive_max` leaves rank presences alone.
  - Each arm knows its selector as the loop did: x ≥ 1 and 1 − x = 0 in arm 1, x = 0 and 1 − x = 1 in
    arm 0. Without the monus facts the step grew from 956 µs to 1,043 µs.
- *Two children charged.* The refusal remained, because with a symbolic rank the VM times a step's two
  sequential child calls by intervals, so their windows overlap. With `recursion-share`, a
  self-recursive unit with k self calls per step is scheduled against 1/k of every service. In GE2021
  this moves the leaf's member pitch from 7 to 13 ns and the bound to 26.74 d. The calls are
  sequential, so the share serves only that check and is off by default.

**Where the VM stops (2026-09-30).** With `recursion-share` the walk passes every refusal above and
stops at the unlookup grid, `maskedPhaseParity` (NONUNIFORM_LOOP). Its diagonal choice
`layer + row ≥ 2^kH` is a truncated subtraction in two loop indices, and the VM splits a sign change in
one symbol only. The alternatives fail on the VM's own abstractions:
- As presence loops, the counts carry the same subtraction.
- With the row loop split at 2^kH − layer (the same trips in the same order), the VM times the first
  loop's end and the second loop's start by intervals over the symbolic layer, and refuses QUBIT_BUSY.
  The split also lengthened the bound, to 27.88 d, and was withdrawn.

Admission needs the VM to walk such a loop trip by trip, as it already does for other refusals in a loop
with numeric bounds. formalrv-d5 judged the analogous `every_as_step` fallback sound, but VM changes
are frozen for now.

**Quotients and Farkas certificates (`Sysc_lin`, always on).** A general extension of the facts:
- `exact` registers quotient atoms `(n/g)` and product atoms. Under facts it writes `n % g` as
  n − g·(n/g) when g ≥ 1 is known.
- For a form that reads a quotient, `lemmas` supplies facts that hold on the naturals:
  - g·q ≤ n ≤ g·q + g − 1;
  - q ≥ 1 when n ≥ g;
  - q₂ − q₁ ≥ k when n₂ − n₁ ≥ k·g, for quotients by one divisor;
  - each of the last two multiplied by the atoms that multiply their quotients elsewhere, and by the
    facts over those atoms.
- When two facts do not suffice, an exact simplex (rationals, Bland's rule, phase one) looks for a
  Farkas certificate over the facts and lemmas that share the form's atoms.
- Refuting points (2026-10-11). A run that ends without a certificate ends with a point: a value at
  least 0 for the constant and for every atom, at which every fact is at least 0 and the form is
  negative. Where such a point exists no certificate does. `farkas` keeps the last 16 points of a pass
  and, before a run, evaluates the question's form and every one of its facts at each, in exact
  rationals; a point that refutes answers "no", which is what the simplex would answer at its end or
  at its pivot limit. A point never answers "yes", and an answer rests on that evaluation, not on
  the run the point came from. The prover's normal forms ask two such questions per truncated
  subtraction and ask them again in every case of a split, and two thirds of the answers are "no".
  `SYSC_POINTS_CHECK=1` asks the simplex too and stops on a certificate; `SYSC_PROFILE=1` prints the
  counts. Test `simplex_points`. GidneyEkera2021, one pass: 1,124,313 answers by a point, 289,337 runs
  left, none cut at the pivot limit; the address-allocation check 27.7 -> 8.5 s, the pass 136 -> 115 s;
  with the default two passes, L2b's early judgement 61 -> 25 s and the compile 327 -> 215 s.
- The questions' facts (2026-10-11). `Sysc_prove.ge0` reads the atoms of a question and of its context
  into one table, from which the floor, truncated-subtraction and split-sum facts are taken (each kind
  built the same table again), and a context keeps its facts as the forms the simplex reads (`forms`,
  one conversion per `extend`; every question converted them all). The lists handed to `farkas` are the
  same, in the same order.
- Results computed inside `lemmas` are not memoized, so a node's form in a fact context never depends
  on where it was first met. A cached result from inside `lemmas` had given the same address two
  signatures and serialized loops.
- Unit tests, run in the toplevel on the `geCopyFoldedWindow` addresses:
  - trips are separated from each other and from the address register;
  - dropping `gSep ≤ pieceLen` or the address-base clause makes the same claims fail.

**Choices in loop bounds (always on).** `[X ≥ 1]·a + [1 − X ≥ 1]·b` is min(a, b) when X is b − a, and
max(a, b) when X is a − b. A loop's `lo` and `hi` add the facts min ≤ a, b and max ≥ a, b, as do the
pipeliner's trip-existence facts. The span of a loop uses a trip-count bound. A minimum in `hi` is at
most either argument and a maximum in `lo` at least either, so each pairing bounds the count, and the
shortest is used. For example, min(A, k·w + w) − k·w is bounded by w, not by A + w. The loop keeps its
exact bounds.

| Step | Program bound |
|---|---|
| 27.05 d listing (VM: STEP_FIT at the cat layers) | 27.05 d |
| no clock above pipelined counts, ceil(S/P) peaks, no monus relaxation | 26.34 d |
| quotients, choices, Farkas certificates | 26.63 d (a memo inconsistency serialized two loops) |
| trip-count bound, memo fix | 24.76 d |
| products of every quotient-linear lemma, rank dispatch as `case` with arm facts | **24.74 d** |
| the same with `recursion-share` (the VM-conformant variant) | 26.74 d |

`geCopyFoldedWindow` went from about 1.02 s per lookup addition to 2.2 ms per call. Most of the old
figure was the loop-count bound; the rest was serialization.
Compile time rose from about 6.5 to 10–16 minutes (the certificates).

### 4.6d `late-items` and the gaps left open (2026-09-30, evening)

**`late-items` (P6, optional).** After list scheduling, the as-late-as-possible pass of §4.6b also
moves other kinds of items: packed loops and calls that hold no ancillas of their own, one-qubit gates,
measurements, frames, and ancilla requests and releases. Each moves to the latest start that no later
item depending on it forbids, within the segment's end, every service and the unit's authored
contract. A contract can be stricter than the machine: without that bound, `GE2021Round`'s
measurements bunched at its end and exceeded its 12 bits/µs contract. A release moved later keeps
its ancillas live meanwhile, so it moves only within the live budget, and the live profile is updated.
Routes, two-qubit gates and magic-state requests stay.
- *Effect.* In a spacelike MAJ step, merges whose results wait for the AutoCCZ state anyway (135 µs)
  now use their blocks late. The chain's pitch falls from 165.7 µs to 102.5 µs, and GE2021 from
  24.74 d to **23.94 d**.
- *Checked.* The VM walks the adder gadgets of that listing with no new refusal; it stops at the same
  lookup refusal as before. The corpus is unchanged (below).
- *Two variants were measured and withdrawn:*
  - also moving items that hold ancillas: the UMA pitch fell to 168 µs, but the MAJ pitch rose to
    220 µs (24.30 d);
  - moving an item only toward a later item that uses it: no gain (24.73 d).

  An item that nothing later uses, moved to the segment's end, shortens some callers' port windows and
  lengthens others. Choosing per caller needs placement that sees the caller's windows. That was not
  pursued.

**Admitted, not closed.** Each needs a structural change, so each is left open:
- *The magic-state wait elsewhere.* The UMA steps (257 µs pitch) and the lookup's recursion steps
  still wait 135 µs for a state requested when the step starts. Requesting it a step ahead would move
  a `request_magic` out of its gadget, which the encapsulation rule forbids without new explicit syntax.
- *A recursion step overlapping its children (23% of GE2021).* The exact recursion span sums the step
  and its children. Overlapping them means scheduling the recursion as a parallel structure without
  unrolling.
- *Merged rounds.* A merge runs its product-check cat rounds, then the patches' rounds. Merging them is
  a new round template that C2 must certify (a round of the merged code), not a scheduling pass.
- *The VM refusals and the VM-bound costs* (cat layers at the widest layer's period, 16%; member
  extraction at the routing bound, 14%). They need the VM fallback of §4.6c. The VM is frozen.

### 4.6e Corpus closure (2026-10-01)

The owner's rule: every corpus case must pass, or the verification is unsound. Each failure was traced
to its cause. Our own defects were fixed. Every failure that remains is outside the compiler and is
listed in §7.

**Explicit idle maintenance (P2, `--maintenance explicit`, owner decision).** This uses R2's rule.
During each extraction, every idle data block gets `r` rounds of the round helper and their decodes.
That is the same work as the block's own extraction. A block whose slot is present for certain is
covered by the extraction itself. With one such block, a loop of `count − 1` trips maintains block
`q + [q ≥ x]`, so the loop's length does not depend on `x`. Otherwise the loop runs over the segments
between the covered blocks. Under a symbolic presence a block is maintained as well, which over-counts
and never omits.

**Decode jobs (P2, owner decision: R2's rule).** A compiler-introduced decode reads at most
`classical_bw × decoder_latency` bits (`Decode_batch.rounds_per_job`):
- For literal rounds, the jobs are `Decode_batch.size`.
- For symbolic rounds, `r / limit` uniform jobs run in a loop. The remainder is a decode under the
  presence of `r % limit`.

Re-encoding interleaves jobs and rounds, so a job can be decoded while the next job's rounds run.
Authored decodes stay atomic, as in R2.

**`adaptive-pitch[=K]` and `independent-trips[=K]` (P6, optional; formalrv-71, applied 2026-10-04).**
- *`adaptive-pitch`.* A pipelined loop whose trips conflict at no distance (the pipeliner's `all_free`)
  runs up to B trips at once, B the most trips whose peaks fit every service and the live budget
  (capped by K): period 0 for a literal trip-count bound k <= B, `min(N - B, 1) * P` for a symbolic
  bound N (written `x - (x - 1)` so that span bounds stay exact). C6 checks k (or B) times one trip's
  profile, and the trips at P copy by copy or by the closed form ceil(S/P) * peak.
- *`independent-trips`.* A loop whose body is only barrier calls, with trips proved to touch disjoint
  cells at every distance (callee footprints with their loop guards, `Sysc_lin.with_fact_atoms`:
  linear forms multiplied out, facts times atoms, a truncated subtraction between its bounds),
  starts up to k trips at once, k from the callees' contracts (true bounds since F33) and the private
  ancillas; period `min(N - k, 1) * ceil(S/k)`. Each such loop is reported as a side condition.
- *Checked by.* The cross-trip check (F32, F34–F36) compares the listing's trips independently: GE2021
  with both options (16.304 d against 23.939 d), 0 conflicts and 2,492 pairs not proved apart (2,489
  without). Off by default; the corpus is byte-identical with them off in 3 configurations. Unit test
  `test/sysc_lin_fact_atoms.ml` (the gRunwayAdd pieces, with controls).

**`closed-spans`, `unit-share=N`, `share-roots=G1+G2..`, `coarse-footprints`, `split-hulls`,
`bounded-peaks`, `printed-reservations` (P6, C6, optional; formalrv-e1, 2026-10-23, for parallel prime
lanes in `Gidney2025Fixed`).** Off unless named; the corpus is unchanged with them off.
- *`closed-spans`.* `pack` packs a call only when the callee's span is a literal, and `independent-trips`
  refuses a trip span with a sum. A span that is a closed expression (bounded sums with closed bounds,
  reads and maxima of the compiler's own listing tables such as `rvCatLayers`) has an exact value:
  `Sysc_ir.closed_value` evaluates it (`Gexpr.idx_eval` over the listing tables), and `pack`,
  `independent-trips` and C6's declared-span check (an end and a span both closed are compared by value)
  use it. An expression with a free variable or an unregistered table has no value. Exact evaluation
  only: it adds no fact. Test `test/sysc_lane_options.ml`.
- *`unit-share=N`.* A unit's derived contract is its scheduled peak, and the list scheduler uses every
  factory a burst can take, so a lane's core reserved the whole machine's factories and no two lanes
  could overlap. With the option a unit schedules against `1/N` of every service (the `cap_share`
  mechanism of `recursion-share`), so its peaks, and its contract, are at most `1/N`. Its private
  ancillas are held to `1/N` of the room the program leaves as well: qubits are no scheduled service,
  and with the whole room a lane's `gUnloop3` held 23.2 M of a 57.6 M-qubit machine's qubits (it takes
  9.6 s in 3.6 M), so no three lanes fit at once. This only schedules a unit more conservatively; C6
  and the VM judge the combined load.
- *`share-roots=G1+G2..`.* The share applies to the named units and every unit they reach through
  calls, not to their callers: a lane loop's parent keeps the whole machine.
- *`coarse-footprints`.* A footprint over its entry limit had none, and a loop that calls it could not
  be pipelined. With the option, above 512 entries each group (one space, mode and address signature)
  becomes one entry, the hull of its runs: a superset of every access it had.
- *`split-hulls`.* `hull_over` bounds an entry over a loop by the extremes of its base and of
  `base + len`. When `len` is `e - b` and `b` is the entry's own base (every hull it builds, and every
  step's hull over an inner loop, has that shape), bounding `b + (e - b)` as one expression takes the
  base's high plus `e`'s high less the base's low. With the option the hull ends at `e`'s high, since
  every trip's accesses lie in `[b, e)`, and none when `e <= b`. Equality of `b` and the base is read
  on their linear forms (`Sysc_lin.split`). On the lanes' `gLoop2` the data hull was 134 blocks for
  steps that write at most 98: the last entry, `b = X + 3*((n - 1) - (n - 2)) + 4` and
  `e = X + 3*(n - 1) + 5` over 12 trips, took 40 + 98 - 4. That is wider than a lane's 105-block
  dlog slot, so lane k+1's `gLoop2` met lane k's `gUnloop2` and the rest-of-prime loop was not
  pipelined.
- *`bounded-peaks`.* A request of symbolic size made a unit's live count unknown. With the option the
  unit counts its literal requests as before and records the symbolic sizes. Its peak is then the
  expression `literal peak + the sum of those sizes` in its formals: every symbolic request is taken
  as held at the literal peak, an upper bound. A caller reads it at the call's arguments
  (`peak_at`), its value when closed, or its upper end over the enclosing loops' ranges. The unit's
  own live-budget refusals see only the literal count; the VM judges the qubits.
- *`printed-reservations`* (with `derive-contracts`). A derived unit reserved a service of symbolic
  demand at the machine's capacity. With the option it is reserved at its printed peak, bounded over
  the unit's instance box; the VM holds the unit to its printed contract.
- *Diagnostics.* `SYSC_PACK_TRACE=<gadget>` (why a call of it is not packed), `SYSC_PIPE_TRACE=<unit>`
  (each loop's pipelining: items, span, period, and the first conflicting access pairs),
  `SYSC_FP_TRACE=1` (the construct that left a unit without a footprint), `SYSC_FP_DUMP=<u1+u2..>`
  (the named units' footprint entries), `SYSC_PEAK_TRACE=1` (each unit's live peak and the requests
  behind a symbolic one), and `SYSC_TRIPS_TRACE` now names the call that has no footprint, contract or
  private bound. Test `test/sysc_lane_options.ml` (`closed-spans`, `split-hulls`).

**`yield-decodes` (P6, optional).** A decode may transfer its syndrome at any rate up to the
decoder's. A longer input phase (`input_ns`) is charged its bits over that phase, on both VMs. If a
plain decode's rate plus the largest classical demand of any later item in its segment exceeds the
capacity, the decode takes an input phase sized to what that item leaves. A later plain decode does
not count, since it yields in turn. The last decode of a segment keeps its plain form.
- *Why.* In `GE2021Preparation` a 3-round job (2,184 bits) needs 182 bits/µs over the 12 µs latency.
  The next round's contract reserves 12 bits/µs, so the two together exceed 192, and every job held
  the next round back by 12 µs. With a 12,134 ns input phase the job runs beside the round. The
  program falls from 9,842,040 ns to 9,746,040 ns. The budget is 9,813,580 ns, R2's own figure.

**`late-items` keeps a derived contract.** A compiler helper's contract is its measured peaks, and
every caller reserves that contract. A move that raises a peak therefore costs every caller. In the
d = 27 round, the pass moved 96 measurements to the round's end. That raised the helper's classical
contract from 12 to 192 bits/µs, and no decode could overlap a round. In a unit without an authored
contract, moves are now bounded by the unit's peaks before the move.

**Authored `private_qubits` (P6/C6).** The `resource_interface` of a gadget bounds the private qubits a
call holds at once. The VM checks that bound against the call's peak less its borrows. P6 used only
`qubits − n` (728 for the d = 27 round helper), so `cPrepMasked`'s rounds held 728 private ancillas
against an authored 629. This was found once the Python VM's expansion limit was raised. The authored
bound now caps both the unit's live budget and `route-rounds`' room. A round that cannot open every
check ancilla at once therefore falls back to the ordinary template.

**C6 runtime.** A unit whose literal span exceeds its authored literal `runtime` is refused at compile
time. Previously only the VM caught such an overrun.

**The checker's own limit.** The Python VM stops at `--max-ops` (default 1 M expanded nodes). That is a
resource limit of the checker, not a refusal. `scripts/check_staged_corpus.py` passes 1e8
(`SYSC_PY_MAX_OPS`).

**Smaller fixes.**
- A re-encoding that needs more than one decode job writes up to 64 jobs out instead of looping
  over them. They then share one segment, and `yield-decodes` lets a job's decode run beside the
  next job's rounds.
- *Withdrawn the same day:* widening `unroll-small` to any loop whose copies total at most 64
  statements. It unrolled GE2021's 27-trip loops of rounds, parities and measurements. The phase-up
  trip then exceeded the pipeliner's item limit (366 items against 256), so its trips stopped
  overlapping: GE2021 rose to 26.54 d and the compile took 43 minutes instead of 11. A binary from
  before the change reproduced the 2026-09-30 figure exactly on the same `.qec`, which located it.
- The remainder decode of a symbolic job count takes its width bound from `upper` when the presence
  bound is not a literal. Without that, it was charged the wide (input-phase) form.

**Fixture corrections (other lanes, owner-approved).** `runtime_min` in the shared-preparation
fixtures was R2's encoder work: ten two-qubit routes. The `.qec` says only `prepare |Y+>`, and the
staged C2-certified encoder needs fewer routed sites (3 routes on Surface d = 3), so a correct listing did less work than the claimed
floor (Python VM: `LOWER_BOUND_UNSUPPORTED`). formalrv-19 replaced the claims with a property of the
program: the extraction rounds' corridors plus one routed site per block qubit. Every qubit lies in a
stabilizer of weight at least 2, so any encoder routes a two-qubit gate on it.
- `SharedPreparation`: Steane 19,400 ns, Surface 21,000 ns.
- `GE2021PreparationShared`: 9,568,125 ns.
- `GE2021Preparation` gets the same rule (approved 2026-10-01; applied by the folder's converter).

### 4.7 Checkers of the final listing (2026-10-02)

C2, C4 and C6 each read the program of one stage. A fault introduced by a later pass is outside
them (F16-F18). The listing checkers read only the final `Sys_ast`, as the printer writes it
(`Sys_ast.gadget_body_for_export`), with the declared code, the machine and the admitted `.qec`.
They run after P7 on every compile, and a failure refuses it. Code: `compiler/lib/qec_to_sys/sysc_listing.ml`,
`compiler/lib/qec_to_sys/sysc_prove.ml`.

**L1, templates of the helpers.** Each helper body is flattened to its operations in time order.

- Discipline, for every helper: an ancilla is used only between its request and its release and
  never after its measurement; no two operations hold one qubit at once (durations from the
  machine); every two-qubit gate starts after a completed route over both operands that no later
  route, request or release has invalidated.
- A round helper: the operations on one requested ancilla are one check. Each check is simulated
  (`Sysc_stab`, the comparison of C2) against the declared row of the one syndrome bit it writes,
  `syndrome[cbase + j]`, and every declared row is written exactly once. The timed round equals
  the checks run one after another when the relation "an operation of A precedes a non-commuting
  operation of B on a shared qubit" has no cycle; that is checked, so the result does not depend
  on the order P2 chose (`colour-rounds`, `layered-rounds`).
- A representative helper: alternative j is exactly the controlled row (or the frame update) of
  declared representative j, and a frame alternative reads exactly the bands the caller passes.

**L2, the work the `.qec` demands.** A census per unit, computed twice.

| Entry | From the `.qec` unit | From the listing unit |
|---|---|---|
| `rounds:data`, `rounds:port` | extraction: rounds per present slot and per family member; re-encoding after a preparation or a destructive read: `d`; under `--maintenance explicit`, rounds for every block not surely covered | calls of the round helpers |
| `decoded:syndrome`, `decoded:c` | the width of every `decode` band | bits read by decodes of bands in the `.qec` frame |
| `decoded:syndrome+`, `decoded:c+` | re-encoding and idle maintenance: rounds times checks | bits read by decodes of invented bands |
| `magic:<state>` | the count of every magic statement | `request_magic` operations |
| `call:<unit>` | calls, and one walk call per synthesized rotation | calls of each authored unit |

A loop sums its body over its range, a guard counts as taken on both sides, and a `case` counts
the arm its selector names. The listing entry must be at least the demand at every valuation.
The report lists the entries that are larger (today: the decode of a cat check, which the `.qec`
does not name).

**L3, the record discipline.** Every band a decode reads is written, bit for bit, before the
decode starts, and every syndrome bit written is read by a decode.

- A unit is summarized by the bands it writes (measurements, record parities) and the bands its
  decodes read, as symbolic intervals per register.
- In a scope, a group of decode bands laid end to end is matched with a group of write bands laid
  end to end from the same base, until both chains end together. The next band of a chain starts
  where the chain ends, or is empty there (`len * |lo - end| = 0`), which covers a band under a
  0/1 presence and the two exclusive forms of a decode of symbolic width.
- What a scope does not match goes up: through a loop whose trips lay a band end to end, as one
  band; through a loop of at most one trip, times the trip count; otherwise as a family over the
  loop's range (families of one range are fused trip by trip, and a family of decodes is matched
  against the families of writes over the same range); through a `case` arm, times "the selector
  names this arm"; through a call, at the arguments.
- Two nested loops are interchanged when that lays a band end to end (a round-major extraction
  writes member-major syndrome slots).
- At the top of the program every decode must be matched and no syndrome write may remain.
- **Masked slots.** A family extraction skips the members its mask excludes, and its decode reads
  the whole declared band. A unit that does not match exactly is matched again with every write
  under a 0/1-trip loop taken as present; such units are listed in the report (F23).
- Order: for each matched pair, `start(decode) >= ready(write)` or one of the two bands is empty,
  with the write's time taken at its last trip and the decode's at its first.

With records written once (C5, open), a decode band matched this way is read by that decode only.
L3 does not yet check that a record parity or a frame reads decoded bits (F21).
Lean: `FormalRV/Compile/SysPasses/Records.lean` states the chain judgement at one parameter point
and proves `group_exact`, `read_bit_written_once`, `written_bit_read_once` and `check_sound`
(`propext`, `Classical.choice`, `Quot.sound` only).

**Development tools.** `SYSC_DUMP_LISTING=path` writes the listing and the checkers' inputs;
`compiler/tools/sysc_listing_replay path` re-runs L1-L3 on it (GE2021: 2.4 s instead of a 25 minute
compile), and `sysc_listing_mutants --dump path` runs the mutation controls on it.
`SYSC_PROVE_TRACE=1` prints the open leaves of a failed proof; `SYSC_LISTING_REPORT_ONLY=1` prints
the full L3 report without refusing.

**The prover (`Sysc_prove`).** Expressions are normalized to integer polynomials over atoms. A
truncated subtraction `a - b` is the difference where the context proves `a >= b`, zero where it
proves `b >= a`, and an atom otherwise. `a / g` and `a % g` for a literal `g` carry the floor facts.
`p >= 0` holds when p minus a nonnegative combination of the context has no negative coefficient
(a Farkas certificate over monomials, `Sysc_lin.farkas`). A goal not proved outright is split on
one undecided subtraction, innermost first: `a >= b + 1` and `b >= a`. When none is left, an atom
the context bounds by 1, 2 or 3 takes each of its values. Facts are tightened over the integers. A sum is one atom per class of sums over one bound with provably equal bodies, and a
sum whose body stops depending on the index after a few trips (a peeled loop) is written out.
The prover is sound and incomplete; "not proved" refuses the compile.

Facts the prover adds on its own: `2^(k + e) = 2^k * 2^e` for a literal k; `2^e >= 1`;
`2^e2 >= 2^e1` (or twice it) where `e2 >= e1` (or `e1 + 1`) is certified; a certified fact times an
atom of the goal; the product of two facts. A sum whose body is a sum of naturals monomial by
monomial is summed monomial by monomial (formalrv-8e, for CainXu's `qclaInitG`).

**Prover control.** With `SYSC_PROVE_CHECK=1` every context-free "proved" verdict is evaluated at
24 random small valuations (a step budget skips sums with exponential bounds); a counterexample stops
the run. 2026-10-02: GE2021, 174,986 evaluations; the corpus under explicit and no maintenance with
every pass; no counterexample. Verdicts under a context (inside a case split) are not covered by it.

**Mutation controls** (`compiler/tools/sysc_listing_mutants.ml`). One fault is planted in the
listing and the checks are re-run; an accepted mutant fails the control.

| Example | Mutants refused |
|---|---|
| `SharedMaintenance/b2_r3` (explicit maintenance), every site | 76 of 76 |
| `SharedPreparation/Surface_baseline` (round helper, encoder), all passes | 153 of 153 |
| `QParamPPM/ZZmerge`, default and all passes | 110 of 110, 113 of 113 |
| `QParamPPM/GadgetLoop`, all passes | 116 of 116 |
| `GE2021Readout/readout`, default passes | 103 of 103 |
| `GE2021Readout/readout` and `GE2021Masked/cPrepMasked` with `cat-checks` | all but 2 each: a dropped or shortened decode of the cat band (F21) |
| a k = 2 program with a symbolic logical index (ladder and frame helpers) | 111 of 111 |
| GE2021 at the paper machine, from its dump: both round helpers, the encoder, `cPrepMasked`, `unaryQROMSegCoh`, `maskedPhaseParity`, `relocMajChain` | 139 of 140: the cat band decode (F21) |

Fault kinds: in a helper, every operation dropped, retargeted, changed, or overlapped in time; in
an authored unit, a call dropped, a loop one trip short, a decode dropped, shortened, moved by one
bit or started at time 0, a magic request dropped, a syndrome measurement dropped or written one
bit further, a round writing its syndrome one bit further.

With `--gaps` the control also plants faults that no listing checker claims yet. All of them are
accepted today (F20), except a dropped measurement whose bit a decode reads: a dropped gate,
route, request or frame update in an authored unit.

### 4.8 The passes after C2 keep each unit's operations (2026-10-02)

C2 validates the gate content of the expanded program (VPC). Three checks carry that to the
listing. Each compares a pass's output with its input, unit by unit and symbolically, so it holds
at every parameter point. Code: `compiler/lib/qec_to_sys/sysc_keep.ml`. A failure refuses the compile.

| Check | Statement | How |
|---|---|---|
| K4 | The VSC without its requests, releases and routes is the VPC. | statement for statement |
| K5 | The ASC is the VSC with every group qubit `g[e]` at `base(g) + e` and every invented record at `base(g) + e`, for one base per group; a `.qec` record stays at its place in the unit's `.qec` frame; a call passes the same arguments with the bases substituted. | in lockstep; the base of a group is fixed by its first use and every later use must agree (`Sysc_prove`) |
| K6 | In every scope the listing holds the ASC's operations, calls and requests, and its loops, guards and dispatches in order with equal bounds, conditions and selectors. | operations as a multiset of canonical keys; control statements in lockstep |

K6 recognizes three shapes that P6 introduces:

- a request of `count` qubits at `base` split into batches: trip `v` requests
  `min(L, count - v*L)` qubits at `base + v*L`, for `[count >= 1] + (count - 1)/L` trips;
- an operation of symbolic width under a 0/1-trip loop (a decode of a band that may be empty, in
  its two exclusive forms);
- two exclusive 0/1-trip loops merged into a `case`.

K4-K6 do not check that distinct groups get disjoint addresses (C5) or that the times respect the
dependences (C6). The three passes that run between C2 and P4 (`decide_presences`, `peel-first`,
`unroll-small`) are not compared with their input; L2 checks their effect on the census.

When the allocated units are kept (a dump, the mutation controls), K6 runs again inside the listing
checks, on the listing under test. With it the controls refuse every fault they plant in an
authored unit: a dropped gate, measurement, route, request or frame update, and the dropped decode
of a cat band (F20 and F21).

**C5, ancilla allocations never overlap** (`Sysc_keep.c5`, on the allocated program alone). An
allocation is a request, the workspace of a magic request, the frame a call hands its callee (as
wide as the callee declares), or the check ancillas of a round-helper call. Every statement gets an
extent: candidate starts and ends, each with a presence (0 where the statement allocates nothing,
as an empty loop). The checks, proved for every valuation under the unit's carried `requires` and
the ranges of the enclosing loops:

- two statements of one block are separated (every end of one at most every start of the other, or
  a candidate absent); statements that surely allocate are compared in program order, otherwise
  every pair;
- the trips of a loop are separated (every end of trip v at most every start of trip v + 1);
- the unit's extent lies inside the frame it declares, `[rv_anc, rv_anc + width)`.

With K5 (one base per group) and C4b (every element below its group's width), two distinct live
ancillas have distinct addresses. C5 reports what it cannot prove and does not refuse yet: the
corpus is fully proved; GE2021 has 25 obligations open in four units, Gidney2025 17 (F25). Each separation is tried plainly, then
with the strong facts, then (a stronger goal) with the end's presences at 1 and the start's at 0, which closed the
last one of CainXu2026's `qclaInitG` (a stride exactly met: the worst end is the next trip's start). Invented record bands
are not covered by C5.

**C6, dependences (first part)** (`Sysc_keep.c6_order`, run inside K6 when the operations'
durations are known). Rule 1 of C6: two operations that touch a common qubit, or a common record
with one of them writing (a decode writes what it reads), keep program order in time. Program
order is the allocated program's; times are the listing's; the i-th occurrence of an operation in
one is its i-th occurrence in the other. Requests count as operations on their qubits. A loop,
guard or dispatch of the scope is one item: each qubit or record its body names without a binder
of its own, from the start of its first use (trip 0) to the end of its last use (the last trip).
Addresses are compared through their exact linear forms (equal forms: the same qubit; forms that
differ by a constant: overlapping bands by the constants); accesses whose forms differ in their
variable part are not compared (P6 separates them by facts this check does not repeat). A call
whose callee names every qubit and record as `formal + literal` (round helpers, the encoder,
synthesized items) contributes the hull of its footprint, per space and argument, over the call's
whole interval; that is approximate (the callee may be done with a cell sooner), so a comparison
involving it that fails is counted as not compared, never as a violation. Other calls are not
compared. Times are compared by their literal difference, else by `Sysc_prove`. Results,
2026-10-02: GE2021 553,645 orderings proved, 68 not compared, none violated (213,982 and 225 before
call footprints and merged presences); Gidney2025 620,882 proved, 34 not compared, none violated
(220,250 and 533 before); the corpus none violated in three configurations. An if/else that P6 merged
into one dispatch (two exclusive presence loops in the allocated program) is paired with the
dispatch arm by arm, as K6 pairs it; before, the bodies of those branches were not compared at all. The controls plant "starts with the
previous operation on one of its qubits" in authored units: all refused. It runs in every compile:
in K6 after P6, and again in the listing checks; a violation refuses the compile.

**C6, one proof per form (2026-10-11).** Two times with the same terms (`Sysc_keep.exact_of`) differ by a
literal at every valuation, so both parts of C6 ask the prover once per form and not once per time. The
order check keeps, per pair of forms, the least difference of literals it has proved in the unit and asks
only below it (`after_by_forms`; a pair that is not proved is not kept). The span check reads the unit's
largest end of each form first and proves it once for the ends under the same dispatch arms; where that
proof fails, each scope is compared on its own as before (`c6_span`: `survey`, `under_largest`). The counts
of an accepted listing do not change. Controls: test `c6_forms` (dune); `sysc_listing_mutants --spans`;
`SYSC_K6_MUTATE=unit,k,d` in `sysc_listing_replay` (an operation at a clock time starts d ns earlier).
GE2021: the listing checks 30.4 -> 15.0 s.

**C6, spans: a unit's declared span bounds its execution** (`Sysc_keep.c6_spans`, item 3 of the
plan for time). Every operation of a unit ends by the unit's declared span, proved for every
valuation (`Sysc_prove`, the strong attempt second):

- an operation ends at its time plus its duration; a call at its time plus the callee's declared
  span at the arguments;
- a loop's operations end in its last trip: the trip-0 end plus (trips - 1) periods, times a
  presence that is 0 for an empty loop. An end that still depends on the index (an inner loop whose
  trip count moves with it) is bounded over the range: a presence or a remainder of the index is
  replaced by its largest value where a larger value only makes the end later (by its smallest on
  the subtracted side of a truncated subtraction), then `Gexpr.bound_over`. A loop of at most one
  trip has no period;
- a loop with a declared trip clock (`step S(v)`) ends by the sum of its steps, once every trip is
  shown to end within its step: by the listing tables when the body dispatches on a table read at
  the step's own position (each arm's end literal, every table position checked), else by the
  prover with `lo <= v <= hi - 1`;
- inside an arm `n:` of a dispatch `case e:` the fact `e = n` holds. For a presence of a variable,
  `1 - (1 - x)`, arm 1 reads x as x + 1 and arm 0 as 0 (the same valuations over the naturals).

A self-recursive unit declares its span as an argument its callers pass (`spans rv_span ns`, §4.6).
It is checked by induction on a formal its self calls decrease. A closed form S of the formals is
read off a self call (its span argument, the decreasing formals shifted back), and then three
things are proved: every call of the unit, its self calls included, passes S at its arguments;
every self call passes a smaller value of the decreasing formal; every end of the body, with each
self call ending at its time plus S at its arguments, is at most S at the formals. So at every rank
the execution lasts at most S, which is what each caller passes. S is only a candidate; the three
checks decide. The program's own calls are checked the same way, though it declares no span.

Results, 2026-10-02:

- GE2021: 34,014 ends proved, 0 open, every scope compared.
  - `unaryQROMSegCoh` is the recursive case: its closed form is `956173*(2^d - 1) + 388783*2^d + ...`,
    and every caller passes it.
  - `synthRotpZZ` and `synthRotnZ` are the trip clocks: every table position is checked.
  - `gIdealIQFTRead` nests a trip clock inside a trip clock, and each outer trip's times follow
    its inner loop. A trip's times may depend on the clocked index, since only the fit reads them,
    under `lo <= v <= hi - 1`. That is 415 trip ends of the outer clock and 3 of the inner, all
    proved.
- Corpus: every span proved, nothing left uncompared. With no maintenance, 60 examples and 36,287 ends; with background maintenance and `pack-calls,unroll-small,pipeline-loops,peel-first`, 31 examples and 13,345 ends; with explicit maintenance, 60 examples and 36,359 ends.
- Mutation controls (`sysc_listing_mutants --spans`) plant three kinds of fault: an operation
  delayed by its unit's span, a call delayed by it, and a recursive call that passes its span + 1.
  A scope the check does not compare counts as an escape. Results: corpus, 336 mutants over the three configurations, all refused.
  The first run let four through in `cPrepMasked`: the faults sat in a loop the check did not compare, and that is why such scopes now count as escapes. The loop was a one-trip loop whose period moves with an outer index; its period now plays no part.

The check needed two facts in the prover, `2^e >= e + 1` and the case facts above. It runs in every
compile with the listing checks, and an obligation it does not prove refuses the compile
(`SYSC_LISTING_REPORT_ONLY=1` reports instead). In the corpus, the in-compile checks add no refusal
in any of three configurations.

**C2 on family merges as emitted.** The certificate of a family merge is built at one member, so
C2 also simulates the statements P2 emits for the merge (family loops, cat preparation and reads,
decode and parities) at family sizes 1, 2 and 3 with every mask pattern the parameters produce,
blocks distinct, against the product of the fixed factors and the present members. GE2021: 13
instances over its two family merges. Larger families rest on the template being uniform in the
size.

## 5. Obligations → stages

| User obligation | Discharged in | Checker | Lean module |
|---|---|---|---|
| 1. extraction and logical measurement complete and correct for the declared code | P2 templates, P1 `A1`/`A2` | `C2` template check per code | `SysPasses/Templates` |
| 2. lattice surgery is the declared code's logical product measurement | P2 merge/split templates, P1 `A3`/`A4` | `C2` | `SysPasses/Templates` |
| 3. parameters: widths of syscall-provided ancillas and records | P5 | `C5` | `SysPasses/Allocation` |
| 4. syscalls injected correctly (route before 2q gate, request before use, release) | P4 | `C4` `⊢wc` | `SysPasses/Syscall` |
| 5. system invariants (bandwidths, parallel gates, qubits, decoders, factories) at compile time | P6 | `C6` | `SysPasses/Schedule` |

## 6. Trusting the artifact

The OCaml chain produces the artifact, and the checkers `C2`, `C4`, `C5` and `C6` run on each
pass's output. A failing check refuses the compile; it is never caught and ignored. Lean states
each judgement, proves the checker sound, and proves the semantic lemma. The trusted base is:
the rule definitions, their soundness proofs, the template check's stabilizer simulator, and the
readers.

## 7a. Where to pick up (2026-10-08)

The staged compiler's state at the end of the 2026-10-07/08 sessions, for whoever continues. Regression set:
`dune build @test/runtest-{staged_surgery_window,stream_z,multicode_sys,code_phases,phased_maintenance,synth_multicode,prefetch_magic,order_facts}`
(all green at this commit). Every item below is described in section 4.6a and the findings table.

Done:
- High-rate surgery windows (owner order "Parallel surgery lowering"; formalrv-54's design of 2026-10-06):
  P1 runs the surgery certificate; P2 lowers `surgery` / `extract surgery` / decodes / `split` (c7065cd6); C2 simulates every row of every round unit (36f180a5);
  rounds are generated units, one per slot shape, shared (form B', b490fc99, d7e1707d); a run of slots with a literal step is one loop (6459cc26).
  LP24 windows 0-4 of formalrv-54's generator are RESOURCE_VALIDATED by the OCaml VM; window 5 compiles but its VM run gave no verdict in 3 h.
  Regenerate the LP24 windows with `SURGERY_WINDOW_DUMP=<dir>` and `compiler/test/surgery_generator.exe --qec FormalRV/Audit/CainXu2026/CainXu2026.qec`.
- `prefetch-magic` base case (336a21e0, 89af1169, 186266cf); the Lean locality law's two halves: `FormalRV/Compile/Passes/Locality.lean` (Pauli) and
  `MagicDelivery.lean` (encoded deliveries), standard axioms.
- `mask=input` members under source-cell guards (S1 phase 2a, part 1; c9912b9a); CainXu's families pass P1-P5, C2 as emitted and P6 of unaryQROMSegCoh.
- Compile time: `keep-routes` (ea234d39); fast P6 by formalrv-70 (8dc620b2: Gidney2025 fan8 15.2 h to 6,018 s; GE2021 byte-identical).
- F65 (L2 census sums), `code_phases` test input.

Open, in the owner's order:
1. Surgery windows: orbit-family round units (CainXu O6 step 6, formalrv-54's symmetry rows); formalrv-54's variant A (windows inside the adder gadgets,
   `prepare_qec --opt surgery-windows`) end to end through P6 and the VM; an L1 rule for window rounds in the final listing; maintenance of bound blocks during
   a window (decision D4: today the VM charges both, an upper bound); routing of window gates (D6: every gate routed today).
2. S1 phase 2a part 2 (the product form of the masked block-product ladder).
3. Routing charge: formalrv-92 found contract routing 250-370x over the summed peak, with an unexplained 27x inner-loop charge in `hadamards`
   (trace with SYSC_P6_ONLY=hadamards), then a design to the owner.
4. `prefetch-magic`: the program-level lemma (a delivery moved ahead of a call is the same channel) from MagicDelivery; then the non-base cases
   (a request not first, one trip ahead in a loop).
5. Compile time: decide local-rounds' routed helpers before P4 (replaces `keep-routes`; L2b's `round_blocks` holds the rule); confirm
   `keep-routes` on Gidney2025 fan8 byte-identical; formalrv-70 continues on the yoked phase helpers' C2/C4, L2 demand, C4, L2b powerProductRelease;
   formalrv-92 on C1 contracts (73% of GE2021's 54 min) and C5. Same gate for all: byte-identical listings (corpus, GE2021, and the paper concerned),
   an independent review, the staged-compiler owner installs.
6. Measurements not taken (memory): Gidney2025's magic-wait share (base compiled, the 1 us-factory compile not run) and GE2021 with `prefetch-magic`.

## 7. Status (2026-09-30)

### OCaml (`compiler/lib/qec_to_sys/sysc_*.ml`, executable `compiler/bin/qec_sys_staged.ml`)

| Stage | Module | State |
|---|---|---|
| P0 parse | `Qec_text_input`, `Sysc_machine`, `System_contracts` | done; R1's `resource { … }` census line is dropped before parsing (the text reader refuses R1's own output otherwise) |
| P1 admit | `Sysc_admit` | done: A1 (`Code.check_wf`; its part 3 checks every declared representative against every check, which is A3, since a program names representatives only through the declared rows), shared `.qec` validators |
| P2 expand | `Sysc_expand` | done for the core fragment: alloc, `\|+>`, merge, extract, split, decode, magic (T, CCZ, AutoCCZ, and `\|Y+>` on a fresh block), `\|0>`/`\|+>` on fresh blocks and resets, frames, destructive readout, parity, source-register store, opaque rotation, loops, guards (a negated selector as frames or a complementary readout pair), calls |
| C2 templates | `Sysc_stab`, `Sysc_templates` | done: every emitted check and merge, by stabilizer simulation with affine signs, all block aliasings; merges memoized by shape |
| P3 maintain | `Sysc_expand.idle_maintenance` | done (2026-10-01): `--maintenance explicit`, R2's rule with R2's decode-job sizes (§4.6e); `background` uses the VM's maintenance service |
| P4 syscalls | `Sysc_syscall` | done: requests at definitions, releases after the last use, one route per ladder bundle (one per round under `route-rounds`) |
| C4 syscalls | `Sysc_check.syscalls` | done; exported to Lean and re-checked by the kernel (`--lean-syscalls`) |
| C4c record frames | `Sysc_check.record_frames`, `frame_cursors` | done (2026-10-12, F70); runs under `frame-order` only, before and after P5: in every run of a unit of the `.qec` its `.qec` records lie inside its `.qec` frame's extent and its invented frame starts at or above that extent's end; anything not proved refuses the compile. No Lean statement yet |
| P5 allocate | `Sysc_alloc` | done, including self-recursion (stationary per-level recurrence, as R1).  `.qec` record extents keep only the ends no other end provably dominates (`Sysc_lin.geq`); a self-recursive gadget of rank r is bounded by (r+1)·M′(r), M′ its per-level extent with every 0/1 presence bounded by 1, checked nondecreasing in r and independent of every argument a self call changes |
| P6 schedule | `Sysc_schedule` | done: list scheduling under all seven services and a live-ancilla budget; calls, loops, guards are barriers by default (`pack-calls` and `pipeline-loops` relax the first two, §4.6a); cross-signature dependences checked, long accesses as intervals, the live count restored after symbolic requests are released; call port windows, trip clocks (§4.6a) |
| C6 capacity | `Sysc_schedule.c6_segment` | done: every segment's per-service load and live-ancilla count recomputed at every start time from the placed operations alone (the finite check of `Capacity.capOK_sound`); a literal span over the authored literal runtime is refused (2026-10-01) |
| C5 ancilla allocation | `Sysc_keep.c5` | done for the corpus (2026-10-02, §4.8); not proved: GE2021 25, Gidney2025 17 (F25); CainXu `qclaInitG` 0 since the presence-bounded attempt; record bands not covered |
| C6 dependences | `Sysc_keep.c6_order` | done in the replay and mutation tools (2026-10-02, §4.8): GE2021 213,982 orderings proved, none violated; corpus none violated; run by every compile |
| C6 spans | `Sysc_keep.c6_spans` | done in the replay and mutation tools (2026-10-02, §4.8): every declared span bounds its unit's execution, including the self-recursive `unaryQROMSegCoh` (by induction) and trip clocks; GE2021 34,014 ends proved, every scope compared; run by every compile |
| K4, K5, K6 | `Sysc_keep` | done (2026-10-02, §4.8): P4, P5 and P6 keep every unit's operations, for every parameter point; corpus 66 of 66 |
| L1 listing templates | `Sysc_listing.templates` | done (2026-10-02, §4.7): helpers of the final listing, for every parameter point (helper bodies are literal) |
| L2 listing demand | `Sysc_listing.demand`, `Sysc_prove` | done (2026-10-02, §4.7): symbolic census against the `.qec`, by guard depth (F27); corpus 66 of 66 proved, in four configurations |
| L3 record discipline | `Sysc_listing.records`, `Sysc_prove` | done (2026-10-02, §4.7): corpus 66 of 66 and GE2021, every decode band matched and every order obligation proved |
| P7 assemble | `Sysc` | done |

Papers (2026-09-28, scratch machines and contracts, not kept; `.qec` regenerated
from the current `.qppm` with `prepare_qec --opt synth-rotations`; no listing contains an opaque
`ppm_rotate`):

| Paper | Result |
|---|---|
| Gidney2025 | compiles (8.6 MB, 147 s, 1.1 GB).  C2: 1,248 checks, 487 merges (525 aliasing cases) match `Surface`; C4: 63 units; C4b; C6: 2,770 segments; 17 source side conditions.  2026-10-02, at the paper machine (`Resource/Inputs/Paper`, `pack-calls,unroll-small,pipeline-loops,peel-first`, background maintenance): the first compile with every checker, 1,533 s (P6 1,382 s with the `clean`/`split` memo; it never finished before): C2 1,248 checks and 170 merges; C4 63 units; C6 capacity 1,486 segments; K4-K6 189 comparisons; C5 6,731 proved, 17 open (F25); L1 1,248; L2 306 equal, 24 more; L3 577 bands, 3,554 orders; C6 220,250 orderings, 0 violated; spans 27,168 proved, every scope compared. Listing 5.5 MB, identical across two builds. Not installed. |
| GE2021 | compiles (8.7 MB, 57 s, 1.0 GB).  C2: 1,456 checks, 339 merges (430 cases); C4: 61 units; C4b; C6: 2,413 segments; 17 side conditions.  VM at the paper point: `QUBIT_CAPACITY` on the paper machine (data 32,455,809 > 22,325,184, as found before).  On a loose machine with the A.2 inputs, v44p refused a declared span as possibly negative (an interval artifact of truncated subtraction, fixed in the VM as step N2, v44zb); v44zb then exceeded 24 GiB after 1,076 s without a verdict. |
| CainXu2026 | compiles (368 MB, 4.0 M lines, 1,965 s, 11.3 GB peak).  C2: 7,644 checks and 645 merges match `LP24`; 13,320 representative alternatives (9 helpers x 1,480 rows) match the declared rows; 325 merges with a symbolic index checked at one representative, 146 of them for every block identification by the template lemma; **0 unverified**; 14 source side conditions (`commuting=required`).  C4: 83 units; C4b; C6: 13,632 segments.  Not VM-checked: the inputs file lacks the A.2 parameters `ehA`, `ehR0`, `ehB`. |

GE2021 on 2026-09-29 (evening): one-zone parity source (formalrv-3c's switch, built by formalrv-d5),
the paper system machine with its factory contracts, the A.2 paper point. The program bound comes
from the P6 schedule evaluated at the inputs; the VM admission run was still in progress when
optimization stopped. Every configuration: C2 0 unverified; C4 and C6 pass.

| Configuration (`--opt` the §4.6a passes) | Surface round | Spacelike MAJ | Program bound |
|---|---|---|---|
| plain CCZ, 1,000 ns routes | 2,575 ns | 3.91 ms | 2.127 × 10¹⁶ ns (246.2 d) |
| AutoCCZ (R1 `--opt autoccz`), 1,000 ns routes | 2,575 ns | 2.55 ms | 1.674 × 10¹⁶ ns (193.8 d) |
| AutoCCZ, 100 ns routes, `layered-rounds` | 1,175 ns | 1.68 ms | 1.100 × 10¹⁶ ns (127.3 d) |
| 2026-09-30 morning: the same plus `pack-loops` and the carried preconditions (§4.6b) | 1,175 ns | 341 µs | 2.337 × 10¹⁵ ns (27.05 d) |
| 2026-09-30: plus the VM-conformance rules, quotients and trip-count bounds (§4.6c) | 1,175 ns | 341 µs | 2.137 × 10¹⁵ ns (24.74 d) |
| 2026-09-30: plus `late-items` (§4.6d) | 1,175 ns | 341 µs | **2.068 × 10¹⁵ ns (23.94 d)** |
| 2026-10-01: with the §4.6e changes, also with `yield-decodes` | 1,175 ns | 341 µs | **2.068 × 10¹⁵ ns (23.94 d)**, unchanged to the nanosecond |

The gap attribution is in `FormalRV/Audit/GidneyEkera2021/Resource/Reports/RUNTIME_GAP_ATTRIBUTION_2026_09_29.md`.

The listings carry `case`, `step` and listing tables; the canonical OCaml VM (`ftq_vm/ocaml`) reads them since 2026-09-29.
Costs the compiler chooses, reported rather than hidden: a word walk's trips last as long as the arm
each position selects (a declared `step` table of the arms' spans, exact).

Corpus (`scripts/check_staged_corpus.py`, both VMs, the canonical OCaml VM of 2026-09-29):

| Configuration | both VMs | OCaml VM | faster / slower than R2 |
|---|---|---|---|
| default | 47 of 66 | 59 of 66 | 13 / 10 |
| `--opt pack-calls` | 52 | 64 | |
| `--opt pack-calls,unroll-small,pipeline-loops` | 52 | 64 | 16 / 5 |
| every pass of §4.6a (2026-09-29) | 52 | 64 | |
| every pass of §4.6a–§4.6c with `pack-loops` (2026-09-30) | 52 | 64 | |
| the same plus `late-items` | 52 | 64 | |
| 2026-10-01: `--maintenance explicit` (§4.6e) | 57 | 64 | |
| 2026-10-01: plus `yield-decodes`, the interface bound and the Python VM's limit raised (§4.6e) | 63 (65 with the corrected fixtures) | 65 | |
| 2026-10-01, final: the same after the stage-folder conversion and the corrected fixtures | **65 of 66** | 65 | |

No pass introduced a refusal. On 2026-10-01, every failure was traced to its cause (§4.6e).
- Ours, fixed: idle maintenance (6), the interface's `private_qubits` (`cPrepMasked`), and decodes that
  could not overlap rounds (`GE2021Preparation`).
- The checker's limit, raised: `GE2021Readout`.
- Fixture claims specific to R2's encoder, corrected by their lane: 5 preparation cases.
  `GE2021PreparationShared` and `GE2021Preparation` pass both VMs once compiled against the corrected
  specs.
- **One left, not the compiler's:** `GE2021Const/cPrepConst`. The OCaml VM bounds the strided frame
  sites of `X̄` on blocks `addBase + i` (stride 729) by their hull, 2,161 qubits against the authored
  27·n = 81. R2's listing is refused identically, and the Python VM, which counts sites, passes both.
  The OCaml VM is frozen (owner formalrv-d5).

The QParamPPM examples have no contracts; the harness writes one per machine (authored gadgets at the
machine's capacity, round helpers derived).  A contract whose profile exceeds the machine is refused at
compile time, since the VM reserves the whole profile for every call.

### Lean (`FormalRV/Compile/SysPasses/`)

| Module | Result |
|---|---|
| `Syscall` | `check_runs`: an accepted program's every run (any trip counts, any guard outcomes) satisfies the route/request/release discipline; `check_unit_no_leak` |
| `Reorder` | `run_time_order`: executing by start time (ties in program order) equals program order when dependent pairs keep their order and independent events commute |
| `SyscallOrder` | `commute_of_indep`, `time_order_runs`: the system-call discipline survives scheduling |
| `Layout` | `place_disjoint`, `place_within`: P5's cursor layout gives pairwise disjoint bands when every loop's pitch bounds its trips |
| `Capacity` | `capOK_sound`: the load checked at the operations' start times bounds the load at every instant |
| `Records` | `group_exact`, `read_bit_written_once`, `written_bit_read_once`, `check_sound`: two chains of bands from one base to one end cover the same bits, each once (L3's judgement at one parameter point); `batches_chained`: a request P6 splits into batches tiles the requested range (K6) |
| `Certificate` | `checkTree_sound`: a certificate of a symbolic inequality (case splits on a polynomial, `s >= 1` or `s <= 0`, and Farkas leaves: `c * goal - Σ λ_i * fact_i` with nonnegative coefficients after normalisation) proves `goal >= 0` at every valuation of natural atoms where the facts hold; `checkTree` is decidable and evaluates in the kernel (`decide`). The exporter from `Sysc_prove` is open: the prover recomputes the goal per branch (a subtraction exact in its case), so a branch must carry its atoms' values as facts; derived facts (floor, subtraction, power, table, product) need their justification from the atoms' meaning; and the translation of an expression into a polynomial is itself trusted until mirrored in Lean Exporter: every yes of `Sysc_lin.farkas` is re-checked with integers before it is returned (a failed re-check withdraws it), and `SYSC_CERT_OUT=path` writes each distinct leaf as a `checkLeaf ... = true := by decide` term; `scripts/check_prover_certificates.py` has the kernel check them. GE2021 729 and Gidney2025 1,261 distinct leaves (of 157,829 and 201,948 simplex answers) accepted by the kernel; the case splits above a leaf and the facts' truth are not yet exported |
| `Allocation` | `bands_disjoint`: a unit at one parameter point (allocations, sequences, loops with trip-dependent addresses) whose extents meet C5's checks (a block's items separated in order, a loop's trips separated in order) allocates pairwise disjoint bands |
| `Census` | `census_eq`, `census_keeps`: L2's structural census (an operation once, a sequence adds, a loop multiplies, a guard counts its body when taken) is the number of executed operations of the kind; K6's judgement keeps every census |
| `Order` | `check_sound`, `start_le_of_check`: C6's dependence walk at one parameter point (per cell, the latest write end and the latest read end) accepts only sequences whose dependent pairs keep program order in time, the earlier ending before the later starts; that is the hypothesis of `Reorder.run_time_order` |
| `Spans` | `ends_le_bound`, `within_span`: a unit at one parameter point (operations, loops, trip clocks, calls); under the checker's side conditions (each trip within its step, each callee within the span its call charges) every operation ends by the checker's bound. A self-recursive unit is the finite tree of its calls at one point |
| `ProverFacts` | the facts `Sysc_prove` and `Sysc_lin` add about their atoms hold for the atoms' values under `NExpr.eval`: a subtraction's two cases with its value and `a -. b <= a`, a presence's range, the floor's bounds, positivity and steps of quotients, powers of two (`>= 1`, `>= e + 1`, monotone, doubling), `tablemax(t, b) >= t[j]` for `j < b` and its monotonicity, a sum's additivity and monotonicity, the presence count `Σ k < N . [x - (k + c) >= 1] = min(N, x - c)`, a fact times an atom. With `Certificate.checkTree_sound` this covers a leaf's arithmetic and its facts; the exporter does not yet tag each fact with the lemma it instantiates |
| `Chain` | `resource_sound`: at one parameter point, the checker verdicts K6 (`Keeps`), L2 (demand at most the census), C6 dependences (`Order.Check`) and C5 (`Allocation.Checked`), with the three links that rest on the OCaml stated as hypotheses (the trace's kinds are the listing's `run`, its ends are within the span as `Spans.within_span` gives (`span_link`), its bands are the allocation model's), give: every demanded kind of work executed at least as often by the allocated program and by the listing, dependent operations ordered in time, every operation within the declared span, ancilla bands pairwise disjoint. `Unit` (operations at their times, sequences, loops with periods, trip-clocked loops, guards, calls, at one point; a dispatch at a point is its guards) with its own `trace` (a call one instance), the full execution's `ends` (callees included) and its projections `toKeep`, `toSpans`: `kinds_eq`, `ends_eq` and `bands_eq` (ancilla bands, addresses affine in the trip index, `toAlloc`) prove the kinds, span and band links for every unit (`trace_ends`: without calls the own and full ends coincide), and `unit_resource_sound` gives completeness, causality, the declared span and disjoint bands with those links discharged. Not yet: the dependence link (instance timing and cells), non-affine trip addresses, and the reading of a `.sysprog` unit as a `Unit` (the OCaml); `loop_ordered`, `loop_trips_ordered`: a loop's trace (its trips one after another, times that may read the trip index) is ordered when C6 orders each trip and the cross-trip condition fin x k <= d*P + start y (k + d) holds for every dependent pair of trips k, k + d < n (the dependence link for loops) |
| `Trips` | `trips_ordered_bounded`: a loop of trips every P; if every pair of operations that may share a cell at a distance d below D satisfies fin x <= d*P + start y (C6 trips, F32), and every operation lies within [t0, t0 + D*P] (`far_ordered` covers the larger distances), then any two operations of different trips on a common cell are ordered in time; `trips_ordered_indexed`: the same with times that read the trip index (trip k + d read at its own index, F34); `sequential_ordered`: trips each starting after the previous one ends (every end at most P + the next trip's every start) are ordered whatever their cells |
| `Monotone` | `nondecreasing_sound`, `end_le_last`: the syntactic test `Sysc_keep.nondecreasing` over the shared evaluator `NExpr.eval` (sums, products, the left of a truncated subtraction and a numerator with an index-free right side, a base under an index-free exponent, an exponent over a literal base at least 1, the bound of a prefix maximum); an accepted trip end at any trip `k < hi` is at most its value at `hi - 1`. `sumBelow_mono` is the case of the bounded sum, which has no `NExpr` image |
| `Keep` | `keeps_ops`: two units related by K6's judgement (each scope: the same operations as a multiset, the same loops and guards in order) run the same operation instances, up to order |
| `Ladder` | `ctrl_list_prod`, `ctrl_neg`, `ctrl_conj`: controlled ladders compose to the control of the product, a negative row is a control `Z`, and controlling a conjugate conjugates on both branches (C2's template lemma).  `round_measures`, `proj_idem`, `proj_orth`, `proj_sum`, `proj_herm`: a check round (`H`, `ctrl P`, `X` readout) applies `(1 ± P)/2` on outcome 0/1, and for a Hermitian involution these are complementary orthogonal projectors, so the round is the projective measurement of the row C2 matched |

All eight use only `propext`, `Classical.choice`, `Quot.sound`. `Records` and `Keep` were checked with `lake env lean` (2026-10-02); no `lake build` covers `SysPasses` yet.  Translation validation: the exported
VSC of `SplitBinding/split1000`, `QParamPPM/ZZmerge` and `GE2021Masked/cPrepMasked` (d=27; 1,456
checks, 6 merges) is accepted by `check` in the kernel (`decide +kernel`).

### Findings (in addition to R2-1..R2-9)

| # | Finding |
|---|---|
| F1 | A `.qec` program header's `c:` total does not bound its syndrome register (`PaperExtraction/one`: `c: 0` with `syndrome[0,8)`); record extents are computed instead. |
| F2 | `Qec_text_input` refuses the `resource { … }` census line R1 prints into every `.qec`. |
| F3 | R2 never discharges `commuting=required`.  `GE2021Masked/cPrepMasked` measures `Z̄[ctrlIdx] X̄[addBase+i]`, undefined when `ctrlIdx = addBase + i`; the `.prog` states `requires … (ctrlIdx < addBase ∨ addBase+n ≤ ctrlIdx)`, which the `.qec` loses.  The staged compiler reports it as a side condition. |
| F4 | Authored `runtime_min` lower bounds are fitted to R2's listing structure; the Python VM cannot support them for a different (faster) valid schedule of the same program. |
| F5 | Route validity is per route, not per qubit (the VM invalidates a whole route when any of its qubits is re-routed); a scheduler that orders only per qubit can break it.  P6 makes a gate read its route's qubits (`SyscallOrder` states the requirement). |
| F6 | `Qec_ast.max_idx` bounds two symbolic ends by their **sum**, so a unit's record extent was the sum of every band end it names (sound, loose, and 59 s on Gidney2025).  Dominated ends are now dropped. |
| F7 | The recursive `.qec` gadget `unaryQROMSegCoh` (GE2021) had its self calls' record extent counted as 0 (a placeholder "refused later" that recursion support made reachable).  Now bounded by induction (P5 row above). |
| F9 | In the `.sysprog`, an operation's time is an offset from its unit's start and only a call resets it, so a unit's times repeat the sum of every earlier span, and its addresses repeat the sum of every earlier width.  On Gidney2025 and GE2021 that was about 250 M expression nodes each in times and again in addresses: the listing could not be rendered.  Three fixes, all general: (1) exact simplification, where a truncated subtraction `a − b` with `b ≥ a` provable is 0 (the `.qec`'s aliasing presences are often constants in disguise); (2) clocks, cursors and addresses kept in `Sysc_lin`'s polynomial normal form; (3) a span or a width, as the clock or cursor advances by it, has each remaining block-aliasing presence bounded by 1.  (3) is an upper bound: time and space are over-reserved only when two blocks do alias.  The unit's own declared span is exact, and the structural widths callers reserve use the same bound as the placement.  Times fell 75× (G25: 245 M → 3.3 M nodes). |
| F10 | Route validity under list scheduling.  A gate used to "read" every qubit of its licensing route (F5), which on a machine with wide routes is thousands of accesses per gate (LP24's |Y+> encoder: 453,389 gates, >11 GB).  Replaced by a route shadow: each route records its qubits once; a gate raises its route's last gate end; a route, request, release or magic request starts after the last gate end of every route, dead or alive, it may touch.  A first version forgot a route once it was invalidated in program order and was wrong (the VM refused five corpus programs): operations placed later can start earlier. |
| F11 | C2 on a large code.  Merge shapes were memoized by the logical-ancilla blocks' addresses, so every address re-simulated (CainXu: tens of minutes); a port now enters the shape by its position.  The stabilizer simulator multiplies rows and tests commutation a 64-bit word at a time (exact; cPrepMasked's C2 0.5 s). |
| F12 | P5 laid out every loop trip at `origin + (v − lo)·W`, including the 0/1-trip presence loops by which the `.qec` spells an if/else (R1's `for rv_g0 < 1 − (1 − d)`).  Their binder then entered every address and every frame argument (GE2021's recursive `unaryQROMSegCoh` passed `rv_anc + 3377320·rv_g0 + …` to its self calls), and the VM walked the recursion level by level (20 GB and rising).  A loop of at most one trip now lays its trip at the origin (exact: the body runs only at v = lo); GE2021's listing has 752 instead of 5,723 mentions of that binder. |
| F13 | A self-recursive gadget declared its span as a closed form in its rank.  It now declares `spans rv_span ns`, and every call, its self calls included, passes the per-level recurrence bound at its arguments (as R2's listings do); the VM checks the body against the value passed.  That check exposed F14. |
| F14 | P6 and P5 advanced the clock and the ancilla cursor past a recursive unit's step guard `for rv_g0 < 1 − (1 − d)` by its bound with the presence taken as 1.  At d = 0 the base case was therefore placed after the guard not taken, whose period includes two phantom children (d − 1 truncates to 0): the leaf ran to 3L against a declared L, and its ancillas overran the reservation (VM: `CALL_SPAN`, then `SSA_REALLOCATION`).  While a recursive unit is placed, presences of its rank now stay exact; the per-level bound L and width A are still taken with every presence bounded.  The recurrence S(d) = (2^(d+1) − 1)·L then holds exactly (reproduced on GE's `unaryQROMSegCoh` verbatim: d = 3 validated at 15·L, d = 5 at 63·L), and the VM summarizes the recursion parametrically: 6 walks at d = 5 instead of 63, 0.7 GB instead of 1.8 GB, and on GE2021 a few GB instead of more than 20 GB. |
| F15 | Found by a witness sweep (`scripts/sweep_staged_witness.py`, 2026-10-02): the VMs check a listing at its witness only. With a symbolic round count, a batch of decode jobs is `r / g` jobs plus one leftover job present when `r % g ≠ 0`. `span_bound` took that presence as 1, so the clock passed the leftover's slot at every count `g` divides: `SharedMaintenance/b2` at 4, 6 and 8 rounds finished one decoder latency late (73,600 ns against R2's and the budget's 71,600 ns) and was refused. An over-count, so no audit figure was too small; no corpus witness was an even count above 2. A presence of a remainder now stays exact. |
| F16 | Mutation controls (2026-10-02; eleven single faults planted in a valid staged listing, `SharedMaintenance/b2_r3`). **No checker of the final listing looks at gate content.** A dropped CNOT, a CNOT on the wrong data qubit and a dropped H are accepted by both VMs. C2 checks templates on the VSC, before P4–P7, so a fault those passes introduced would not be seen; an R2 listing has no template check at all. Needed: the template check re-run on the helper bodies of the emitted listing. |
| F17 | Same controls. **Nothing checks that the listing does the work the `.qec` demands.** Removing an idle block's maintenance rounds together with their decodes is accepted by the OCaml VM. The Python VM refuses it only through the fixture's authored `runtime_min`; a spec with no tight lower bound would not. Needed: a demand check of the listing against the `.qec` (the census of `scripts/census_staged_vs_r2.py` is the first, differential form: staged and R2 agree on 60 examples and 88 swept points). |
| F18 | Same controls. **The OCaml VM is resource-only.** It accepts a dropped route, a dropped measurement, a round loop one trip short and a dropped decode loop; the Python VM refuses those (`ROUTE_REQUIRED`, `RECORD_NOT_READY`, `PENDING_SYNDROME`). The Python VM expands every operation, so it cannot run a paper-point listing. For GE2021 and CainXu the record discipline (every syndrome bit written before its decode and decoded once) is therefore checked by nothing; C4 covers routes, requests and releases. Needed: C6 dependences as a symbolic checker on the listing. |
| F19 | 2026-10-02. L1 and L2 (§4.7) close F16 for the compiler helpers and F17 for counts. They found **no compiler fault**: every corpus listing passes under every optional pass, with explicit, background and no maintenance. GE2021 at the A.2 paper machine (the 23.94 d listing): **accepted by L1, L2 and L3.** L1: 1,456 round checks and the 1,432-gate encoder. L2: 62 units, 195 entries equal the demand and 29 exceed it (cat-check decodes), all proved for every valuation; the two walk units have no `.qec` demand. L3: 706 decode bands matched, 5,474 order obligations proved, none open, 2 units with masked slots (F23). The first two GE2021 runs were refused by L2 and L3 for prover and matcher limits (sums over 0/1 masks written as `case` arms, a peeled loop, a write chain extended past its decode), none a compiler fault. |
| F23 | Found by L3 on GE2021 (2026-10-02). **A family extraction decodes slots it never writes.** `cPrepMasked` and `unaryQROMSegCoh` extract a family merge's members under a mask (a bit of a classical constant); the `.qec` declares one syndrome slot per member, the listing writes the slots of the members present, and the decode reads the whole declared band (with `parallel-decode`, one decode job per slot, absent members included). The bits of an absent member are decoded and never written. This charges decoder jobs and classical traffic for syndromes that do not exist: an over-count, so no audit figure is too small, and its size in the 23.94 d figure is not measured yet. L3 accepts it only in the named masked-slot mode and lists the units. |
| F28 | 2026-10-02, **a soundness fault in the span check itself**, found on Gidney2025 (`gGradientPrep`). A loop with a trip clock was charged as ending at the sum of its steps. But a clocked loop that follows other work has its trip times offset by its base B (here 2,480,050·g), so its end was understated by B. Now each trip must end by B + its step and the loop ends by B + the sum of the steps (sound for any B free of the index; B is the start of the body's first item). GE2021's clocked loops start at 0 or prove with the base, so its results stand (34,014 proved, re-run). |
| F87 | **Opt-in in main's staged compiler (`normal-keys`, §4.6a).** Fixed on `codex/audit-logical-checkpoint` (daf7f32e: `Sysc_lin.monus` folds after the cancellation); the merge of 26 October 2026 keeps main's staged compiler (owner decision), where the fix is the option `normal-keys`, off unless named. 2026-10-25, **K6 keyed one value under two keys where a truncated subtraction of a truncated subtraction appears only after a common part cancels.** Pinnacle's `pnPrimeStep`: P6 prints an H, two X measurements, two ladder calls and a request at `... + 1304379*(D - 1 - q + 1 - 2)`, that is `((D - (1 + q)) + 1) - 2`; the allocated program holds `D - 1 - q - 1`. `Sysc_lin.poly` folds `(x - y) - b` into `x - (y + b)` when the minuend is one truncated subtraction, and cancels the part both sides hold; it tried the fold before the cancellation, so after the common 1 cancelled, `(D - (1 + q)) - 1` stayed an atom of its own instead of `D - (2 + q)`. The key printer writes `D -. (1 + q)` as `D -. 1 + q`. Read as `(D - 1) + q`, that hid the cause. A first fix in 743dbf47, a K6 reading of operands over loop ranges, rested on that misreading and is withdrawn (the code is removed). Fixed: after the cancellation, a minuend left as one truncated subtraction takes the subtrahend again (`Sysc_lin.monus`; each step reads the parts of an atom built before it, so it ends). Test `compiler/test/keep_monus.ml` (49 cases: the Pinnacle spellings and `((D - q) + 1) - 2 = D - (q + 1)` share a key; `((D - q) + v) - 1` and `(D - (q + 1)) + v`, 1 and 0 at D = q, v = 1, do not; equal plain keys have equal values on 400 random expressions and 400 of the shape `((x - y) + c) - e`). K6 keeps `pnPrimeStep` on the Pinnacle System listing |
| F86 | **In main's staged compiler since 26 October 2026 (§4.6a).** The P6 checkpoints (`SYSC_P6_CACHE`, 217d2710; none unless the variable is set) and this fix (743dbf47) were written on `codex/audit-logical-checkpoint`. 2026-10-25, **a unit restored from a P6 checkpoint did not register the listing tables P6 registers while it schedules the unit**, found on Pinnacle's System compile. `declared_step` registers a derived table of arm spans (`synthCodenZStep`) as a side effect; with every unit restored, `derive-contracts` refused the span of `synthRotnZ__Processing`, which reads that table, as having no literal bound. Fixed: a scheduled unit's checkpoint is its `.p6` record and the tables scheduling it registered (`.tables`); a `.p6` written before (no `.tables`) derives the step tables its scheduled body reads again from the unit's loops (`Sysc_schedule.rederive_step_tables`), and a unit whose table is still missing is scheduled again. The staged corpus compiles byte-identical with the cache off, filling it (106 units, 318 files), restoring every unit from it, and with every `.tables` removed. On Pinnacle all 188 checkpoints of 2026-10-24 restore and the compile reaches the contract capacities |
| F85 | **Opt-in in main's staged compiler since 26 October 2026 (§4.6a).** The option `reuse-instances` (9d0536d7) was written on `codex/audit-logical-checkpoint`, and the prover fixes named below are the option `fact-contexts`; without them every instance is derived in every scope, as before. 2026-10-23, **P6 derived every quantified instance again in every nested scope**, found on Pinnacle's `pnReverseStep` (74 quantified clauses in its requires). `with_more_facts` instantiates the unit's quantified and conditional clauses at every binder in scope, for every loop, arm and operation scope, and each instance's conclusion is a large presence expression whose linear form asks two facts at every truncated subtraction: 52 million questions, about 3.1 hours of P6 for this one unit after the prover fixes of 2026-10-22/23 (fact generations by context b50c23aa/cb69534f, answers per context 11be4ebe, no fact added twice f2f673a2, the cancellation test 176c0107, two facts over a context's parent 5d4c5247; each byte-identical on the staged corpus). With the option `reuse-instances` (off by default, by the owner's decision of 2026-10-23) an instance is derived once, in the outermost scope where its bounds and premise are proved, and the scopes inside keep its facts. Every fact is still the clause at a valid assignment, so the option is sound; an instance's form is the outer one where the inner facts would have linearized a truncated subtraction further, so a schedule may be less tight. Bounds and premises are still checked in every scope, so an instance first provable inside is still added. The staged corpus compiles byte-identical with and without it (50/50, `min-arms` both ways) |
| F84 | 2026-10-22, **closed 2026-10-22: a program compiled at its parameter point had no live-ancilla budget.** The program's budget (the machine's qubits less the data register and its blocks' measure qubits; F31, F50) was evaluated at the `.qec`'s witness only. A paper stage has no witness, so where the data width reads parameters (CainXu2026, GE2021, Vanilla; Gidney2025's is a number) a `--point` compile scheduled the program with no budget: its ancillas were never held to the machine's qubits, and no call or loop holding private ancillas was packed at the program level. F50's check before scheduling evaluates the widths at the point; the budget and `program-room` now do too. Found by the Cain–Xu machine study: on 380,950 qubits the compiler emitted a listing whose `hadamards` statement (three |Y+> trips in flight) the VM bounds at 381,355 (`CAPACITY_NOT_ADMITTED`); it now refuses that machine with the VM's count, "a call of `hadamards` holding 17355 ancillas exceeds the live-qubit budget 16950". Listings of record: GE2021's paper point is unchanged (`a91094b0`); CainXu2026 at its committed machine changes only in the program's last statement (the measurement loop, period 35,380,000 -> 34,868,000 ns: 2.1 s shorter, peak there 372,254, VM-validated; the verdict of record `04a55745` stands); Vanilla's register-tiles listing is 1.03 s shorter at the same peak, RESOURCE_VALIDATED with `--require-specs`. Test: `compiler/test/program_point_budget.ml`. |
| F83 | 2026-10-17, **closed 2026-10-18: a synthesized rotation's declared `|T>` count was not checked against its certified word.** `ppmrot(...) with tSynth[e] magic states` lowers (`Sysc_expand.walk_units`, `--opt synth-rotations`) to a walk of `Rotation_synthesis.word e`, whose own tables the compiler registers, so the listing requests the word's `pi/8` items whatever `tSynth[e]` declares. GE2021 and Gidney2025 declared the words' counts; the Cain-Xu paper point declared `tSynth` = 94 at depths 4-30 and 0 above, and `synthBits` the same, so its `.qec` stated 22,843,467 `|T>` requests while a listing walks 25,606,545, and Lean's gadget-row theorem (`GadgetRows/Theorem.lean`, hypotheses `ctDepthL k <= synthBits[k]`, `ctDepthT k <= tSynth[k]`) did not apply at that point. Fixed: `qec_sys_staged --point` refuses a point whose `tSynth` differs from the words' `|T>` states (`Rotation_synthesis.t_items`, `declared_t_mismatch`; test `staged_refusal_report`), and the Cain-Xu point declares the certified `tSynth` and `synthBits` (`ctDepthT`, `ctDepthL`, the GE2021 and Gidney2025 tables; its `synthAnc` stays 1 at every depth, which over-reserves). Every other committed `.inputs` file already declared the words. The Cain-Xu `.qec` now requests the 25,606,545 `|T>` states its listings walk (`export_hierarchy.exe --state-counts`: `T` = `T_listing`, `declared_tsynth_is_words` true). The VM verdict of record (listing `d6405bac`, 2026-10-13) was evaluated at the earlier tables: no listing reads `tSynth`, and `synthAnc` is unchanged, so its runtime and qubits do not depend on the correction; the larger `synthBits` widens only the readout gadgets' declared record extents. That listing is not retained; a VM run at the corrected point needs the one-zone stage the Cain-Xu lane owes. |
| F82 | 2026-10-16, **closed 2026-10-18: with `stream-decodes` a derived contract stated one decoder fewer than the VM holds.** A streamed decode holds its decoders over [t - window, t + duration] (the VM's rule, and the scheduler's `fits_lead` inside a segment), but `derive-contracts` took a unit's printed peaks as the largest of its statements', each scheduled apart, and its printed sweep took each item from its start: a window that opens before its statement missed what the statements before it still hold. In GE2021's `cPrepMasked` (n = 2,086 at the paper point) the 2,087 cell decodes of the loop `rv_dec45` start together (period 15·[n >= 2783] = 0 ns) and their 29,025 ns windows open 27,945 ns before the preceding batch decode ends: 2,087 + 1 + the held patch's maintenance decoder = 2,089 measured, 2,088 printed. Fixed in `Sysc_schedule`, active only with `stream-decodes` and `derive-contracts`: a unit keeps the printed decoders that each placed item, statement and loop holds over its span (`holds`); a segment's printed sweep takes each item from its window's start and the holds under the windows that open before the segment; a loop adds those holds to its trips in flight; a serial loop whose trips issue streamed decodes is charged a trip's windows over the trip before (`window_holds`: a hold is passed over when it ends by the window's start on the naturals or at every instance of the unit's box); the reserved peaks stay at least the printed ones. Test: `decoder_latency` (seven F82 cases). Reproduced, then fixed, by `qec_sys_staged` built from the shared head (cwd = repo, `FORMALRV_HEAP_BUDGET_MB=8000`) with the paper point's 25 options plus `stream-decodes,cell-decode`: listing `88edfcfc`, 1,071,010,928,011,703 ns (12.396 d), 17,737,805 qubits; the contracts that change are `cPrepMasked` 2,088 -> 2,089 (the VM's measure), its callers `ctrlAddConst`, `mulAccConst`, `mulAccConstLow` and `mulFromLowConst` +1, and `unaryQROMSegCoh` 2,058 -> 2,059 (measured 2,058: one decoder conservative). `resource_vm --json --validate-resources --require-specs --collect-contract-violations` with the paper point's machine and inputs: RESOURCE_VALIDATED, the same runtime and qubits, no violation, no inferred contract (670 cpu-s). The paper point's own recipe still compiles to `48ca8503` byte for byte. Whether the GE2021 point adopts `stream-decodes` (14.235 d -> 12.396 d) is the owner's decision. |
| F81 | 2026-10-15, **K6 keyed one value under two spellings of a nested truncated subtraction, so `distance-loops` could not be used on GE2021.** GE2021's recipe of record (title machine, 23 options) cannot be validated by the VM: its walk of listing `7faabb04` ends `STRUCTURE_LIMIT` (more than 2,000,000 summary nodes) in `gIdealIQFT` after 3,041 cpu-s and 34 GB, where the inverse QFT's step reads synthesis tables at a distance between two loop indices (F74's form). With `distance-loops,call-ranges` K6 refused the compile at `gIdealIQFTRead`: the allocated program holds three |AutoCCZ> workspaces at `(q - (q - z)) - 1`, the listing at `q - (1 + (q - z))` (q = `qecParam70`), equal at every valuation (`Nat.sub_sub`), and `merge_monus` merged `(x - a) - b` only for literals a, b. Fixed: when some key of a scope is counted differently on the two sides, K6 reads the operations and calls of those keys again under the identity for any subexpressions (`ck_nest`, `merge_monus_nest`) and compares again; equal keys still denote equal values, a scope K6 accepted before never enters the second reading (no listing byte changes), and `ck` itself is unchanged (keying every operand that way held K5 for more than ten minutes: rebuilt nodes are new to `Sysc_lin`'s memo). `merge_monus` and `merge_monus_nest` share one rebuild (`rebuild_subs`); `reset` clears the new memo and flag. Test `compiler/test/keep_monus.ml` (23 checks: the plain keys keep the two spellings apart and the nest keys join them; controls that must stay apart; 400 random expressions keep their value and equal nest keys have equal values; the flag is cleared after a raise; `reset`). Reviewed by an independent reader (ACCEPT WITH CHANGES; the three changes are in). The compiler suite otherwise as before (`recursive_record_context` and `pass_state_reset`'s `patch_measure` fail at 815f6832 too). **GE2021 with `distance-loops,call-ranges`:** listing `48ca8503`, program runtime 1,229,886,185,045,626 ns = 14.23 d and 17,737,805 qubits, both equal to `7faabb04`'s (only the contracts of `gIdealIQFTRead`, 1,941,652,935,220 -> 7,574,482,165 ns, and `synthRotpZZ` move); the VM in default mode with `--require-specs`: RESOURCE_VALIDATED at the compiler's figures, 61 contracts checked, 676 cpu-s, 4.3 GB. Open: a scope-level test of `k6_scope` itself. |
| F80 | 2026-10-13 (review), **a window could end before the last use of its cells.** Found by an independent reader of `guard-windows` (F78); the fault is in the computation the calls' port windows had before it. `entry_windows` gives each entry of a footprint the hull of the intervals of the logged accesses of ITS signature. An access whose signature is no entry's matched nothing and was left out: a record-parity family read with more than 16 members or a symbolic count is logged by `accesses` with its binder in the signature and a symbolic length, where the footprint (`op_footprint`) has the hull over the binder. If another access of those records was logged, their entry's window ended there, and a later trip could rewrite them before the parity read them. Everywhere else (`ready`, the late pass, `conflict`) such an access meets everything; here it failed narrow. Fixed (`0702a47d`): (a) an operation is logged with the accesses of its own footprint (`window_accesses`), so its signatures are the entries'; (b) an access that matches no entry of its space, or whose length is symbolic, widens every entry of its space; (c) a packed guard's read of its selector opens the entries it meets at the guard's start and closes none (`entry_windows ~opens`): an entry the body reads again later opens with the guard, and one that only the selector meets keeps the whole guard. **The first form of (c) was itself narrow** (`0702a47d`; found by a second reader put on the fix): the selector was logged as an interval of zero length at the guard's start, which took a selector-only entry from the whole guard to its start. The VM reads a guard's selector where the body's first statement starts, which the late pass can move after the guard's start, and C6 trips does not read a guard's selector at all; so a later trip that writes those cells could be placed before that read with nothing to say so. Repaired in `20156097`. No window is narrower than under the rule before `0702a47d`, with one exception that is right: an entry whose only toucher matched nothing before had the whole span by default and has its toucher's interval now. Tests: six direct cases of `entry_windows` in `compiler/test/guard_windows.ml` (an entry written at 0 to 10 ns and read at 100 to 110 ns by an access of no entry's signature is in use until 110 ns, not 10; an entry only the selector meets keeps the whole span). **No listing moved**: Gidney2025's whole listing (`6f59542c`, with the first form and with the repair), Vanilla's transform cut with and without `distance-loops`, and the whole Cain-Xu listing (`d6405bac`, compiled by formalrv-50 with a diagnostic build of the first form) have the same bytes with the fix. In Gidney2025's compile 2 of 92,021 logged accesses matched no entry (in the two logical-frame units of the yoked code, where no window changed); under the first form of (c) 102 of 9,612 windows were narrowed, every one the selector entry of a guard whose body does not touch the selector's cells again, and no byte moved (in a `.qec` of the chain a record written in a loop is a fresh cell each trip, so no two trips share a selector that one of them writes). **The old rule was narrow on a paper all the same:** in the Cain-Xu compile 62 of 1,011,514 logged accesses matched no entry and seven port windows of three units changed (the transform's two-wire rotation items `synthItemZZ4`, `ZZ6`, `ZZ20`: in `ZZ6` two windows on syndrome bands open 44 ms earlier and one stays open to the unit's end); none of them bounds a period in that program. |
| F79 | 2026-10-13 (review), **the trip check passed over loops it could not read, called a descending symbolic stride ascending, and its count was read as a count of proofs.** Found by an independent reader of C6 trips (F32) told to break it; each confirmed in the code and by a test. (1) A loop none of whose items the check can read (a body that is one call to a callee without a footprint; a nested loop with a declared step; a nested loop of symbolic bounds whose addresses read its index) has no parts, and `parts = []` was asked before the failure: the loop was not compared, not listed and not counted. **This hid the adder cells' loop of Gidney2025** (`gidneyForwardProp`, one call of `gidneyInterior` every 288,510 ns in a span of 438,760 ns, the loop behind F75's 7.29 d): `gidneyInterior` has no footprint for C6 (its addresses read two formals, `3·i` and the data base, where `footprint_of` wants a formal plus a literal). Now the failure is asked first and such a loop is listed. (2) For two accesses of one key with a symbolic coefficient C of the index, `apart_by C k` returned apart outright for k ≤ 0, which holds only for C ≥ 0: with `data[B + n·(K − 1 − v) + 6]` and `data[B + n·(K − 1 − v)]` the cells coincide at n = 6 and nothing was said. Now C ≥ max(k, 0) has to be proved. (3) A callee's footprint was computed under the facts in force at its first call (the caller's preconditions and loop ranges, the enclosing ranges since F78) and kept for every caller; a caller's range of `rv_s18` is not the callee's loop of that name. Now it is computed under the callee's own preconditions and frame facts (`under_own_facts`, `Sysc_lin.without_facts`). (4) The summary's first number counted pairs EXAMINED (two operations of two trips that overlap in time, or that may share a cell), incremented before the test; reports that called it pairs proved in order (F75 to F78, the points' READMEs) said more than the check does. The line now reads `trip pairs examined (apart in cells or in order in time unless listed)`. (5) (second reader; older than this review) A declared-step loop is taken as serial on the span check's proof of its fit, registered under the unit, the binder and the printed step. Two loops of one unit with the same binder and step (a peeled trip and the loop it came from, two arms of a dispatch) shared the registration, so the proof of one vouched for the other, also where the span check had not compared it. The proofs are counted now, and a loop is serial by fit only when every loop of its unit with that binder and step has one (`20156097`, `clocked_loops`; no count of Gidney2025's listing changes, where the span check compares every scope). Not changed, noted: a guard's selector is no access of the check; a call's end is its callee's declared span, unchecked where the span check has scopes not compared (none in Gidney2025). Fixed in `0702a47d`; test `compiler/test/trip_check_cases.ml` (listings written out by hand: a loop of one call without a footprint is listed; blocks that stride down by a symbol are listed, up by it are not; two declared-step loops of one binder and step with one proof are both listed; each case fails with its fix taken out). **Gidney2025's listing, the same bytes:** 1,387,859 pairs examined, 41 loops not compared, 0 not proved, 23 loops listed where the check before listed 14 (`gLoop1` 5; `gLoop2` 1; `gLoop3Step` 3; `gQftMeasure` 2; `gUnloop2` 1; `gidneyAddNoCarry` 2; `gidneyForwardProp` 1; `lookupPP` 3; `powerProductRelease` 1; `prepMaskedP` 2; `tailAfterPrimes` 2): these are the loops whose order across trips is judged by the VM alone. **The VM does judge them** (negative controls on cuts of the listing, a loop's period shortened by hand, VM `3b077728` with `--memory-tails`; one control per listed loop, each refused once its period is short enough, one loop having a single trip): the adder cells validate down to 288,235 ns and are refused below with LOOP_BORROW_OVERLAP; the release's corrections down to 64,925 ns (the listing has 65,200); the two loops of the QFT measurement down to 110,125 ns (110,400); each 275 ns under the listing's period, the request and Hadamard with which a cat-state round begins before it touches the shared block. The whole Cain-Xu listing, the same bytes (formalrv-50): 1,096,229 pairs examined, 56 loops not compared and 1,220 listed where the check before printed 34 and 1,218. |
| F78 | 2026-10-13, **a guarded block was scheduled as touching every qubit block of its footprint for its whole length, and the trip check did not know the ranges of the loops around the one it compared.** (1) A packed guard is one item of its segment (F67), and the pipeliner compared two trips' guards as wholes. The release of Gidney2025's power product measures each product and, when the outcome is 1, applies a CZ to the product below it and the address qubit of its level through a fresh logical ancilla: a guard of 138,174 ns that touches the address qubit, which every trip of the level shares, from 72,974 ns to its end. The corrections of a level ran every 138,214 ns. Staged option `guard-windows` (with `pack-loops` and `pipeline-loops`; off unless named; §4.6a): a packed guard has what a packed call has, a window on each entry of its footprint (the hull of the intervals in which the items of its body touch it; `entry_windows`, shared with the calls' port windows), and the pipeliner lets the later trip's window open when the earlier trip's has closed. Nothing else reads the windows. Test `compiler/test/guard_windows.ml` (four trips, each a measurement of its own qubit and, under its outcome, a |Y+> ancilla measured jointly with its own qubit and with a qubit all trips share: 116,450 ns apart without the option, the guard's length, and 24,950 ns with it, the time a guard spends on the shared qubit, nothing else of the listing changing; the shared qubit measured first and last, 141,400 → 74,850 ns; nothing changes without `pack-loops` or without `pipeline-loops`; the trip check proves every pair in order). (2) The order of two overlapping trips on a common cell is proved by C6 trips on the listing (F32), not taken from the windows. On the release it listed every such pair as unverified, with the option or without (52 at the point before, where the trips already overlapped by 10 µs; over 900 with the option, on the lookup alone): the address qubit is at `(k + a − (1 + s)) − 1280` for the level s of the loop around, a truncated subtraction that is linear only once s ≤ k − 1 is known, and an address that is not linear is not proved apart from any other. C6 trips now reads, for a loop, the ranges of the loops around it (lo ≤ v ≤ hi − 1 for each enclosing index, the facts it already took for the loop itself; always, not an option; no listing byte changes). Test: the same four trips inside a loop over i with the shared qubit at q[2 − i]; the case fails when the ranges are taken out. **Judged on cuts first** (F75), against F77's listing: the 6-bit lookup alone 39,513,108 → 34,913,226 ns, the 5-bit lookup 21,085,024 → 18,821,590, the steps of loop 3 63,626,002 → 59,026,120, of loop 4 122,507,292 → 115,692,700 and of unloop 3 147,560,466 → 134,223,338 ns, every one validated by the VM under the mode at the same peak, 1,053,667; the power product, the additions and the steps of loop 2 and unloop 2 unchanged; the program's own tail statements validate alone. The listing `6f59542c` from the cold `.qec` `8e295c70` (a compile of 4.6 min): one prime 26,754,168,745 → 24,633,946,545 ns (−7.9%; lookups 11.41 → 9.93 s, measured fix-ups 3.99 → 3.66 s, phaseups 1.80 → 1.49 s); C6 2,141 scheduled segments; C6 trips 1,387,859 pairs examined, 0 not proved, and 14 loops listed where 129 entries were: the 117 pairs on shared blocks are proved, the 12 loops the check cannot compare remain, and two loops of the QFT measurement are new on the list. Their guarded corrections overlap by 17 µs with the option (every 110,400 ns; 138,214 before, one after another), and their qubit address `3·(32 − (v + 1))` is a truncated subtraction under a bound that is a choice of two written with presences (min(q + 1, 32)), which the check cannot read: they are left to the VM, which validates the QFT measurement alone and in the whole program. Open: that reading (a case split on the presence). Whole program, VM `3b077728` run with `--memory-tails`: RESOURCE_VALIDATED, 534,510,582,881,367 ns = 6.19 d (15.1% below the point before), peak 1,053,667 qubits on 1,054,000, 1,298 decoders of 1,550, 2 factories of 6; the current point since 2026-10-13, `Counterfactual_q1054k_guard_windows`, its verdict taken in the mode (the owner decided the contracts' correction and the ANDs' overlap, F77; `guard-windows`, `923ab877`, was added under the standing brief and not decided on its own). `guard-windows` has no Lean statement. |
| F77 | 2026-10-13, **a loop whose trip is more than 256 items was never overlapped, and a factory's output tiles were counted twice.** (1) The pipeliner compares the items of two trips pair by pair and took no body above 256 items. The AND of Gidney2025's power product is 496 items (a magic state, three merges with their rounds and decodes, the corrections); its trips do not conflict at half a trip's distance, and it ran every 215,450 ns, a whole trip, 150,000 ns of which it waits for a magic state of its own. Staged option `wide-loops` (`a15ecf52`; with `pipeline-loops`; off unless named; §4.6a): the bound is 1,024 items; nothing else of the pipeliner changes. Test `compiler/test/wide_loops.ml` (a loop of four trips, each a |T> state and a row of merges with data qubits of its own, on a machine of four factories: a trip of 171 items runs a quarter of a trip apart with and without the option, the two listings equal; a trip of 275 items runs one trip after another without it, 668,750 ns, and a quarter of a trip apart with it, 167,188 ns, nothing else changing; nothing changes without `pipeline-loops`). (2) Found while sizing that overlap on cuts: the factory contracts gave the factory's whole footprint as workspace (the paper's 3 × 4 tiles, 16,224 qubits, l.1171 and l.1186; for the AutoCCZ contract of ours six more, 24,336), and a listing requests the output blocks before the state and holds them, maintained, for the 150 µs of production, where the paper's state is inside the factory's area until it leaves (l.1580). Nine tiles of every AutoCCZ in production were counted twice. Owner decision 2026-10-13: the workspace is the factory's tiles without its output's, 12,168 qubits for both contracts (`8b6fdeb0`: the generator, `Inputs/Paper/paper.machine`, its README); the contracts' gates, decoders and classical data are still those of every tile. **Judged on cuts first** (F75). With the corrected contract alone the 33-bit addition under the mode is the same 20,525,866 ns at a peak of 1,034,475 qubits (1,046,643 before). With `wide-loops` as well the compiler overlaps the ANDs two factories at a time, every 107,725 ns, whatever machine it is given (it does not count a held patch's maintenance, §4.6a), and the VM under the mode needs 1,053,667 qubits; owner decision: a machine of 1,054,000. The listing `321325f3` from the cold `.qec` `8e295c70` (the pairwise comparison of the 496-item trip is most of a compile 16% longer): one prime 29,028,089,395 → 26,754,168,745 ns (−7.8%); C2 35,928 helper checks; C6 2,139 scheduled segments within every machine service; C6 trips 1,371,543 pairs examined, 0 not proved, 129 unverified as before; L3 1,381 decode bands tiled exactly, 4,665 decodes proved to start after their writes. Cuts under the mode, every one validated: the 6-bit power product 14,186,944 → 8,585,244 ns (−39.5%), the 6-bit lookup 45,182,008 → 39,513,108, the 5-bit lookup 23,507,774 → 21,085,024, the steps of loop 3 69,297,002 → 63,626,002, of loop 4 127,571,542 → 122,507,292 and of unloop 3 159,331,266 → 147,560,466 ns, all at a peak of 1,053,667; the additions and the steps of loop 2 and unloop 2 as before in time, at 1,034,475; the program's own tail statements validate alone, at most 1,040,256. The whole program was not run on this listing: the point installed the same day adds `guard-windows` (F78), and its whole-program verdict is the one that confirms these cuts. `wide-loops` has no Lean statement. |
| F76 | 2026-10-12, **a fresh logical ancilla was prepared when its unit started, however late its first use.** The list scheduler starts an item as early as its inputs allow, and the late pass (`late-items`, §4.6d) never moved an item that holds ancillas of its own. The rounds that follow a preparation hold their measure qubits: they stayed at the unit's start, and with them the patch's request and its encoder. Gidney2025's adder cell requested the two logical |+> ancillas of its carry's CNOTs (a CNOT is a ZZ merge and an XX merge with such an ancilla) at 0 ns and held them, maintained, to 297,030 and 399,310 ns; for its first 150,250 ns the cell only waits for its magic state. Found on the cuts of F75. Staged option `late-prep` (with `late-items`; off unless named; §4.6a): the late pass also moves the rounds that follow a preparation (`Sysc_expand.reencode`'s loop, known by its binder) on a block that is no data block, to the latest start before the first later item that conflicts with them, within the services, the unit's contract and the live budget at the new place; the request and the encoder follow by the existing rules; rounds that nothing later uses stay; a merge's extraction rounds do not move. (A first version moved every item that holds ancillas and touches no data block; on the test program it put one parent's extraction rounds 25 µs after the other's. Withdrawn before any result: the option names preparations. On Gidney2025 the two versions give the same listing.) Test `compiler/test/late_prep.ml` (a |T> state from a factory of 135,000 ns and a |Y+> ancilla, then their joint Z measurement: the patch's request 0 → 113,375 ns, its encoder 250 → 113,625 ns, its three rounds 1,700 → 115,075 ns, ending where the state arrives; every other statement, the rounds of the merge's extraction on both blocks among them, where it was; the program ends when it ended; the patch's qubit-time 1,773,000 → 752,625 qubit-ns; nothing changes without `late-items`). On Gidney2025: the cell requests the two ancillas at 178,306 and 279,336 ns and holds them 118,724 and 119,974 ns; its span is 438,760 ns as before; the 33-bit addition under the mode peaks at 1,046,643 qubits (1,049,613 without the option), below the 1,047,739 of the point before; the X readout of an addition's output (`mxDescending`, 32 bits) is 1,625,035 → 1,171,195 ns, its trips closer, with 1,194 decoders for 1,131. With F75's option, compiled for 1,050,000 qubits (owner decision): one prime 31,192,693,745 → 29,028,089,395 ns (−6.9%); listing `bc72f8e7` from the cold `.qec` `8e295c70`, a compile of about 4.5 min; C2 35,928 helper checks; C6 2,138 scheduled segments within every machine service; C6 trips 1,367,985 pairs examined, 0 not proved, 129 unverified as before; L3 1,381 decode bands tiled exactly, 4,665 decodes proved to start after their writes. Cuts under the mode, every one validated at a peak of at most 1,046,643 qubits: the 33-bit addition 25,033,366 → 20,525,866 ns (−18.0%), the comparison 25,199,701 → 20,541,951, the modular add-subtract 25,802,109 → 21,144,359, the 6-bit lookup 45,215,608 → 45,182,008, the steps of loop 2 (31 bits) 48,430,429 → 39,864,679, of unloop 2 (21 bits) 33,041,165 → 27,480,915, of loop 3 75,348,592 → 69,297,002, of loop 4 142,565,482 → 127,571,542 and of unloop 3 168,578,646 → 159,331,266 ns; the program's own tail statements (the Z readout, the gradient preparation, the two QFT measurements) validate alone as well. Whole program, VM `a57db395` run with `--memory-tails`: RESOURCE_VALIDATED, 629,850,887,585,355 ns = 7.29 d (6.9% below the point before), peak 1,046,643 qubits on 1,050,000, 1,298 decoders of 1,550, 2 factories of 6. Compiled for 1,048,000 qubits the two options give one prime of 29,456,369,395 ns (−5.6%; listing `e4ff3f66`), and its twelve cuts validate at the same peak. The run repeated on the landed VM `a57db395` gives the same verdict; the current point since 2026-10-12 (owner decision), `Counterfactual_q1050k_memory_tails`, its verdict taken in the mode, until F78's. `late-prep` has no Lean statement. |
| F75 | 2026-10-12, **a loop whose trips overlap was charged one whole peak per trip in flight, and a call its peak until it returned: the adder's cells ran one after another.** A cell (`gidneyInterior`, 438,760 ns) holds its factory's workspace, 24,336 qubits, for its first 150,250 ns only (F69). A second cell in flight was still charged a second whole peak (39,323 qubits), which the machine does not hold, and the pipeliner mirrors the VM's charge: each cell waited out the one before it and then its own 150 µs for a magic state. Owner decision (a VM rule for trips that overlap, within the VM's design and for every program): the VM mode `--memory-tails` (VM_PEAK_STAIRCASE.md §9.9: a trip in flight is charged what its body still holds at its age, a call laid at an exact time its decreasing curve; off unless asked for; the verdict says `memory_tails: true`; written on branch `vm-tail`, reviewed and landed by the VM lane after its own gates) and the staged option `memory-tails` (off unless named; §4.6a), its mirror in the scheduler: a unit's tail read from its listing, the trips in flight bounded by the sum of the trip's tail at 0, P, 2P, …. Test `compiler/test/memory_tails.ml` (the cell of the VM's own cases: tail 110, 10 from 3,000 ns, 0 from 10,000 ns; the sums 130, 140, 250 and 110 at periods of 4,000, 3,000, 2,000 and 12,000 ns; a body that rises late is charged its later peak from its start; a rise and a release of one instant; a call as its callee's curve; more than eight steps cut to eight that are nowhere below). **Judged on cuts** (owner, 2026-10-12: judge the parts, not the whole program every time). A cut is one operation with everything it reaches and the idle maintenance of all data qubits, taken from the listing and run alone in the VM: 5 s, where the whole program is 6 minutes and 6 GB; the same cut of the `.qec` compiles in about a minute. At the point before, the cuts give the whole run's figures: the 33-bit addition 25,033,366 ns at 1,045,866 qubits, the loop-4 and unloop-3 steps at the program's peak of 1,047,739. What the cuts found, each without a whole run: (a) with `memory-tails` the compile for 1,048,000 qubits overlaps the cells, one every 288,510 ns (a cell without its wait for a state), and the VM under the mode refuses the addition at 1,049,613 qubits: the older cell is charged 3,747 qubits at that age (3,122 from 300,000 ns; nothing above what the loop keeps from 410,000 ns), and the scheduler counts no maintenance for a held patch where the VM does (§4.6a); (b) on 1,050,000 qubits (owner decision of that evening) the addition validates, 25,033,366 → 20,525,866 ns, and the loop-4 and unloop-3 steps are refused at 1,051,486: an addition there runs beside 1,873 more qubits; (c) the cause is F76, and with `late-prep` every cut validates. The result is F76's. `memory-tails` has no Lean statement. |
| F74 | 2026-10-12, **a nest whose rotations read their word at the distance between two loop indices could only be walked pair by pair** (found on textbook Shor's inverse QFT, `FormalRV/Audit/Textbook`, by a trial walk of its listing; the Cain–Xu listing showed the same the same day). `for i < n: for s < i:` three rotations at depth `i - s + 2`: the length of a rotation's word, its time and its ancilla offsets are table values read at an index that changes on every inner trip, so the VM cut the outer loop to single trips and the inner loop to single pairs, 8,386,560 at n = 4096, of which 8,264,145 are rotations of length zero (the words stop at depth 32). Nothing was wrong in the listing; its form made every pair its own case. | fixed by the listing's form: `distance-loops` (§4.6a) cuts the nest at the last distance with a word and counts the near loop by distance. Three things the first compile showed: (1) the far calls cannot be dropped, L2 counts one walk per rotation of the `.qec` ("SHORT OF THE DEMAND: 1170 < 1190 at n=35"), so they are written at the walk's first empty index instead; (2) L2 could not compare the cut listing with the demand, a sum over two ranges against one sum, and counts such a pair as the one loop when it proves it is (`cut_loops_census`); (3) a round helper's call whose address holds `n - (n - 30)` is not proved local by L2b. On the whole program (`FormalRV/Audit/Textbook`, the 23 options of its recipe and this one) one gadget contract of 40 moves, `qftInv`: 64,941,075 ns shorter (the swap loop after the nest gets another pitch) and `qubits` 3,623,380 -> 4,057,754; the program's qubits are unchanged and its runtime is shorter by the same 64,941,075 ns of 3.37e17. The VM of `b4ad3f2b` validates that listing in strict mode in 273 cpu-s at the compiler's figures; before, it could not finish the walk |
| F73 | 2026-10-12, **a block's decode after a merge was one job, however many independent patches the block is; a streamed job stated the window of the shortest round of the whole compile; and the trip-order check compared trips further apart than the loop has trips.** `parallel-decode` cuts an extraction's decode by parent block. A concatenated or yoked block extracted in its every-round phase (F72) is many patches whose checks share no qubit, and it was one job: Gidney2025's copy between a yoked block and a hot patch decoded ten rounds of the block's 34,680 inner checks in one job, 565,769 ns after the last round, of a transfer's 792,959 ns, where the hot patch's own job takes 20,000 ns and the paper assumes a reaction time of 10 µs (Gidney 2025 l.91, l.1223). Owner decision (decode the block patch by patch, within the VM's design, consistent with the paper, and as a general rule: nothing specific to one paper): staged option `cell-decode` (with `parallel-decode`; off unless named; §4.6a). **(a) Cells.** `Code.decode_cells` derives the cells from the declared checks: the run length c when the checks, in declared order, fall into two or more runs of c consecutive checks, each run connected through shared qubits, no qubit shared between runs. Nothing is declared and no syntax is added: a surface patch has none, the yoked block has none when its outer checks are extracted with it, and its inner phase has 289 cells of 120 checks. **(b) Jobs.** An extraction whose parents are all surely present keeps its slot layout (`Sysc_expand.decode_plans`); its decode is one job per slot and, for a slot with cells, a loop of one job per cell that reads the cell's bits of every round: a decode with one band per round, the VM's own form, so the VM is unchanged. L3 tiles the cells' bands by the rounds' writes and L2 counts the same decoded bits. **(c) Windows.** Each such job names the round helper whose calls wrote its bits (the staged IR's `Decode` carries it), and with `stream-decodes` its window is the rounds times that helper's span, not the rounds times the shortest round helper's span of the compile: the calls of a round helper on one block act on the same qubits and run one after another (STREAMED_DECODE.md). The first compile, of (a) and (b) without (c) (listing `bb6371f4`), was refused by the VM of record: `CAPACITY_NOT_ADMITTED`, "decoders: reservation 1587 exceeds limit 1550". A cell's job has a last window of 1,200 bits, 11,923 ns; against rounds taken as the hot patch's 1,075 ns (a window every 10,750 ns) it needs two decoders, 578 for the block's 289 cells beside the 1,005 of maintenance; against the block's own rounds of 2,425 ns (a window every 24,250 ns) it needs one. The compile's capacity check (C6) had accepted that listing: it counts a streamed decode's decoders over the decode's own span, the VM over its window as well, so streamed jobs that overlap only through their windows are counted by the VM alone; not changed, the VM is the judge. **(d) Trip order.** With one decoder a job the scheduler starts the 289 jobs 22 ns apart, so a job outlasts 541 later starts, more than the loop has trips. `Sysc_keep`'s trip-order check (C6 trips) compared a trip with every later one within that time; at a distance of 289 the band of one round of a cell is the band of the next round of another cell, a distance no trip of the loop reaches, and the 13 loops were reported as unverified (left to the VM). The distance is now bounded by the loop's literal trip count: two trips of a loop of n are at most n − 1 apart. Idle maintenance and its contract are unchanged by all four. Test `compiler/test/cell_decode.ml` (the yoked fixture [[144,2,12]] merged with a surface patch: the cells of the inner phase (8), of the whole code and of a surface patch (none) and of six hand-made check lists; one job of 1,632 bits becomes 16 jobs of 12 bands of 8 bits and one job of 96 bits; nothing changes without `parallel-decode` or where the block has no cells; with `pipeline-loops` the 16 overlapping jobs' loop is proved by the trip-order check, where it was unverified before (d); with `stream-decodes` and a d = 5 patch a cell's job states 6,725 ns a round and the patch's 9,125 ns, where the one job stated the shorter). On Gidney2025 with F70–F72: the decode of a cold merge ends 20,000 ns after its last round (the hot patch's own job; the 289 cells' jobs of 11,923 ns end with it), a transfer 792,959 → 237,190 ns, the streaming of a prime 2.04 → 0.62 s; one prime 32,619,908,537 → 31,192,693,745 ns (−4.4%); listing `f430f4ea` from the cold `.qec` `8e295c70`, a compile of about 3 min; C2 35,928 helper checks; C6 2,137 scheduled segments within every machine service; C6 trips 1,348,729 pairs examined, 0 not proved, 129 unverified as before; L3 1,381 decode bands tiled exactly by writes (811 before), 0 not tiled, 4,665 decodes proved to start after their writes. VM of record (`33982b32`): RESOURCE_VALIDATED, 676,820,752,989,379 ns = 7.83 d, peak 1,047,739 qubits on 1,048,000, 1,298 decoders of 1,550; the current point on 2026-10-12 (owner decision), `Counterfactual_q1048k_cell_decode`, until F76's. `cell-decode` has no Lean statement. |
| F72 | 2026-10-12, **a merge's extraction measured every check of every parent, also the checks a code schedules once in thousands of rounds.** A code may declare check phases with their periods (YOKED_COLD_STORAGE_PROPOSAL.md P1); the staged compiler refused `phase=` on a merge's extraction ("a phase belongs to one declared code block, not to a merged one"), so each of the 44 rounds of a copy between Gidney2025's yoked block and a hot patch ran the block's 95 outer checks, which its declaration schedules every 4,444 rounds. Owner decision ("consistent with the paper": the streaming is "interleaved with the required yoke checks", Gidney 2025 l.1178–1179): a merge's extraction may select a phase. `expand_extract_multi` takes each parent's round helper and check count by that parent's phase (`Code.parent_phase`: the phase where the parent's code declares phases, every check of an unphased parent), and refuses a phase no parent declares; the single-code expansion no longer refuses a merge; the demand census of L2 keys a merge's rounds by each parent's phase. The lowering emits it under `prepare_qec --opt merge-phase` (QPPM_TO_QEC_PASSES.md, the optional-pass table). Test `compiler/test/merge_phase.ml` (the yoked fixture [[144,2,12]] merged with a d = 3 patch: `phase=inner`, 12 rounds of 128 + 8 checks instead of 142 + 8; the staged compiler calls the block's inner helper and the patch's whole helper). On Gidney2025 with F70 and F71: the 13 merges with a cold block call `surfaceRound__YokedSurface2D_d11_w16_ws__inner` (2,425 ns) instead of the whole helper (11,775 ns); a transfer 1,205,881 → 792,959 ns, the streaming of a prime 3.11 → 2.04 s; one prime 33,680,292,233 → 32,619,908,537 ns (−3.1%); cold `.qec` `8e295c70`, listing `acf8deb0`, a compile of about 2.5 min, C2 35,928 helper checks and 95 of the outer phase's helper compiled for the maintenance contract only. VM of record (`33982b32`): RESOURCE_VALIDATED, 707,791,297,846,569 ns = 8.19 d, peak 1,047,739 qubits on 1,048,000, the same reservations; the current point on 2026-10-12 (owner decision), `Counterfactual_q1048k_merge_phase`, until F73's. The outer checks stay on the maintenance service's schedule. What was left of a transfer was mostly its last decode window (0.57 ms): F73. |
| F71 | 2026-10-12, **a round too large for one route ran its heavy checks' ladders one after another.** A round is layered (its ladders emitted step by step, `layered-rounds`) only when its qubits fit one route, because the layered order puts few consecutive gates on shared qubits and P4's bundles would route nearly every gate on its own. Gidney2025's yoked block `YokedSurface2D_d11_w16_ws` [[34969,194,44]] does not fit: its round has 34,969 + 34,775 qubits and one route of the machine carries 12,168 (121,680 qubits/µs for 100 ns). P4 then routes each check's ladder on its own, and a qubit is in one live route at a time (C4: a gate needs one live route over both operands, and a route ends the routes of its qubits), so two heavy checks that share a qubit run their whole ladders one after the other. The block's 62 yoke checks of 176 sites, over 5,739 qubits, ran in four classes, 4 × 8.8 µs: the round took 37,325 ns, and each of the 12 transfers between cold and hot storage of a loop-1 trip runs 44 of them (1.64 ms of a 2.33 ms transfer). A replay of `layer_ladders` on the block's checks gives 179 steps (8.95 µs) for every candidate order. New option `heavy-route` (with `route-rounds` and `layered-rounds`; off unless named): a grouped round too large for one route runs its checks of more than 16 sites (`Sysc_expand.heavy_weight`) after the others; their ancillas are defined after the light checks' operations, so P4 gives the heavy gates a run of their own and one route (their qubits must fit one route, else the round is as before), and their ladders are placed by `layer_ladders`. On every qubit the operations that do not commute keep the checks' definition order (the light checks, then the heavy ones in the layering's order), so the round is the checks run one after another in that order. C2 (`Sysc_templates.check_helper`) read a grouped round as "every definition first"; it now reads one as "two definitions in a row" and refuses an operation on a check ancilla defined after it; L1 checks the timed round of the listing and needed no change. Test `compiler/test/heavy_route.ml`: a [[60,1,1]] code with two X checks of 20 sites that share ten qubits, on a machine whose route carries 40 qubits; the round is 2,650 ns with the option and 3,525 without, the two heavy checks share one route of 32 qubits, the light checks keep their routes, C2 counts the same 59 checks; nothing changes where one route carries the whole round or cannot carry the heavy checks. On Gidney2025 with `frame-order` (F70): the block's round 37,325 → 11,775 ns, a transfer 2,330,081 → 1,205,881 ns, the streaming of a prime 5.99 → 3.11 s, one prime 36,567,237,833 → 33,680,292,233 ns (−7.9%); listing `094b6dad`, a compile of about 3 min, C2 36,023 helper checks, L1 36,023 round-helper checks in the listing, C5 0 not proved. VM of record (`33982b32`): RESOURCE_VALIDATED, 730,802,145,689,749 ns = 8.46 d, peak 1,047,739 qubits on 1,048,000, 1,144 decoders, routing at its limit as before (the current point: 915,945,758,248,417 ns = 10.60 d, so −20.2% with F70). What is left of a transfer: 44 rounds at 11.8 µs (0.52 ms) and 0.57 ms for the last decode window, ten rounds of the block's 35,399 syndrome bits through one 624 bits/µs decoder. The listing was the current point on 2026-10-12 (owner decision), `Counterfactual_q1048k_heavy_route`, until F72's. |
| F70 | 2026-10-12, **the scheduler could not prove a unit's `.qec` records apart from the records the compiler adds, so the three merges of each AND of the lookup ran one after another.** A unit's records are in two frames: the records the `.qec` names, at the `.qec` frame's formal (`rv_qsyn`, `rv_qrec`) plus the `.qec`'s own offsets, and the invented records (a merge's joint outcome, a split's, a cat's bits), at the invented frame's formal (`rv_is`, `rv_ic`) plus a cursor of P5. P5 starts the program's invented frames at its `.qec` extents and hands every callee a cursor, so the two never share a cell; the linear forms cannot show it where a `.qec` offset is a product of a formal and a loop index (Gidney2025's power product: `(125 + 525*(2^(k - 1) - 1))*(i - 1)`): the frame fact's extent is not linear and the offsets are opaque products. Every invented record written in such a loop then waited for the `.qec` records of the trips before. Found with a trace of the scheduler's separation test; a missing `2^x >= 1` fact, the first guess, gave 0.14%, and the fact-times-atom rule (`with_fact_atoms`) 1.3% of the 13.4% a build that assumed the separation showed. New option `frame-order` (off unless named). `Sysc_lin.frame_apart`: a form in a unit's `.qec` frame and a form in its invented frame, of the same register, are apart (the first test of `separated`, `may_overlap`, `Sysc_schedule.apart`, and of the trip check of C6); it answers only after the new check C4c has passed for every unit of the compile (`frame_atoms`, cleared by `reset`). C4c, `Sysc_check.record_frames` before allocation and `frame_cursors` after it, proves for every run of a unit of the `.qec`, per register: (a) every record it names through its `.qec` frame formal lies in [Q, Q + X), Q the frame and X the unit's extent (`Sysc_expand.qec_extents`, read with the presences the unit's carried preconditions decide, as the unit's body is); (b) every record it names through its invented frame formal lies at or above I; (c) I ≥ Q + X. (c) holds for the program and is carried to a callee whose `.qec` frame is handed inside the caller's (its end, with the callee's extent at the call's arguments, at or below Q + X, and its invented frame at or above the caller's); where a caller hosts a callee's `.qec` frame in an invented group (a rotation's word walk hosts its items' records) (c) is proved directly after allocation. (a) is read from every `.qec` band of the unit, every `.qec` frame handed to a gadget and every band a compiler-added unit (round helper, surgery window unit, frame helper, word walk: a unit with no `.qec` extent) reads or writes through its formals; each lies inside [Q, Q + X) or at or above the base of one invented group of its register. A band's end over the enclosing loops is bounded in two ways, either of which proves it (`Gexpr.extremes` throughout, the form the extents are written in; the linear route of C4b with a slack), and compared as polynomials or by the linear prover under the unit's preconditions. Anything not proved refuses the compile; the first three forms of the check refused Gidney2025 (an extent with an undecided presence, the hosted frames, a frame helper that takes a band as base and length), which is why the statement is per run. Test `compiler/test/frame_order.ml`: a gadget of 3k trips with two merges each runs 136,617·k ns with the option and 183,771·k without; the rule's own answers; fourteen controls on the check before allocation and five after. On Gidney2025 (the current point's cold `.qec` `ae8b49ad` and machine): C4c proves 4,816 `.qec` bands, 362 `.qec` frames handed to gadgets, 318 bands of compiler-added units inside their caller's extent and 103 inside an invented group, 374 invented frames handed on, 10 of them above a hosted `.qec` frame (0.4 s). One prime 42,212,978,158 → 36,567,237,833 ns (−13.4%): a 6-bit lookup 59.1 → 45.2 ms, its power product 21.2 → 14.2 ms, the release 15.7 → 10.1 ms; listing `12685199`, a compile of about 3 min (not run through the VM alone; the listing with F71 is). The trip check of C6 compares two trips' accesses by its own forms and listed 19,340 pairs as not verified until it read the rule too (`Sysc_lin.frame_apart_terms`): 129 with it, 178 without the option; the listing is byte-identical either way. C4c has no Lean statement yet. |
| F69 | 2026-10-11, **the late placement moved a factory's workspace release to the end of its unit.** `late-items` moves every item that holds no ancillas of its own as late as the items after it allow, releases included. A release moved later frees nothing sooner and lets nothing start sooner; it keeps its ancillas live, and counted in the unit's peak, for longer. Gidney2025's adder cell (`gidneyInterior`) held its factory's workspace (24,336 qubits) to the cell's end, 490 µs, where the `|AutoCCZ>` is delivered after 150 µs. New option `prompt-releases` (P6, with `late-items`; off unless named): the late pass leaves a release where the list scheduler put it, after the last use of its ancillas (`Sysc_schedule.movable`, one arm; the flag is reset with the pass state). Test `compiler/test/prompt_releases.ml`: a `|T>` request with a 4-qubit workspace and 2,000 ns of other work; the workspace is released at 1,500 ns with the option and at 3,000 ns without, and no other operation moves. Reference round with the option off (formalrv-17, on the commit): the seven listings byte-identical (GidneyEkera2021 `2fedd750` and `87bea500`, accx `51d62380` in two passes and in one, the 1,055,000-qubit point `4d780dc3`, PaperMachine_q1M `03d32b06`, the CainXu2026 reproducer `af2c293f`), with the same simplex lines. On Gidney2025's current recipe with the option, three machines, each listing validated by the VM of record (`33982b32`) with peak 1,047,739 qubits (the current point: 1,055,525, so -7,786) and 1,131 decoders (1,167): for 1,056,000 qubits listing `ed479112`, 1,268,361,976,047,829 ns = 14.68 d (the current point: 1,269,245,457,103,649 ns, so -0.07%); for 1,048,000 qubits `c04e13c5`, 1,268,697,381,020,629 ns = 14.68 d; for 1,064,000 qubits `58e352b2`, 1,268,224,813,020,629 ns = 14.68 d. The peak falls and the time does not: the adder cells do not overlap on any of the three machines (period 489,619 ns). Without the option on 1,100,000 qubits they do (period 339,369 ns, one prime 56.47 s; not run on the VM). The compile-time check of overlapping loops (C6) reports 155 loops it does not verify where it reported 92, none not proved; the VM checks the allocation lifetimes on its own. The 1,048,000-qubit listing is the current point since 2026-10-12 (owner decision), `Counterfactual_q1048k_prompt_releases`. |
| F68 | 2026-10-11, **the round-block check (L2b) left 18 round calls of Gidney2025 unproved, so the logical-ancilla round helper kept its routes** (4.6% of the current point's run time). Two limits of the check, no compiler fault; both changes only add ways to prove a call, each a sound fact. (1) `powerProductRelease` lays its blocks out in k rows of P = 2^(k-1) - 1 slots of 254,432 ancillas, row j using 2^(k-(j+1)) - 1 of them, and requests k more blocks after the rows. That a row's block lies below the blocks after the rows needs `(k - j - 1)*(2^(k-1) - 1) >= 0`: the product of a loop's fact and of `2^e >= 1`. `Sysc_prove.ge0` forms the products of two facts only when it has at most 12 linear facts, and the context of these loops has more (a loop's fact is kept in the normal form before and after its subtractions are decided, and the three powers bring their own facts). New, behind `Sysc_prove.pow_products` (off unless L2b sets it; reset with a pass): a fact times `2^e - 1` for a power of two the goal reads, formed wherever a fact times an atom is. L2b sets it in its third tier, for a goal that reads a power of two, when the strong facts alone have failed. 14 calls. (2) In `tailAfterPrimes` each trip of the loop over the primes calls `powerProduct` twice and then requests the trip's blocks among the ancillas those calls used. For an operation of an earlier trip L2b has one argument when space does not separate them, that the operation is over before the later trip's request starts, and it compared the operation's end with a literal lower bound of the request's start (`in_sequence`). The unit's times all start with one symbolic term (the statements before the loop run a symbolic number of trips), so that bound was 0. New (`before_request`): the two times are also compared as printed, each plus its trip's periods, where the common term cancels; a loop with a declared step keeps the old rule only. 4 calls. Lean: `ProverFacts.fact_mul_fact` and `fact_mul_pow_pred` (the facts themselves; the first also covers the products of two facts `ge0` already formed). Tests: `compiler/test/pow_products.ml` (the layout's goals are proved with the flag and not without it; three false goals stay unproved; `reset` clears the flag) and `compiler/test/round_blocks_trips.ml` (a block that every trip requests again at the same addresses is proved held; it fails without the new goal; at a period inside which the trip before still holds the block it is not proved). Development switches: `SYSC_REPLAY_L2B=a,b` (the replay tool runs L2b on the named units) and `SYSC_DUMP_EARLY=path` (the first pass's listing, written before the early judgement, in the dump format). On Gidney2025's current recipe without `keep-routes`: one pass, 294 logical-ancilla calls and 183 data calls proved, none not proved, no round helper of the surface code routed. Compiled for 1,055,000 qubits the VM refuses the listing (reservation 1,055,525: the rounds no longer queue for routes and overlap more). For 1,056,000 qubits: listing `7e99a06d`, validated at 1,269,245,457,103,649 ns = 14.69 d (15.39 d before, -4.56%), peak 1,055,525 qubits (+1,311), 1,167 decoders. That is the current point, `Counterfactual_q1056k_ancilla_local` (owner decision 2026-10-11). formalrv-17's reference round on the change, against the listings of F67: byte-identical where `keep-routes` names the helper (GidneyEkera2021 in one pass `2fedd750`, the 1,055,000-qubit point `4d780dc3`, PaperMachine_q1M `03d32b06`) and for the CainXu2026 reproducer (`af2c293f`). Two references compiled without `keep-routes` move, both because the helper's calls are now proved. GidneyEkera2021 compiles in one pass where it took two (`2fedd750` to `87bea500`): 301 calls proved where 118 were (its `powerProductRelease` has the same rows), the helper's round spans 1,075 ns where it spanned 1,175, the program's run time falls by 2.44% with the same qubits, and the compile takes 152 s where it took 220. Gidney2025 accx (`50afffa5` to `51d62380`): 369 logical-ancilla calls proved where none was; it still takes two passes, for the data round helper of `mxDescending`, as before. Cost: the check now reads every call of that helper, where it stopped at the first one it could not prove. On accx it takes 37 s where it took 3 s, in each of the two passes (the compile 302 s where it took 235); on GidneyEkera2021's final listing 25 s where it took 1 s. Made cheaper the same day by the order of its attempts, the cheap and likely ones first (`6d7d9297`, formalrv-17; the six reference listings byte-identical, no simplex run cut): on accx 15.8 s a pass where the two passes took 42.8 s and 38.1 s, on GidneyEkera2021 without `keep-routes` 10.9 s where it took 21.9 s; the simplex runs fall by 43% in both. accx compiles in one pass when the data round helper is named, `keep-routes=surfaceRound__Surface`: the same listing `51d62380` in 133 s (the two passes take 247 s). |
| F67 | 2026-10-11 (soundness audit S15), **a packed guard started before the read of its selector ended**. P2 writes, before a guard, the classical read that decides it (`SEL -> pauli_frame_update`: one frame update's time, no qubit). The read writes no cell, so no access ordered the guard after it. With `pack-loops` a guard is one item of its segment, placed by its body's footprint: the body started when the selector's cells were decoded, with the read or before its end, and the late placement (always on) then moved the read to the end of its segment. An unpacked guard is a barrier and starts after its whole segment, read included. Census of the paper listings (formalrv-3d, `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md` section 8): the body started before the printed read ended at 93 of 106 guards on Gidney2025 and 139 of 140 on GE2021. The VM enters the selector's cells as reads at the body's start and does not look at the printed read, so each such guard was timed one frame update early. Fix in P6 (`Sysc_schedule`): `selector_reads` pairs a packed guard with its read (the nearest earlier read of the same bands that no guard between them took), and (1) the placement starts the guard no earlier than the read's end; (2) the late placement keeps the read at or before the guard's start less the read's duration; (3) the pitch search counts a guard of a later trip from its read. Without (3) a loop whose pitch is set by a guard's conflict with itself runs each trip's read inside the body of the trip before it: trips that overlap by one read, which C6's trip check then has to compare (with (1) and (2) alone, two `gQftMeasure` loops of Gidney2025 joined the unverified overlapping loops, 92 to 94). Reads of one selector do not wait for one another, so guards on one selector still run side by side. No pass state is added. Test `compiler/test/guard_after_read.ml`: three small programs under six option sets, each guard read from the compiled listing with its read beside it; it fails on the scheduler before the fix (the body at 5,800 ns, its read from 5,800 to 5,900 ns). On Gidney2025's current point (`38bf0667` to `4d780dc3`): 106 of 106 guards start at or after their read's end (5 before; largest shortfall 664,088 ns). Of the listing's 361,770 lines 2,504 differ: 2,478 start times, 14 loop periods and 12 spans, and nothing else. The compile report differs in C6's count of trip pairs (1,203,090 to 1,203,085) and in one printed time; the unverified overlapping loops stay at 92. One prime: 61,291,802,211 to 61,292,175,971 ns (+373,760 ns). The VM validates the new listing: 1,329,924,602,133,029 ns (+8.11 s per shot, +0.00061%, still 15.39 d), the same peak of 1,054,214 qubits and the same six service reservations; its block-time and qubit-time totals rise by 0.0006% and the record count of its classical-memory breakdown falls by 1. formalrv-17's reference round on the fix, with their own build: GidneyEkera2021 `ae737a0a` to `2fedd750` (the one-pass and the two-pass compile byte-identical to each other, as before): 1,465 of 35,070 lines, start times, periods and spans only, the program's run time +0.00175%, the report identical. Gidney2025 `217cbf1d` to `50afffa5` (accx) and `b66fb3b7` to `03d32b06` (PaperMachine_q1M): start times, periods and spans only; of the reports, C6's count of trip pairs and one printed time. The current point's listing reproduced byte for byte (`4d780dc3`). The CainXu2026 one-gadget lookup reproducer `4521677f` to `af2c293f`: three lines, the selector reads of three guards of `unaryQROMSegCoh__posStride_v1`, each 86,094,000 ns earlier; they were printed 86 ms after their guard's first start and are now one frame update (1,000 ns there) before it. No start of a body, period, span or report line of it changes: the late placement had moved those reads, and only they move back. The scheduler's time is unchanged within noise on all six. |
| F66 | 2026-10-11 (soundness audit S11), **an encoded block allocated in a copied loop body was printed without `patch`**. P5 tags a request `patch` when P2 recorded its group as an encoded block (`Sysc_expand.port_groups`, by unit and group name). `peel-first` and `presence-split` copy a loop body and rename the copy's groups (`<g>#peelN`, `<g>#splitN`, a group being defined once per unit); the new names were not looked up, so the copy's block was a plain `request_ancilla`. The VM charges a `patch` request its maintenance load while it is live and did not charge these; P6 batches a plain request above the batch limit; the round-block check has no held block for the helper's calls on it. Found on Gidney2025's current point: 10 of the 100 requests of 625-qubit blocks, all in `gidneyCompare` (the peeled first trip and the second range of a split loop). Fix: the flag reads the group's origin (`Sysc_ir.group_origin`: the name up to the first `#`; a name P2 invents holds none). Test `compiler/test/copied_patch.ml` (fails without the fix). On that point the listing changes in those 20 lines only (10 requests and their releases gain `patch`; `e6f8a2ca` to `38bf0667`), every time and the compile report are unchanged. The VM validates the new listing with the same runtime, peak qubits and service reservations; only its block-time totals move (`block_ns`, `block_rounds`: +0.0012%). The round-block check then lists 18 unproved calls of the logical-ancilla round helper instead of 46 (the 28 of `gidneyCompare` are proved). formalrv-17's reference round on the fix: GidneyEkera2021 byte-identical (it has no such copy); the Gidney2025 references `6528f8b3` and `09d6efea` change in the same 20 lines and nothing else (`217cbf1d`, `b66fb3b7`), their reports identical. |
| F65 | 2026-10-07, **L2 refused a correct listing: a census sum was compared as one atom** (test `stream_z`, failing since at least 10-05 a78b1667; the commit that added the test does not build alone, so no green state was found). `cx` decoded:syndrome: the listing has Σ_{i<n} (p_i·8 + 8)·3, the .qec demands (Σ p_i)·8·3 + n·8·3, equal over the naturals. After the presences are decided, `presence_sums` kept a sum whose body is not a single presence count as one atom, and the prover's polynomial split leaves a body with a negative monomial (a presence `1 - (1 - y)`) unsplit in a context. Fix in L2 only (`sysc_listing.ml` presence_sums): the sum is split over `+` and binder-free factors before the counts, both exact over the naturals. The prover's `poly` is unchanged, because P2, `decide-presences` and P6 also call it and a change there could change a paper listing. Fail-closed; no listing changes. |
| F64 | 2026-10-07, **C5 (report-only) could not prove the allocations of the dyadic level loops and of the IQFT trips separated; all prover gaps, no overlap.** M6 left 43 C5 items open. The nine in qclaP/G/CRounds(Inv) were not new (the 10-05 canonical compile had them): the level gadgets declare an exact width `n/2^s - 1`, and separating the trips of their callers needs `n/2^s <= n/2` for s >= 1, `n/2^k <= n` and `(n/2^k + 1)/2 <= (n + 1)/2`, while a quotient by a non-literal divisor was an atom the prover knew nothing of. `Sysc_prove.order_facts` adds, for the quotients and prefix maxima a goal reads: x/d <= x and d*(x/d) <= x; x/d1 <= x/d2 where d1 >= d2 >= 1; monotone numerators; tablemax(t, b1) <= tablemax(t, b2) where b1 <= b2 (Lean `ProverFacts.quot_le_self`, `quot_mul_le`, `quot_anti`, `floor_mono`, `tableMaximum_mono`). The goal, the context and the facts are read through one naming of the quotients (`quotient_abstract`; 0/d is 0): an atom's key depends on the context its operand is normalized in, so facts read elsewhere did not meet the goal. C5's last attempt tries them on three readings of the context and, for the strong facts, on the facts over the goal's atoms only (`Sysc_prove.restrict`), the products being capped at 24 linear facts. Replay of M6's C5 dump: 43 -> 32 open, 31 -> 46 s; the two cxIQFT items close too. **Open:** the 32 in cxIQFTRead need t[3] <= tablemax(t, k + 3) under the inner loop's presence k >= 1 for two tables at once; an entry fact proved that way made C5 run past 15 min, so it was withdrawn. A search at the paper point (SYSC_C5_SEARCH) finds no violation of any of the 32 in 20-365 admitted valuations each. C5 changes no listing. Test `compiler/test/order_facts.ml` (13 checks: each true goal proved, and only with the facts; each false neighbour unproved) |
| F63 | 2026-10-07, **the `over` lowering made spans depend on a range's placement; CainXu's M5 was refused after P6 by the scope check** (`scope: mulAccConst/span: unbound parameter qecParam11`; nothing wrong accepted). The block count was `PHI - PLO` folded; with PLO = (rv_database + qecParam8)/1480 and PHI = PLO + (n - 1)/1480 + 2, the fold kept both quotient copies (on the small LPProc test it cancelled them), so the count, the block loop and every span above it read the base, a gadget formal. The count is now PHI's summands less the one equal to PLO (`Sysc_expand.range_width`), base-free by R1's printed shape, in P2 and in L2's demand. Verified on M5's input (`SYSC_P6_ONLY=mulAccConst`): the old build's span names `qecParam11` 8 times and `rv_database` 8 times, the new one neither. **Open:** how a callee's formal (`qecParam11` is a formal of `ctrlAddConst`, to which `mulAccConst` passes `qecParam15`) survived into the caller's span is not found: P6 reads callee spans only through `callee_span`, which substitutes simultaneously, and no pass inlines bodies. The scope check refuses such a span, and R1's parameter names are unique per gadget, so a silent wrong span would need a name clash; still to be explained. Narrowed on 2026-10-07 with the old build's scheduled body of `mulAccConst`: the call passes `qecParam15` correctly and the loop's printed period is base-free (its bound cancels the two copies); only the loop's total, count times the trip span, names `qecParam11`, so the trip span P6 obtained for the call of `ctrlAddConst` was not substituted while the period derived from it hid that. Next step when needed: print `callee_span`'s formals and result for that call | **Closed 2026-10-07 (formalrv-89, instrumented pre-fix build on M5's input, M6's machine):** `callee_span` substitutes correctly (the substituted span names `qecParam15`, not `qecParam11`); `Sysc_lin.normalize` (in `clean`) brings `qecParam11` back. It rebuilds each polynomial atom from `atom_expr`, the first expression registered under the atom's key, and the key is printed from the normal forms of the atom's operands. Here the atom is a truncated subtraction in which `(rv_database + qecParamX)/1480` is added and subtracted again (`X + Y + 2 -. X` is exact), so its key, `((2 + ((bits -. 1) / 1480) -. 109) -. (...))`, names no `qecParam` at all. The callee's copy (registered first, while `ctrlAddConst` was scheduled) and the caller's substituted copy share it, and the caller gets the callee's text. **Not a value defect:** keys are canonical for value (equal keys, equal naturals at every valuation), and the representative's value does not depend on the names that cancel inside it. So the rebuilt span has the right value even if a caller reuses such a name; the only visible effect is an out-of-scope name, which the scope check refuses (fail-closed, as with M5). Optional hardening, not applied: prefer a representative whose variables occur in the expression being normalized. It would change listing text wherever an in-scope cancelling representative is chosen today, so it needs paper compiles.
| F62 | 2026-10-07, **the compile-time cost of CainXu's fused lookup found** (F56's two parts took `unaryQROMSegCoh`'s P6 only from 11,561 s to 8,794 s). A per-loop profile line (SYSC_PROFILE: items, span, pitch, distances examined, suspect pairs) showed six loops (the member loop of fan-ladder calls and a 2-item loop) of one item and ONE distance taking about 1,450 s each. For a packed call with port windows, `pipeline need` sent every pair of the two items' accesses through the overlap prover before asking whether the pair's window could raise the bound; a fan helper has thousands of accesses. The cheap window bound is now tested first, the prover only for a pair that could raise the bound, and the scan stops when the bound reaches x's end less y's start, the most any pair can give: the same maximum. GE2021 unchanged (md5 2c7f56a5), its P6 411 s to 266 s; corpus with the GE2021 options and the LP fan listings unchanged. CainXu (installed fused .qec, M4's options): `unaryQROMSegCoh` `pipeline need` 8,794 s to 2.6 s, its scheduled arm 8,921 s to 143 s |
| F61 | 2026-10-06, **a third L1 false refusal of the fan callers' rule, after a 6-hour CainXu compile, and a gap in my replay that had hidden it** (formalrv-54's M4 at c6679d06: `program: the workspace ancilla[...] of a call of fanLadderZ is not requested before it`). In the program body the workspace request and the call's `cw` are the same natural written in different non-linear forms (`2*2^(wExp + wMul) - 1` against `2^(wExp + wMul + 1) - 1`, `pieceLen - 2` against `pieceLen - 1 - 1`, `ehL + nA - 1` against `ehL + nA - 1 - nA*(0/nA)`, factor orders), about 2,700 characters each; the linear forms differ and the polynomial prover does not decide them. The rendered listing prints both identically. The bases are now also compared by the printer's value-preserving normal form (`Sys_ast.fold_pr`). The replay gap: `SYSC_REPLAY_L1='*'` ran the callers' rule on every gadget but not on the program (it ran only when no selection was given), so my F54/F55 verification "L1 passes on all 83 units of the M3 dump" did not cover the program unit; the replay now checks the program whenever it is selected. On the M4 dump: L1 passes on all 83 units, program included. LP fan listings byte-identical, 51 of 51 fan mutants refused, corpus unchanged |
| F60 | 2026-10-06, **C2's fragment simulator computed a parity over several bands as an XOR** (found while preparing `product-ladders`; no emitted fragment has such a parity today, so no listing was affected). `Sysc_templates.simulate` XORed every bit of every band of a record parity, while the operation's meaning is the XOR over terms of the AND of the bands' parities; the AND of measured outcomes is not affine, so it now refuses a parity over more than one band. In the same change the simulator gains what S1 phase 2a needs: a source record cell reads a value of the instance (any value, fixed per instance mode, as a source table's), and an operation under a guard runs only when the guard's records are 1; a guard on a measured record is refused (the simulation does not branch). The family-merge instantiation passes guards through. Test `compiler/test/guarded_parity.ml` (6 checks). Corpus and the shared-block and fan-out probes unchanged |
| F59 | 2026-10-06, **the live peak of a pipelined loop counted one trip's private ancillas** (lead from formalrv-92's derive-contracts review: `synthRotpZZ` printed 21 qubits below its item `synthItemZZ6`, a 21-qubit cat block held 1,725 ns in a loop pipelined at 900 ns, so two trips in flight). The adaptive-pitch branch already noted `overlap x` one trip's live peak; the ordinary pipelined branch noted only what the body's segment recorded, one trip. That recorded peak is what `private_bound` gives a caller for packing room and what F58's budget check reads, so a call of such a unit could be packed into too little room (C6's superposition check of the loop itself was right). Fixed: the ordinary branch notes `ceil(S/P)` times one trip's live peak, as the VM charges. GE2021 with its full option list is unchanged (md5 2c7f56a5); corpus byte-identical with the GE2021 options |
| F58 | 2026-10-06, **a false refusal introduced by F50's second part (1816cd96), found by formalrv-33 after a two-hour compile**: `a call of gApproxModexp holding 3937356221 ancillas exceeds the live-qubit budget 429455`, where the VM measures about 259,000 live ancillas for the whole program. The check compared an unpacked call's `private_bound` with the caller's budget, and that bound falls back to the width of the ancilla addresses a callee opens when its live peak is not a number. Addresses are single-assignment names; their width is not a count of qubits held at once, and it also enters the caller's own recorded peak. Fixed: each unit records whether its live peak is exact (no call behind it used the address-width fallback, no self call), and only an exact peak may refuse a call. A call whose peak is not exact is not compared, as before F50; the VM's peak decides there, which the report line already says. Cost of the defect: three Gidney2025 compiles of about two hours each, and the CainXu M4 compile started at a9865274 carries the same check. Lesson recorded: a new always-on refusal in P6 needs one paper-scale compile before it is announced, like any other always-on change. Also in this commit: C2's family simulation evaluates literal indices directly (the small shared-block test 15.2 s to 10.1 s, same 31 instances) and prints its time per family under SYSC_PROFILE |
| F57 | 2026-10-06, **C6 capacity accepted a multi-family listing that the VM refuses on a service** (found by formalrv-33's installed VM on the fused cold Gidney2025 probe: `classical_data_bandwidth: reservation 943298 exceeds limit 922272`, the only refusal; the service side of F42 and F50). `reserve-maintenance` refused multi-family files and phased codes, so nothing held back the load of background maintenance there. It now reserves, for every maintained code, its data blocks at the point (a literal family count needs no point) times the load of one block, which is the sum of the loads of that code's round helpers, one per phase, each compiled alone. On the cold layout the reserve is `Surface` 511 blocks x 1,248 bits/us and `YokedSurface2D_d11_w16` 7 blocks x 32,046 (32,016 inner + 30 outer): 862,050 bits/us, the VM's own figure for the maintenance contracts. GE2021 with the option compiles to the same listing as before (md5 2c7f56a5, formalrv-39's reference). With the reserve the cold program's own classical peak must fit in 60,222 bits/us where it used 81,248: the schedule on that machine will be longer, or refused. Also added: with `--point` the report prints the program's end at the given values, for comparison with a VM's runtime bound |
| F56 | 2026-10-06, **compile time of a fused family loop: one unit took 3.2 hours in P6** (formalrv-3e's CainXu M3 profile: `unaryQROMSegCoh` 11,572 s with `fuse-fanout`, 260 s without; `pipeline need` 11,420 s of it; no effect on any listing). To find a loop's period the pipeliner asked, for each trip distance d up to 64, whether each pair of the body's items can meet, under a fact context of its own per distance, so nothing was shared between distances. It now decides once, at a symbolic distance 1 + e, which pairs can meet at any distance (the pass that already answered `all_free`, no longer stopped at the first conflict), and at a literal distance examines only those pairs. A pair proved apart at every distance is apart at each. A pair the prover clears at the symbolic distance but could not clear at a literal one would now give a shorter period, which is sound; none occurs on the corpus (byte-identical with the GE2021 option list, with and without the 2026-10-05 options) or on GE2021 itself (md5 c43296e0, the installed listing, in a 907 s compile). The effect on the CainXu unit: none (M4: `pipeline need` 11,561 s, as before); the real cost was reading every item's accesses at each distance, not the pair tests. Second change: a distance at which no suspect pair overlaps in time returns at once, and otherwise each item's accesses are read lazily, only for the items of suspect pairs. GE2021 unchanged (md5 2c7f56a5), its P6 523.8 s to 411.5 s; the CainXu unit is measured separately |
| F55 | 2026-10-06, **two more gaps on the same CainXu dump, found by replaying the whole listing** (formalrv-3e's M3; neither a wrong acceptance). (a) L1's callers' rule refused a second unit, `unaryQROMSegCoh`: its workspace request writes the base with `2*2^(d - 1)` and the call with `2^(d - 1 + 1)`, equal naturals with different linear forms. The comparison of bases now falls back to the polynomial prover (`Sysc_prove.equal`). L1 on every unit of the dump then passes (7,644 round-helper checks, 13,320 representative alternatives). (b) C6 trips listed 4,753 trip orders as unverified (0 before `fan-ladders`): a round loop whose trips overlap in time, trip s holding cells `2*s + 97008` and every trip's fan call the fixed workspace `[97055, 97311)`. They meet only from s = 24 on, and the loop has 24 trips; the test for "some trip index w with A < D*w < B" had no upper limit on w. It now takes w <= hi - 1 - d when the loop's bound is a literal. On the dump: 227,645 pairs compared, 0 not proved, 0 unverified. Control: with every literal period halved (`SYSC_TRIPS_MUTATE`) the GE2021 dump still gives 4,356 conflicts and 5,273 unverified |
| F54 | 2026-10-06, **L1 refused the full CainXu listing after an 8-hour compile, on a correct workspace request** (found by formalrv-3e's M3: `qclaPLevel: request_ancilla count=256 names a cell of a fan workspace`; a false refusal of the `fan-ladders` callers' rule, every earlier checker having passed, C2's own callers' rule included). The rule recognised a workspace's request by comparing its base address with the call's `cw` argument as syntax trees. In `qclaPLevel` the two are the same address written with different association, so the request was read as a foreign operation naming the workspace. Bases are now compared by their linear forms, with one representative per workspace. Verified on the refused dump with a replay built at the dump's commit: the original tool reproduces the refusal, the fixed one accepts the unit; the LP fan listing is byte-identical and 51 of 51 fan mutants are refused. Also from that run, the compile time of the real program: `unaryQROMSegCoh` took 11,572 s in P6 with `fuse-fanout` (260 s without), C2's family simulation 3,600 s |
| F53 | 2026-10-06, **`parallel-decode` did nothing in a multi-family file** (a deliberate limit, `e.families = None`; it cost time, not correctness; found on the first accepted compile of formalrv-33's fused cold Gidney2025 program). A syndrome band was cut into one decode job per block only in a single-code file, because a band may mix codes with different check counts. So the 33-parent band of a fused lookup entry was one job with an 825,000 ns input phase, and the entry lasted 1,249,749 ns (7,839,968 unfused) where its merges need about a third of that. `Sysc_expand.expand_extract_multi` now records a band whose parents, fixed and member, all have the same checks per round, and the decode of such a band is cut per block; a mixed band stays one job. L3's tiling check (every decode band exactly tiled by its writes) covers a wrong cut. On the two-family fixture the cut is emitted, the listing is accepted and the installed VM admits it; in the fused `lookupPP` the two-parent band becomes two jobs and the family band `for rv_dec < W + 1 every 24 ns`. Single-family output is byte-identical. The entry time of `gLoop1` with the cut is not measured yet (it needs that unit's two-hour schedule); expected about 0.45 ms. Seen on the same run and open: in `lookupPP` the member ladders run one after another (`for rv_fan < W every 1350 ns`, no cat), because its members `Hot2[rv_database + 3*j + posBase - 1376]` are not proved distinct; and in `gLoop1` the members' parent rounds are pitched 131 ns apart (5,236 ns per merged round) |
| F52 | 2026-10-05, **C2 did not simulate a family merge as emitted in a multi-family file** (a stated limit, listed as an obligation per merge; it became material with formalrv-33's fused cold Gidney2025 program, whose four fan-out merges were certified at one member only). The simulation read every row from the file's one code and placed member i at `patch * n`. It now takes each factor's own code and the members' family address (the certified member's block address less its index times n), and compares blocks by family and index. On the fused cold program: 21 instances at sizes 1 to 3 and every mask pattern measure the declared product; 2 obligations remained, the two merges of literal size (32 members in `gLoop1`, 22 in `gLoop3Step`; the cold layout specializes D = 32 and ell = 21, and formalrv-33 showed the layout does not resolve with them symbolic): a literal family has no instance of size 1 to 3 and its cat is written out for its size. Such a family is now simulated at its own size, at the all-zero mask, the all-ones mask and two sampled masks: 8 more instances pass (29 in all, 0 obligations, 30 s). Four masks of 2^32 are a sample, not a proof: the general claim still rests on the certificate at one member and `Ladder.ctrl_list_prod`. Single-family output is unchanged (the probe listing is byte-identical; 31 instances on the shared-block test) |
| F51 | 2026-10-05, **the layout admission refused every fused fan-out merge in a multi-family file** (found on the first such program, formalrv-33's fused cold Gidney2025 `.qec`: `QEC layout: block index 3*qecSpecial60 is not within family Hot2`; a false refusal). `Qec_families` proves each factor's block index inside its family from the enclosing loops' ranges, and a family factor `PROD j from lo to hi if mask . X[F[g(j)]]` reads its own binder j, which was not among them. The binder now enters with its range [lo, hi) for that factor only |
| F50 | 2026-10-05, **C6 qubits accepted a machine too small for the listing under background maintenance** (found by formalrv-33's VM on the cold Gidney2025 listing: `peak qubits upper bound: reservation 1081145 exceeds limit 1000000`, where the compile printed "data register 536207 plus the live ancillas within the machine's 1000000 qubits"). An accepted listing that the machine cannot hold: the first finding of this kind since F31. The program's live-ancilla budget was the machine's qubits less the data register only. Under background maintenance every data block also holds its code's check qubits for the whole program (the VM charges them: 511 x 624 + 7 x 30,782 = 534,338 there), in a single-code file as much as in a multi-family one. Fixed, always on: the budget is the machine's qubits less the data register and less the measure qubits of every data family's blocks, and a file whose data and measure qubits alone exceed the machine is refused before anything is scheduled, with the three numbers named. Effect: the cold Gidney2025 layout on `paper.machine` is refused (536,207 + 534,338 = 1,070,545 > 1,000,000), which is the correct verdict and a result for that audit. GE2021 at its point holds 9,493 blocks x (729 + 728) = 13,831,301 of 22,325,184 qubits, so it still fits, with 8.49 M qubits left for ancillas instead of 15.40 M (the VM's peak for the installed listing is 16,096,437, about 2.27 M above the maintained register): its listing is recompiled to confirm that the schedule does not move. On the corpus in forced background mode 25 of 46 accepted cases are now refused; the installed VM refuses the four I ran on the same count; default-mode output is byte-identical. An unpacked (barrier) call is now compared too: the callee's private-ancilla bound, when it is a number, must fit the caller's live budget like a request (10 more forced-background corpus cases refused; the VM refuses them on qubits or on a tighter service). A program contract below the data and measure qubits is refused by name. **Still open:** a call whose held ancillas are symbolic in its arguments is not compared (`CallProjection_nested` in background mode: compiler accepts, VM reservation 11 against 9; five such corpus cases). The report line says that the VM's peak decides there |
| F49 | 2026-10-05, **a fused fan-out merge with few rounds was refused at C4, and its cat loops were listed as unverified** (found by compiling formalrv-33's probe `fanrow.fan.qec`, a d = 3 family merge with a table-bit mask, before any paper used one; false refusal and a checker gap, no wrong listing). (a) With `cat-checks` the cat of a family is hoisted into one group of width r*m, round s at offset s*m. `unroll-small` writes the three rounds out, so the offset is a literal multiple of m, and C4's blocked rule only knew a loop index times the block width. C4 now also proves an index c*W + t of a group of width S*W for literals c < S when t < W is proved. (b) The cat's doubling layer runs `CNOT k[i] -> k[i + 2^l]` for i < min(2^l, m - 2^l) with the trips declared independent by P2; C6 trips could not prove target i + 2^l of one trip apart from control i + d of another, for lack of the fact that a bound written `a - x` is at most a. With that fact (sound for every truncated subtraction) all 9 lines are proved. The probe then compiles with the Gidney2025 option list and background maintenance: C2 families 8 instances at every mask pattern, members proved distinct and run together (pitch 1 to 2 ns), one decode job per member, 0 unverified trip orders, 144 of 144 generic mutants refused. The `--family` mutation mode now also covers a member loop with inline ladders (one member more; the mask dropped): 13 mutants on the probe, all refused. With K6 off, the 6 that alter the member ladders are accepted: the listing checkers L1 and L2 do not re-derive a family's ladders, so a merge's measured product rests on C2 (on the IR) and on K4 to K6 keeping the operations, as for fixed merges |
| F48 | 2026-10-05, **C6 trips listed 1,477 trip orders of the cold Gidney2025 listing as unverified that are provable** (reported by formalrv-33; listed items, not refusals, and no wrong listing was accepted). Two causes. (a) `Sysc_lin` named an opaque atom by its printed expression, so `1280 - 6*x` and `1280 - x*6`, the same natural written by two passes, were two atoms and two cell keys; 663 lines of `gLoop1` and `tailAfterPrimes` compared ancilla cells of one key as if unrelated. Atoms are now named from the expression with the operands of every sum and product in one fixed order (`Sysc_lin.atom_name`); equal names still denote equal naturals. (b) The block rule of the trip check (cells `g*I + [lo, hi)` are apart when the block indices differ, the unit's quantified `requires` instantiated at trips v and v + d) required `0 <= lo` and `hi <= g`. In `cxCascade` the offset is negative after the exact subtraction `rv_database + tBase - 1376`, and a block starts at 276832, not at a multiple of 625. The rule now cuts blocks at a shift s (0, or either range's own start modulo g): `lo = s + g*q + r` with `r + (hi - lo) <= g` lies in block I + q; any shift is sound, and the rule holds when some shift proves the indices distinct. All 700 control-against-target lines of `cxCascade` are then proved from `forall i < n, j < n . cBase + cStride*i <> tBase + tStride*j`. Left listed on that dump: 114 lines of `gLoop1` and `tailAfterPrimes`, a hot cell `data[625*z + 336856]` against a cold block `data[60000 + 30976*((z + 6*q)/194) + [0, 30503))`; apart only if the quotient is at most 6, a bound the trip check does not derive |
| F47 | 2026-10-05, **the replay tool reported 9 declared-step loops of the CainXu listing as not proved serial** (reported by formalrv-3e on the M2b dump; a tool defect, not a compiler one). In the compile C6 spans runs before C6 trips and records each declared-step loop whose step covers its trip (`serial_fits`); `SYSC_REPLAY_TRIPS=1` ran trips alone, with the record empty. The replay now runs the span check of the same units first and takes a unit list (`SYSC_REPLAY_TRIPS=a,b`). On that dump the nine loops (six `dyadic-clocks` level loops, three older trip clocks) are proved: 3,349 pairs compared, 0 unverified |
| F46 | 2026-10-05, **L2 refused a correct listing after `presence-split`** (found by formalrv-3e's CainXu compile, unit `relocUmaChainRev`; a false refusal). The pass cuts a loop at its presence breakpoint, so the listing counts a call `n - 1 + (n - (n - 1))` times while the `.qec` demand still sums the indicator. L2's normalization now knows the counting identities, for c free of the binder and truncated subtractions throughout: `sum_{v<n} [a - (v + k) >= 1] c = (n - (n - (a - k))) c` (Lean `ProverFacts.presence_count`) and its complement `sum_{v<n} [a - (v + k) = 0] c = (n - (a - k)) c`. Verified on the refused dump: the entry equals the demand. The Lean lemma for the complement is not written yet |
| F45 | 2026-10-05, **two defects that stopped CainXu compiles with `fan-ladders` and with the fused `.qec`** (found by formalrv-3e's milestone compiles; no wrong listing accepted). (a) C2's family check refused the fused program with "natural index multiplication overflow": an instance chosen at a straddle value of an exponent variable cannot be evaluated. An instance that cannot be evaluated is now skipped and counted, straddle values are taken only for variables under a literal divisor, and the check refuses if none of the chosen instances can be evaluated (the fused program: 59 instances simulated). (b) Three checkers were quadratic or worse on a fan helper's dispatch: C2 read every gate of every arm twice through the prover (1,148 s to 1 s on the LP24 helper), K6 computed the extent of a control statement that stands alone in its scope (P6 with K6 1,937 s to 170 s), and L1 rebuilt the check qubit's key and searched the routes linearly for every gate (1,308 s to 31 s). The LP24 test with `fan-ladders` compiles in 1,091 s and without in 281 s; listings are byte-identical before and after on the LP tests and the corpus, and every control (fan, family, clock, generic mutants) is refused as before |
| F44 | 2026-10-05, **`spec maintenance { decoders: 1 }` was a constant no checker verifies**, found by formalrv-39's contract mutants (lowering it to 0 was admitted). In background mode the decode of an idle block's syndrome is not an operation of any unit, so nothing derived the 1, and it holds only under an unstated batching policy. User decision (2026-10-05): derive the count and the batch, print them, and have the VM check them. With the option `derive-decoders` (off by default until the VM reads the new field) P3 prints `decoders: k total, decode_batch_rounds: r total`: a block's stream is `checks` bits per round; a batch of r rounds is one job lasting what a decode of r·checks bits lasts in the VM's own model (`decode_kind`: the decoder latency, plus an input phase only when the bits do not fit it); k decoders keep up when job(r) ≤ k·r·round; k is the least count some r reaches and r the least such batch, with r at most `decoder_window_rounds` when the machine declares one. `reserve-maintenance` reserves k decoders per block. At the GE2021 paper machine (728 checks, decoder 10,000 ns, 728 bits/us): round 9,425 ns gives k = 1, r = 2; round 1,175 ns (GE2021's option set) gives k = 1, r = 9. The VM's check of the inequality from the printed numbers is formalrv-33's; until it is installed the default listing keeps the constant, which the generated specs label as a model input |
| F43 | 2026-10-05, **a regression of S1 phase 1 (d376c112), found by formalrv-39 before it reached an installed listing**: GE2021 compiled at 59a9d700 with its 16 installed options and identical inputs gave 884.17 d instead of 16.304 d (md5 c2d4405e against c43296e0), every checker accepting. S1 phase 1 lets a family's members run together only when `members_injective` proves them distinct blocks, and the proof was linear only. GE2021's lookup targets `posBase + posStride*(u % segLen) + segStride*(u / segLen)`, u = W − (j + 1), read the binder through `%` and `/`, so `unaryQROMSegCoh`'s members ran one after another: sound, and 54 times slower. The claim "GE2021 unchanged" in d376c112 came from a scan and from corpus identity; the corpus has no such family, and no full compile was run. Fix: `members_injective` also discharges the distinctness from the unit's carried precondition, a clause `∀ m < B . ∀ n < B . m ≠ n → g(m) ≠ g(n)`, when the patch is R + g(u) with R free of the binder and u an injective argument that stays below B on the family's range (two side conditions proved by `Sysc_prove` under the range and the unit's facts). Traced on GE2021 (`SYSC_FAMILY_TRACE=1`): cPrepMasked distinct (linear), unaryQROMSegCoh distinct (by the unit's requires). The shared-block test still runs serially with an unchanged listing, and the injective test path is byte-identical. The GE2021 md5 itself is to be confirmed by a full compile (formalrv-39's queue; no memory here). Rule adopted: a statement that a paper listing is unchanged needs that paper's compile, not a scan |
| F42 | 2026-10-05, **P6 packed loops against a capacity the VM does not grant** (a gap of P6 against the VM, not a wrong accepted listing), found by formalrv-39 from a VM refusal at a GE2021 sweep point (`GADGET_PROFILE_NOT_ADMITTED`, cxCascade, classical 21,094,860 > 20,730,528). In background-maintenance mode the VM charges every maintained block its `spec maintenance` load: the data register over the whole program, and a `patch` request while it is live. P6 chose a loop's pitch from capacity / trip peak with (1) a trip peak that left out the load of the trip's own patch (70,052 instead of 71,508 bits/us) and (2) the whole machine as the capacity, nothing reserved for the data register (13.8 M of 20.7 M bits/us at that point). The load at every instant was within capacity (73 %); the VM's sound loop rule, trips in flight × one trip's peak, was over. With the option `reserve-maintenance` (off by default): the load of one block is taken from its round helper compiled alone before P6 (the numbers P3 prints in `spec maintenance`); `capacity_of` leaves out the data register's load at the parameter point (`--point` required; a register whose load alone exceeds a capacity is refused); `superposed` adds each patch's load from its request to its release. Limits: single-code files without phases. Evidence so far: with the option off the corpus is byte-identical in background mode (46 listings; 20 refused identically); on `GE2021Masked/cPrepMasked` at the GE2021 paper machine the option changes nothing (no loop at the limit) and the reserved load equals the printed contract. The refused sweep point itself is to be re-run by formalrv-39 |
| F41 | 2026-10-05, **a minimum charged as a maximum** (an over-count of ours), reported by formalrv-33 from the installed Gidney2025 listing. `gLoop1` calls `cxCascade(if w1 < m − j·w1 then w1 else m − j·w1, …)`. The `.qec` writes that minimum as `P·w1 + (1 − P)·(m − j·w1)`, P = [m − j·w1 − w1 ≥ 1]. P6's span bound (`exclusive_max`) charged such a pair its larger arm, x + (y − x): right for a choice, wrong here, where P holds exactly when the other arm is the larger. Each trip was charged a cascade of m − j·w1 qubits instead of at most w1: up to 1.78 s of idle before `powerProduct` and 2·1395174·(m − w1) ns in the period, at each of the 214 trips of each prime. With the option `min-arms` (off by default, so installed listings stay byte-identical until recompiled), a pair whose presence argument is proved equal to "the complement's value minus its own" is a minimum and is charged the presence's own arm. Test (the same shape, surface code): the period goes from 7402000·w1 + 7402000·(m − w1) + 7402000 to 7402000·w1 + 7402000; every checker accepts both; C6 spans re-proves the tighter span by its own minimum rule; the OCaml VM validates both, 133.2 ms and 66.6 ms at the witness. The Gidney2025 and GE2021 listings need a recompile with the option to get the benefit |
| F40 | 2026-10-05, **L2 judged a unit without its carried preconditions**, reported by formalrv-0e: the cold-storage Gidney2025 compile was refused at L2 on four entries of `gidneyCompare`. The demand's presences compare placed block indices, `rv_database + 3n + 2 - 1376` against `rv_database + 3(n - 1) + 2 - 1376`. They are truncated subtractions that only the carried `1376 <= rv_database + c` and `2 <= n` make exact. C2, C6 and the later passes judge a unit under these facts (every call establishes them); L2 did not. Now L2 compares each entry under the unit's facts, after deciding the presences they decide (`Sysc_opt.decide_presences`, also inside sums) and rewriting a sum over its binder's own presence, Σ_{v<n} (1 - (1 - v))·c = (n - 1)·c. On that dump `gidneyCompare` has 13 entries equal, 2 above the demand, 0 not proved. All four were false alarms: the listing equals the demand term for term. The partial replay also did not set the file's codes, so a multi-code listing showed 0 rounds there (replay tool only; fixed) |
| F39 | 2026-10-05, **C6 trips missed definite conflicts in two cases**, found by the S1 controls (a family merge's rounds loop with its period cut to 1 ns was only listed as unverified). (1) A loop with one address C6 cannot read (an index through `/`, `%` or a product) was not compared at all. Now that access is opaque, the loop is still listed as not compared unless its trips are sequential, and its other accesses are compared for definite conflicts. (2) A loop of symbolic period or times (the any-distance branch) only ever listed pairs. Now the same exact, index-free cell in trips v and v + 1, with a literal positive overlap, in a loop of at least two trips, is a definite conflict. Tried and withdrawn: exact "must" cells for calls (the cells a callee touches on every run). They made the Gidney2025 replay more than 13 times slower (over 1,500 s against 110 s) and did not turn the member-loop overlap into a refusal, because its trip count is symbolic. The listings are unchanged |
| F38 | 2026-10-05, **C6's sequential test charged an empty loop a trip**. A nested loop's latest end was taken at its last trip, `(hi - lo - 1)` periods in. At `hi = lo` that is a truncated subtraction worth 0, and the loop's body still counted once. The shared-block family's rounds loop (members `for v < n`) was serial but listed as unverified, because at n = 0 the phantom member's end passed the next round's start. Each start and end now carries the facts under which it exists (each enclosing loop runs: hi ≥ lo + 1) and is compared under them. That is sound, because an empty loop has no times. The listing is unchanged |
| F37 | 2026-10-04, **L3 could neither match nor afford CainXu's QCLA levels**. Their merges take 2 or 3 patches as a qubit pair straddles a block (`(x + 1)/1480 - x/1480`): the third patch's rounds sit in a `1 - (1 - X)`-trip loop and are decoded by an `X + 2`-trip loop. L3 left each such unit's decodes and syndrome writes unmatched and handed them to every caller, where they grew with each call and loop: the final CainXu compile ran out of memory in L3 after 16 h, and would otherwise have refused at the top. Now a body left unmatched is matched again in every 0/1 assignment of its indicators (fixed in the body, grouped by value, at most 4 groups), with loops of at most 4 literal trips written out, each trip shifted by its offset; it is closed only when every case closes, and its cases' open orders are kept. A unit still unmatched is refused and not propagated. CainXu (final2 dump): L3 over 83 units plus the program in 657 s, 1,974 bands tiled, 0 open. Controls: a decode shifted by one bit in an indicator loop is refused (4 sites); GE2021, Gidney2025 and the listing mutants unchanged |
| F36 | 2026-10-04, **a gap in the cross-trip check itself (F32)**: accesses were grouped by their index-free symbolic terms, and two groups were never compared, so `data[729*tBase + ...]` and `data[729*cBase + ...]` of overlapping trips were taken as apart without proof. Pairs are now formed per space; a pair with different terms is apart when the linear prover shows one range above the other at both ends of the distance range (d = 1, and d = dmax where trip v + dmax exists, d = hi - 1 - v where it does not), under the unit's carried `requires`, its P6 frame facts (re-derived under the loop's range), the loop's range and v <= hi - 2; or when both lie in aligned blocks whose indices differ by the unit's quantified clauses instantiated at v and v + d. A pair with the same literal cells at a distance the loop's literal bounds reach, on accesses that run exactly there, is a **conflict and refuses**; any other pair the prover cannot separate is listed as `C6 trips unverified` (an open obligation, like C5's), never skipped. Installed listings (GE2021 against its regenerated `.qec`, f5e28e89; Gidney2025 against 0e's corrected `.qec`, e976e7ad, recompiled byte-identical to the installed listing): GE2021 1,008,193 pairs, **0 conflicts**, 2,489 unverified (geCopyFoldedWindow 1,390, unaryQROMSegCoh 782, gIdealIQFTRead 258, powerProductRelease 54, 5 others); Gidney2025 15,948 pairs, 0 conflicts, 0 unverified. Control: every literal period halved, GE2021 is refused at 4,356 conflicts. formalrv-71's `adaptive-pitch,independent-trips` listing (16.304 d): 0 conflicts, 2,492 unverified. Corpus byte-identical in 3 configurations (60, 51, 65 listings), no new refusal |
| F35 | 2026-10-04, **an index hidden in an opaque atom** (in F32's check): a truncated subtraction that reads the loop index, `162*(S - 1)`, became an atom named by its text, and the test for "reads the index" missed it; such an address entered the group key with coefficient 0. Fixed: an atom reads an index when its name mentions it; addresses are read under lo <= v <= hi - 1 (so `S - 1` with S >= 1 is exact); an injective block address M*F(v) + [lo, hi) with hi <= M (F = a*(u % m) + b*(u / m) with b >= a*(m - 1) + 1, or k^u, u = v + c or W - (v + c)) is compared as a patch |
| F34 | 2026-10-04, **a later trip read at the wrong index** (in F32's check): the body's times may read the loop index (a duration that depends on it), and trip v + d was compared with trip v's start times; where a start falls as the index grows this could pass an overlap. Fixed: trip v + d's starts are read at v := v + d; the "trips run one after another" test (`sequential_loop`) compares trip v + 1 read at v + 1, with v's range and the precondition as facts, powers abstracted as variables (the polynomial prover reads no facts on powers), and an end that never decreases in v bounded at v = hi - 2. Lean: `Trips.trips_ordered_indexed`, `Trips.sequential_ordered` |
| F33 | 2026-10-04, **a latent capacity hole**, found by formalrv-71 (their finding A). Under `actual-services` a unit's contract is derived from its own peaks, and a barrier call raised them only by the callee's live ancillas, never its services: a unit whose body is barrier calls (GE2021's `relocAdder`) derived a zero contract, and `pack` would reserve zero services for a packed call of it, so the C6 capacity check on the caller was vacuous there. In today's option sets no listing exercised it (`pack-loops` skips loops with calls); formalrv-71's `independent-trips` prototype did. Fixed by default: a barrier call raises the caller's peaks to the callee's contract services (every service symbolic when the callee has none; a self call excepted). GE2021 and Gidney2025 listings byte-identical to the installed ones, corpus 150 compiles byte-identical: no audit figure changes |
| F32 | 2026-10-03, **a gap in validity**, pointed out by formalrv-71. C6 dependences compare the operations of one scope in program order; nothing at the listing level compared trip v of a loop with a later trip v + d when the trips overlap in time (`pipeline-loops`, which GE2021 and CainXu2026 use, and the options built on it). A fault in the pipeliner's own `need d` proof would have passed every checker, leaving only the VM at a point. `Sysc_keep.c6_trips` now runs in every compile and refuses: for a loop with period P whose body is operations and calls (a call over the span it charges, on its callee's footprint; 2026-10-04), every pair of operations on a common cell (one writing) of trip v and trip v + d, for each d below the trip's extent over P (or every d >= 1 at once when P or the extent is symbolic), must have x end by d*P + y's start. Addresses linear in the index (exact form); a loop whose body has control statements or an address that reads the index non-linearly is counted, not compared. GE2021 56,045 and Gidney2025 1,704 conflicting trip pairs examined, 0 open (158 and 48 loops not compared: a body with control statements, a callee without a footprint, an index read non-linearly); corpus unchanged in 3 configurations. Control: every literal period halved (`SYSC_TRIPS_MUTATE=1` in the replay) is refused at 4,658 (GE2021) and 4,720 (Gidney2025) pairs. Not yet: loops with control statements in the body |
| F31 | 2026-10-03, **a gap in validity**. The program's data register is compared with the machine's qubits only where its width is a number (it is the base of the program's live-ancilla budget). A width that reads parameters (`625*top` for Gidney2025) is not compared, so the staged compiler accepts Gidney2025 on the paper machine although at the paper point the data register alone is 1,119,375 qubits against 1,000,000; the VM refuses it (every logical qubit is hot until yoked cold storage). No reported figure was wrong (no Gidney2025 runtime had been reported from this listing), but "the checkers accept" did not mean "fits the machine". The report now says so: `C6 qubits: NOT CHECKED: the data register ... reads parameters`. Closing it needs either the requires to bound the width symbolically or a check at the paper point. |
| F30 | 2026-10-03. CainXu2026 was refused by C6 spans in `cxIQFTRead`: 1,216 trip ends not proved within the loop's step. A false alarm, no audit number changes. The rotation loop's trip ends at `J*(Σ r < tablemax(len, J+3) . tablemax(code, tablemax(start, J+3) + r + 1))` with `J = i + (m*P mod nA)`, and its step is the same expression at the last trip; the prover has no rule that orders two nested prefix maxima under a product. Adding prefix-maximum monotonicity and more products to the prover did not prove them and made the unit 14 times slower, so it was withdrawn. The span check now has its own rule: an end that never decreases in the loop index (a syntactic test; Lean `SysPasses/Monotone`) is compared at the last trip. On that listing: 1,220 ends proved, 0 open, 74 s. GE2021 (34,014) and Gidney2025 (27,168) are unchanged; corpus 62,129 ends proved in 3 configurations, 235 span mutants refused. Later the same day the last CainXu span item, `cxIQFT`'s loop over `p`, needed one more rule: its end reads `p` only through `J = p mod nA`, and the step is the same template at `K = nE - 1`; the span check now tries each subterm J of the end as a template argument, matches the step against the template, and proves `J <= K` (`Monotone.template_le`). CainXu spans: 0 open (8e's full replay had 3,981,940 proved, 1 open). GE2021 and Gidney2025 unchanged; corpus spans 0 open, 235 span mutants refused Listing mutation controls on the GE2021 dump, over every unit and the program in four runs (one or more mutants per fault kind and unit): 815 mutants, all refused |
| F29 | 2026-10-02. Gidney2025 compiles through P6 for the first time (with the `clean`/`split` memo), and every listing check passes on its dump. The false alarms on the way were checker limits, each fixed generally. L2: a peeled loop's nested presences and threshold sums; the prover now simplifies nested presences and counts `Σ k<N [X-(k+c) >= 1]` as min(N, X-c). L3: one band base in two forms; `cancel` now falls back to a proved equality when the canonical keys differ. Spans: phantom inner trips (presences bounded by 1), minima written with presences, deep monus splits, sums dominated term by term, table maxima indexed by table reads; now presences are bounded by their range maximum, minima are recognised with any number of summands, presence variables are split by case, and the prover's strong facts add sum domination and nested table conditions. No listing fault found. Replay results: L1 1,248 checks; L2 306 equal, 24 more; L3 577 bands, 3,554 orders; C6 220,250 orderings, 0 violated; spans 27,168 proved, every scope compared; prover controls 418,409 evaluations, all consistent. |
| F27 | 2026-10-02, **a gap in L2**. Both censuses counted a guard's body as if the guard were taken, so demanded work moved under a guard (by P2; K6 covers P4-P6) passed L2. The census now keys work by its guard depth, and per kind of work and depth d the listing's work under at most d guards must cover the demand under at most d guards (work done unconditionally covers guarded demand). Mutation control "moved under a guard" (calls, decodes, magic requests), run without K6 (`--no-k6`): every fault refused by L2. No false alarm on GE2021 (220 entries equal, 41 more) or on the corpus in three configurations. No compiler fault behind it: nothing in the corpus or GE2021 was moved. |
| F26 | 2026-10-02, **a compiler fault**, found by C4 on Gidney2025 with `peel-first`: "`gidneyCompare`: call `surfaceRoundLogicalAncilla` reads group `p108` outside its lifetime". `Sysc_opt.rename_groups` (used to rename the groups of a peeled first trip, and by C2 to unroll) renamed a group's definition, requests and qubits, but not its base address `rv_base_g` where a call passes it (a round helper's frame) or a bound or selector reads it. The peeled call then named the group of the other copy; had C4 not refused it, P5 would have given the call another group's addresses. No installed artifact was affected (GE2021 has no such call in a peeled loop; Gidney2025 has no installed listing). Fixed: every index is renamed. Also fixed on 2026-10-02: `Sysc_ir.items` recursed on the right child of a sequence and overflowed the stack on the LP24 |Y+> encoder (CainXu2026, found by formalrv-8e). |
| F25 | 2026-10-02. C5 leaves separations unproved. GE2021: 25, in `gIdealIQFTRead` (20), `geCopyFoldedWindow` (2), `gIdealIQFT` (2), `gMultiplyAddRwLoaded` (1). Gidney2025: 15, in `tailAfterPrimes` (7), `program` (5), `gUnloop2` (2), `gLoop3` (1). CainXu2026 `qclaInitG`: 1, a loop whose trip width depends on whether two blocks coincide. Their addresses mix floor quotients by a symbolic divisor (`gSep`), minima written with presences, and powers of two; nothing shows an overlap, and nothing rules one out at every parameter point. Each is either a prover limit or a width that is too small somewhere: until it is decided, the qubit count of those units is certified at the witness only (by the VM). The stronger prover this needed (powers of two, products of facts) is in `Sysc_prove`. 2026-10-03: a search for an overlap at the paper point (`SYSC_C5_SEARCH`, on a C5 dump) finds none. GE2021 at its execution inputs: 20 of the 25 items, 79 to 360 admitted valuations each; 2 items admitted no valuation; 3 frame and width items are not searched. Gidney2025 at the paper parameters (FAITHFULNESS_LEDGER): all 3 open items (now `gLoop1`, `tailAfterPrimes`, `gLoop3`), 5 to 29 admitted valuations each. Evidence, not proof: the items stay open 2026-10-03 evening: C5 now proves more and runs faster (block ordering through surely present items, the width check with the strong facts, loop trips counted from zero, only bounding candidates kept). Open: GE2021 23, Gidney2025 2 (`gLoop1`, `tailAfterPrimes`), CainXu2026 61 (was 239; C5 126 s on a P1-P5 dump, was 6,947 s in the compile). The CainXu paper-point search finds no overlap; for 16 of its items it admitted no valuation (the search is vacuous there) 2026-10-03 night: the point search now covers width items too and draws each free variable small or large independently. No violation anywhere: GE2021 22 of 23 items admit 182 or more valuations (1 admits none); Gidney2025 both items (31 and 38); CainXu2026 59 of 61 (8 to 303; 2 admit none) The one case that looked like a real overlap in GE2021 `gIdealIQFTRead` (at p = nA the rotation index J = p mod nA is 0 while the first allocation reads table entry 3) cannot happen: both allocations sit in the loop over u from nA*(m/nA) to i + m, which is empty exactly when J = 0. What the prover lacks for these items is the monotonicity of a product of a prefix maximum and its own index (J * tablemax(t, J + 3)) between two trips |
| F24 | 2026-10-02. F20 and F21 are closed by K4-K6 (§4.8): the listing is compared with the allocated program, the allocated program with the VSC, and the VSC with the VPC that C2 validated. The mutation controls now refuse every planted fault, including the former `--gaps` probes and the cat-band decode. What C2 itself rests on is narrower than "every emitted merge": a family or dispatched merge is certified at a separately built instance. The emitted family loops are now simulated at sizes 1-3 (§4.8); a dispatched merge's emitted rounds (the call of the ladder helper) are still certified only through the helper's alternatives and the template lemma. |
| F20 | (Closed by F24.) Was open after L1 and L2: **gate content of authored units**. A merge's rounds live in the unit that states the merge, and no listing checker reads them: every planted fault of that kind is accepted (`sysc_listing_mutants --gaps`). C2 checks those rounds before P4-P7. Closing it needs either the merge check on the listing or a per-pass check that P4-P7 keep each unit's operations. |
| F21 | Found by the mutation controls on L2. A count hides a fault when another term over-counts: with `cat-checks`, the cat band's decode (not named by the `.qec`) masked a dropped decode of a declared band. Declared and invented bands are now counted apart, and the declared entry must be met on its own. The cat band's own decode has no `.qec` demand; dropping it is accepted until L3 checks that a record parity reads decoded bits. |
| F22 | L2 counts work; it does not check where the work lands. Right count on the wrong block or band passes L2. That is L3 (bands) and C5 (addresses). Walk units of synthesized rotations have no `.qec` demand and are listed as unchecked. |
| F8 | CainXu2026 (LP24, k = 1480) names logical qubits by symbolic index `(…)%1480` in 316 merges, 638 frames and 3 rotations; two rotations have two symbolic factors.  An inline dispatch spells out every representative (1.7 M sites per axis in all), and a two-factor axis needs 1480² products.  The `.sysprog` has no form that names a representative by its index, so P2 refuses (it used to exhaust memory).  R2 maps every such index to representative 0 (R2-7). |

### Phased and multi-code listings (2026-10-03)

The owner-approved yoked cold storage (`docs/design/YOKED_COLD_STORAGE_PROPOSAL.md` §5) adds two
things to the staged compiler.

- **Code phases.** Each phase of a code gets its own round helper (`surfaceRound__<phase>`) and its own
  `spec maintenance.<phase>` contract.
- **Multi-code files.** Each code gets its own helpers and contracts (`surfaceRound__<Code>[__<phase>]`,
  `spec maintenance@<Code>[.<phase>]` with `blocks`). The data width is Σ blocks_F · n_F.

The listing checkers follow:

- **L1:** a phase helper writes exactly its phase's checks (`Code.phase_checks`), once.
- **L2:**
  - **Rounds:** rounds are keyed per (code, phase), and decoded bits use the phase's check count.
  - **Explicit maintenance:** a period-P phase runs ceil(rounds/P) times.
  - **Multi-code idle demand:** an idle family's demand is ceil(rounds · wall / span). `wall` is the
    scheduled span (`gspan`) of the listing's own round helpers for the extraction's slots, and `span`
    is the idle family's base-phase helper span. It is computed from the `.qec`, the code and the
    schedule, never from P2's emitted counts.

**Finding (formalrv-45's review, 2026-10-03).** A first version checked multi-code idle demand only as
"listing ≥ the `.qec`-only demand".

- **The fault it hid.** A P2 fault that drops one idle round compiled with no refusal.
- **Why.** The C6 idle-cadence check refuses in every compile and reads P6's scheduled extents. But it
  only bounds the scheduled span by P2's wall, and K4–K6 keep loop bounds from P4's input onwards. So
  nothing compared P2's emitted idle count with the schedule.
- **Fix.** L2 now derives the demand from the schedule as above. The same fault is refused, for
  example `coldpair decoded:syndrome+: listing 7470 < demand 7614`.
- **Control.** `scripts/sysc_idle_fault_control.sh OUTDIR` (recovered with `git show 565dc7fad:<path>`) builds a
  throwaway copy of `compiler/` with the fault (`FAULT_IDLE=1`). It checks the two-family fixtures in `compiler/test/fixtures/idle_cadence/`:
  the clean copy compiles, the faulty one is refused, and the script returns 0 only then.

**Residual (open).** If a family's base-phase helper is absent from the listing, L2 has no span to
divide by. It then falls back to the `.qec`-only demand, so a dropped idle round of that family is not
caught there.

## 8. Milestones

- **M1** (done): IRs; P1, P2, P4–P7 for the core fragment; `qec_sys_staged`.
- **M2** (partly done): C2 (0 unverified on all three papers), C4 and C6 capacity done; C5 and C6 dependences open.
- **M3** (in progress): the corpus through both VMs (2026-10-01: 65/66 both with the corrected fixtures, 65/66 OCaml; the one left is the OCaml VM's hull, §7); the three papers compile; paper-point VM checks wait for inputs (G25: none; CainXu: A.2 parameters) and VM memory (GE).
- **M4** (partly done): Lean `Syscall`, `Reorder`, `SyscallOrder`, `Layout`, `Capacity`, `Ladder` (including the check-round measurement theorem) done; an exported per-template certificate (as `--lean-syscalls` does for C4) open.
- **M5** (done for this round of work, stopped on the owner's call 2026-09-30): `pack-calls`, `unroll-small`,
  `pipeline-loops`, `colour-rounds`, `parallel-decode`, `cat-checks`, `route-rounds`, `trip-clocks`,
  `round-major`, `peel-first`, `actual-services`, `layered-rounds`, `pack-loops`, `recursion-share` and
  `late-items` (and on 2026-10-01 `yield-decodes`, §4.6e; on 2026-10-05 `fan-ladders`, `presence-split`, `dyadic-clocks`, `min-arms` (F41), `reserve-maintenance` (F42), `derive-decoders` (F44), §4.6a; on 2026-10-11 `prompt-releases` (F69); on 2026-10-12 `frame-order` (F70), `heavy-route` (F71), `cell-decode` (F73), `distance-loops` (F74), `memory-tails` (F75) and `late-prep` (F76); on 2026-10-13 `wide-loops` (F77), `guard-windows` (F78) and `fan-literals`), plus the always-on P6 rules and precision fixes (§4.6a–§4.6d). Streamed decoding was withdrawn (a uniform
  reaction time). Call overlap on the runway chain is done (MAJ pitch 102.5 µs with `late-items`).
  Admitted and left open (§4.6d):
  - merged product-and-parent rounds;
  - the magic-state wait in the UMA and lookup steps;
  - overlapping a recursion step with its children;
  - VM admission of the GE2021 listing, which needs a trip-by-trip fallback in the VM (§4.6c).

## 9. Idle maintenance (P3)

Closed on 2026-10-01 (§4.6e). `--maintenance explicit` emits R2's rule: each extraction gives every
idle data block r rounds and their decodes. `background` keeps the VM's maintenance service: every
data block, and every logical-ancilla block while live, carries `spec maintenance`, derived from the
round helper's own schedule. `none` omits the work, and the report says so.
