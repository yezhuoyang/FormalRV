# The staged compiler from `.qec` to `.sysprog`

The staged compiler turns a `.qec` program (encoded blocks, surgery, decodes, frames) into a `.sysprog`
listing (physical qubits, routes, decoder jobs, start times) for one machine. It is a chain of small
passes with a checker between them, so that every change of the program has one place in the code and
one judgement that can refuse it. The code is `compiler/lib/qec_to_sys/sysc_*.ml`, the executable is
`compiler/bin/qec_sys_staged.ml`, and the soundness statements of the checkers are in
[`FormalRV/Compile/SysPasses`](../../FormalRV/Compile/SysPasses).

Related documents, not repeated here:

- [compiler/README.md](../../compiler/README.md): build, a complete compile of a small example, machine
  inputs, source layout.
- [FormalRV/Compile/README.md](../../FormalRV/Compile/README.md): the Lean side and how to build it.
- [QPPM_TO_QEC_PASSES.md](QPPM_TO_QEC_PASSES.md): the stage before this one.
- [MachineSpectable.md](../../MachineSpectable.md): the machine file.
- [SYSPROG_GENERATED_CONTRACTS.md](SYSPROG_GENERATED_CONTRACTS.md): the contracts that `derive-contracts`
  prints.
- [ftq_vm/README.md](../../ftq_vm/README.md): the resource VM, which judges the listing independently.

A compile proves nothing about resources by itself: only the VM's verdict on the listing admits a schedule.

## Command line

```
qec_sys_staged input.qec --machine M --system-spec K -o out.sysprog [--opt a,b] [--dump DIR]
```

| Argument | Meaning |
|---|---|
| `--machine FILE` | Required. Capacities, latencies and factory contracts. |
| `--system-spec FILE` | One authored `spec` block per gadget and one for `program`. Required, except with `derive-contracts`, where it is refused. |
| `--opt a,b` | Options of section 4.6a, comma separated; `--opt` may be given again. An unknown name is refused, and `--help` prints the list. |
| `--point FILE` | The parameter point: lines `name=value` and tables `T=[a, b, ...]`. Required by `derive-contracts`, `call-ranges` and `point-checks`. |
| `--maintenance background\|explicit\|none` | Who keeps idle blocks alive (section 4.3). Default `background`. |
| `--budgets FILE` | Lines `<gadget or program> <field> <value>`, compared with the derived contracts. A derived value above its budget is refused. Needs `derive-contracts`. |
| `--canonical-machine` | Prints the machine file in canonical form and exits. `derive-contracts` accepts only that form. |
| `--report FILE` | JSON with the derived contracts and the md5 of every input. A refused compile writes `"status":"REFUSED"` and the message. |
| `--dump DIR` | Writes the intermediate programs VPC, VSC and ASC. |
| `--lean-syscalls FILE` | Exports the VSC as Lean data, so that the kernel can repeat check C4. |

The output name must end in `.sysprog`; a stage folder is written as a folder
([PROGRAM_STAGE_FOLDERS.md](PROGRAM_STAGE_FOLDERS.md)). A refusal exits with status 1 and the line
`staged compilation refused: <reason>`. Refusals carry a text and no code.

## 3. The pass chain

```
.qec, M, K ─P0─► QEC ─P1─► QEC ─P2─► VPC ─P3─► VPC ─P4─► VSC ─P5─► ASC ─P6─► TSC ─P7─► .sysprog
            parse     admit     expand    maintain  syscalls  allocate  schedule  assemble
```

`Sysc.compile` in `driver/sysc.ml` runs the chain, one module of `driver/` per stage. The checks run inside it, in this order.

| Step | Job | Output | OCaml | Lean module of the check |
|---|---|---|---|---|
| P0 | Read the program, the machine and the contracts | QEC | `Sysc_machine`, the shared readers of `lib/syntax` | none |
| P1 | Admit: codes, logical operands, surgery order, records (4.1) | QEC, unchanged | `Sysc_admit.admit` | none |
| P2 | Expand every statement into physical operations on virtual qubits (4.2) | VPC | `Sysc_expand.expand_file` | |
| C2 | Simulate every template against the declared code | | `Sysc_templates.check` | `Ladder` (the step from one instance to all) |
| | Optional rewrites of the VPC (4.6a) | VPC | `Sysc_opt`, `Sysc_cat_gates`, `Sysc_record_cases`, `Sysc_table_cert` | none |
| P3 | Maintain idle blocks (4.3) | in P2 (explicit) or in the contracts of P7 (background) | `Sysc_expand`, `Sysc_schedule` | none |
| P4 | Insert requests, releases and routes (4.4) | VSC | `Sysc_syscall.unit_` | |
| C4 | Judge the system calls | | `Sysc_check.syscalls` | `Syscall`, `SyscallOrder` |
| K4 | P4 only added system calls | | `Kept_addresses.k4` | `Keep` |
| C4b | Every element index lies inside its group | | `Group_bounds.unproved` | hypothesis of `Allocation` |
| P5 | Choose ancilla addresses and record bands (4.5) | ASC | `Sysc_alloc.file` | `Layout` |
| K5 | P5 only renamed addresses | | `Sysc_keep` | `Keep` |
| C4c | Record frames of `.qec` and invented records stay apart (`frame-order`) | | `Frame_extents.check`, `Frame_cursors.check` | none |
| C5 | Live ancilla allocations never overlap | | `Allocation_overlap.check` | `Allocation` |
| P6 | Choose start times and loop periods (4.6) | TSC | `Sysc_schedule.unit_` | `Reorder` |
| K6 | P6 kept the operations | | `Kept_schedule.k6` | `Keep` |
| C6 | Capacity, order, trips and spans (4.8) | | `Derived_contract.c6_segment`, `Scope_order.c6_order`, `c6_trips`, `c6_spans` | `Capacity`, `Order`, `Trips`, `Spans`, `Monotone` |
| P7 | Assemble headers, contracts and text | `.sysprog` | `Sysc`, `Sys_render.render` | none |
| L1, L2, L3 | Judge the final listing against the code and the `.qec` (4.7) | | `Sysc_listing` | `Census`, `Records` |

A failed check refuses the compile. These entries are listed in the compile report instead: templates that C2
could not simulate (`unverified:`), side conditions of templates (`side condition:`), allocations that C5
cannot separate (`C5 not proved`), and loop trips that C6 cannot compare (`C6 trips unverified`).

One option can make the chain run again: with `local-rounds`, a round helper whose calls are not proved to
stay inside one patch gets its routes back. When C6 finds a load above the machine, the program is
planned again with the excess held back, at most four times.

### The intermediate programs

One OCaml type (`compiler/lib/syntax/sysc_ir.ml`) serves all of them. Each stage narrows it, and
`Sysc_check` checks the narrowing.

**VPC** keeps the control structure of `.qec` and names its qubits by group, not by index:

```
q     ::= D(e)                         physical qubit e of the data register
        | G(g, e)                      qubit e of the virtual group g
gdef  ::= Group(g, width, kind)        Phys: fresh |0> qubits; Work: factory workspace; Frame: address
                                       space passed to a round helper
r     ::= Rec(c | syndrome, e)         a band of the `.qec`
        | Inv(c | syndrome, g, e)      a band the compiler invents
        | Src(creg, e)                 a cell of the source record register
op    ::= G1(H | S | Sdg | X | Z, q) | G2(CNOT | CZ | CY, q, q) | Meas(X | Z, q) -> r
        | Decode(rounds, bands) | Frame(bands, sites) | Parity(binder, count, mask, bands) -> r
        | Magic(state, block, workspace) | Rotate(sign, exponent, magic, rounds, bits, axis)
v     ::= skip | op | gdef | v ; v | for x in [a, b) v | when r v | case e v | call f(e, ...)
```

Every group is defined once, so "requested before use" is a property of names and needs no arithmetic.

- **VSC** adds `Req g`, `Rel g` and `Route qubits`.
- **ASC** has no group left: `G(g, e)` is `ancilla[base(g) + e]`, an invented record is an absolute band,
  and a loop body is laid at `base + (x - a) * W`. A call passes its frame in the formals `rv_anc`
  (ancillas), `rv_is` and `rv_ic` (invented syndrome and classical records), `rv_qsyn` and `rv_qrec` (the
  `.qec` records of the caller).
- **TSC** gives every operation a start time and every loop a period or a declared step per trip.

### Example

The round helper of the repetition-code audit, from
`FormalRV/Audit/AliceBob/AliceBob.sysprog/surfaceRound.sysprog`. P2 wrote the check, P4 the request, the
route and the release, P5 the addresses `abase` and `cbase`, and P6 the times:

```
gadget surfaceRound[data: dbase + 15, ancilla: abase + 14, c: 0, syndrome: cbase + 14](dbase, abase, cbase) spans 1400 ns:
  @0 ns  request_ancilla  count=1  ancilla[abase]
  @250 ns  route  data[dbase + 1], ancilla[abase], data[dbase + 2]
  @350 ns  CNOT  data[dbase + 1], ancilla[abase]
  @450 ns  CNOT  data[dbase + 2], ancilla[abase]
  @550 ns  measure  basis=Z  ancilla[abase]  -> syndrome[cbase + 1]
  @1100 ns  release_ancilla  count=1  ancilla[abase]
```

L1 reads this listing and compares the check with row 1 of the declared code.

### Obligations

Comments in the code number the five obligations of the compilation.

| Obligation | Discharged in | Checked by |
|---|---|---|
| 1. Extraction and logical measurement are complete and correct for the declared code | P1, P2 | C2, L1 |
| 2. Surgery measures the declared logical product | P1, P2 | C2 |
| 3. Addresses and widths of ancillas and records are right | P5 | K5, C4b, C5, L3 |
| 4. System calls are inserted correctly | P4 | C4, L1 |
| 5. Latencies and capacities of the machine are respected | P6 | C6, and the VM |

## 4. Rules

### 4.1 Admission (P1)

`Sysc_admit.admit` refuses a program that breaks one of these invariants.

| Invariant | Statement |
|---|---|
| A1 | Every code is well formed (`Code.check_wf`): checks commute, logicals commute with every check, and the logical X and Z rows form a symplectic basis. |
| A2 | Every logical operand names a declared representative: a literal index below `k`, or a symbolic one that 4.2a handles. Y is `i X Z`, which is Hermitian. |
| A3 | Every merge representative commutes with every check of its block. |
| A4 | A surgery runs in the order merge, extract, decode the syndrome, decode the outcome, split, with the declared band sizes. |
| A5 | Records and ports are written once. |

P1 also validates the certificates of surgery windows (`Qec_surgery_certificate.validate`) and the
delivery clauses of magic states (`Qec_magic_in.validate`).

### 4.2 Templates (P2 and C2)

A template is a function of the code and the logical operands only. `r` is the declared number of rounds.

| Statement | Physical operations |
|---|---|
| X check | `H a; CNOT(a, d) for d in the support; measure X a` |
| Z check | `CNOT(d, a) for d in the support; measure Z a` |
| Signed or mixed check | `H a; Z a if the sign is negative; controlled P(a, d); measure X a` |
| Extraction | `r` rounds of every declared check, on each distinct block |
| Merge of a product | a helper qubit `h` in the plus state; each round measures the joint check (controlled representatives, then `CNOT(c, h)`) and the helper check |
| Split | `measure Z h` |
| Destructive readout | measure every site of the representative; the outcome is the parity |
| Preparation of a fresh block | physical preparation, then `r` rounds |
| `\|T>`, `\|Y+>`, `\|CCZ>`, `\|AutoCCZ>` | `Magic`: a request to the factory contract of the state (`\|Y+>` uses `factory_y`, else `factory`) |
| Frame | a Pauli frame update on the sites of the representative, under its records |

**C2** simulates the emitted template on the stabilizer state `|0> (groups) ⊗ Φ (data, reference)`, with a
symbolic outcome per measurement, and compares the result with the declared statement. They may differ by
a Pauli frame on the data that is an affine function of the outcomes; that frame is what an ideal decoder
applies. Noise and fault distance are outside this check. Three rules extend one simulation to many
instances:

- Merges are kept by shape, and every way in which their blocks can coincide is simulated.
- A family merge is simulated as emitted at sizes 1, 2 and 3 with every mask pattern that the parameters
  produce. A literal size above 3 is also simulated at its own size with the zero mask, the full mask and
  two sampled masks. Larger symbolic families rest on the uniform shape of the template.
- The ladders of the factors compose to the control of their product (`Ladder.ctrl_list_prod`), a negative
  row is a `Z` on the control (`ctrl_neg`), and a round verified for one Hermitian Pauli that commutes
  with the checks is verified for all of them (`ctrl_conj`).

**Runtime if/else.** Frames under a negated selector are written twice, once for each value. A pair of
complementary readouts becomes one readout with a guarded `H`. This form is always used.

**Selective measurement.** A `mask=input` family measures the members whose source cell is 1: every member
runs under a guard on its own cell. A masked family without such a cell is refused.

**Block ranges.** `extract ... over FAM[lo, hi)` runs the rounds for each block of a range. The compiler
proves that the range covers the members and refuses the statement in a file with several code families.

**Surgery windows.** A generated window runs as

```
SYS W = surgery P.. on B.. with ancilla[..) -> c[..)
extract surgery W rounds=r using U -> syndrome[S)
decode ...
P.. = split W -> c[..)
```

(`Open_windows.open_window`, `extract_window`, `decode_window`, `split_window`). One round unit
`surgeryRound_..` is made per shape of the window's slots, and `Window_templates.check_window` checks it against
the merged code. The generators and their certificates are described in
[CANONICAL_LP_SURGERY.md](CANONICAL_LP_SURGERY.md). A window whose products run under selectors is checked
with every selected row measured, with none, and at four sampled selections (`check_masked_window`). Tests:
`staged_surgery_window`, `lp_windows`.

**Transversal CNOT between logical rows of different codes.** See
[COVER_ACCESS_PROPOSAL.md](COVER_ACCESS_PROPOSAL.md) and the option `cover-overlap`; the certificates of
transversal gates are in [TRANSVERSAL_GATES.md](TRANSVERSAL_GATES.md).

**Magic states delivered to a callee.** A gadget may declare `magic_in |K> -> LogicalAncilla[lo, hi)`: its
caller requests the state and passes the block. `prepare_qec --opt prefetch-magic` (`Prefetch_magic`)
writes the clause, so that a state is requested while the previous call still runs. The callee receives
the formals `rv_magicin<i>`, and the group stays live across the call. The reordering half of this rewrite is a
Lean theorem (`FormalRV/Compile/Passes/Locality.lean`, `MagicDelivery.lean`); that a state delivered by
the caller equals one requested inside the callee is not proved as a law of whole programs.

### 4.2a Symbolic logical indices and synthesized rotations

A merge or frame whose logical index is symbolic calls a helper that holds every declared representative
once: `logicalLadder<K>` (alternative `j` is the controlled ladder of row `K[j]`) or
`logicalFrame<K>_<reads>` (alternative `j` is the frame update of row `K[j]`). The listing prints the
alternatives as `case sel:`, so exactly one runs and the services are a maximum. C2 checks every
alternative against its declared row. The size of a helper is linear in the declared basis. The product of
the factors must be Hermitian at every instance: `commuting=proved` in the `.qec`, otherwise the report
lists a side condition.

`prepare_qec --opt synth-rotations` replaces a rotation by a word of gates. Each word item (`synthItem..`) is
an ordinary `.qec` gadget. A rotation calls a word walk `synthRot<sign><shape>(e, wires, db)`, a loop over the
word whose body is a `case` on the listing table `synthCode<sign><shape>`. Its step per trip is exact, read
from a table of the item spans. A rotation that was not synthesized (`ppm_rotate`) is refused by P6.

Helpers that the compiler introduces get derived headers and contracts, because no contract is authored
for them.

### 4.3 Maintenance of idle blocks

| Mode | What keeps an idle block alive | Who charges it |
|---|---|---|
| `background` | the maintenance service of the VM: each code has a `spec maintenance` contract, derived from the schedule of its round helper | the VM, for every data block during the whole run and for every encoded ancilla block while it is live |
| `explicit` | rounds in the listing: every extraction gives each idle data block its rounds and their decodes | the listing itself |
| `none` | nothing; the report says so | nobody |

With several code families, `explicit` gives a block `ceil(rounds * wall / span)` rounds of its own code
for the time that the active extraction takes. L2 derives the same number from the listing (section 7).

Two fields of `spec inputs.maintenance` in the machine change the `background` contract:

- `idle_period: P ns` prints a storage cadence slower than one round, for a program with one code and no
  separate check phases. Other programs are refused.
- `check_bases: 1 total` states the model in which one ancilla set measures the X checks and the Z checks in
  alternate rounds ([rule of the VM](VM_MERGE_MAINTENANCE_PROPOSAL.md#one-check-basis-at-a-time-check_bases),
  test `one_basis`).

The fields of the contract are in
[SYSPROG_GENERATED_CONTRACTS.md](SYSPROG_GENERATED_CONTRACTS.md#the-maintenance-contract).

### 4.4 System calls (P4 and C4)

P4 requests a group at its definition, releases it after its last use, and writes a route before every
two-qubit gate that needs one. C4 judges the result. The state is `(L, R)`: `L` the live groups, `R` the
live routes, each a set of qubits. The rules read the unit in order:

```
Req g               g not in L;  L gains g;  routes that touch g end
Rel g               g in L;      L loses g;  routes that touch g end
Route Q             every group qubit of Q is live;  routes that meet Q end;  R gains Q
G2 (a, b)           a and b are live and one route of R holds both
G1, Frame, Rotate   every group qubit is live
Meas a              a is live; its group is not used afterwards when the measurement consumes it
for, when, case     the body starts with R empty and releases every group it defines;  R is empty after it
call                L is unchanged;  R is empty after it
end of the unit     L is what it was at the start
```

`Syscall.check_runs` proves that every run of an accepted unit follows the rules at every parameter point,
and `check_unit_no_leak` that the unit leaves no group live. Scheduling keeps this:
`SyscallOrder.time_order_runs` proves that a schedule that orders every interfering pair runs as the
program order does.

A two-qubit gate without a live route is refused by C4 and L1, and by the Python VM (`ROUTE_REQUIRED`).
The OCaml VM counts such gates in its report field `gate_without_route` and does not refuse them. With the
option `local-rounds`, gates inside one planar patch have no route; L2b is the check of that rule.

### 4.5 Allocation (P5)

| Construct | Ancilla qubits | Records |
|---|---|---|
| Check | 1 per check and round | 1 syndrome bit |
| Extraction | blocks × rounds × checks | blocks × rounds × checks |
| Merge | 1 helper and 2 per round | 2 per round |
| Magic state | the blocks of the state and the factory workspace | none |
| Readout | none | the sites of the representative |
| Rotation | the declared band | the declared band |

A cursor lays the groups of a unit one after the other. A loop lays trip `x` at `(x - a) * W` with `W` a
bound of every trip's width. A call gets a frame as wide as its callee declares. A loop of at most one
trip lays its trip at the origin. A self-recursive unit gets its width from a recurrence per level.
`Layout.place_disjoint` and `place_within` prove that such bands are disjoint and stay inside the frame.

**C5** repeats the question on the allocated program, without the allocator: two allocations of one block
are separated, consecutive trips of a loop are separated, and the unit stays inside its declared frame.
The proof is symbolic, under the unit's `requires` clauses. With K5 and C4b, `Allocation.bands_disjoint`
gives distinct addresses to distinct live ancillas. A separation that C5 cannot prove is reported and not
refused, because the VM checks ownership of every qubit at the point.

Before scheduling, the compiler refuses a program whose data register and measure qubits of maintained
blocks already exceed the qubits of the machine.

### 4.6 Scheduling (P6)

P6 cuts a unit into segments. A segment is a run of operations with numeric durations; a loop, a guard or
a call is a barrier between segments unless an option packs it. Inside a segment a list scheduler starts
each operation as early as its dependences and the machine allow.

Dependences are: operations on one qubit, in program order; a write of a record before its reads; a decode
before the frames and parities that read it; a route before the gates it licenses, and those gates before
the next route, request or release on one of its qubits.

The services are those of the VM:

| Service | Demand of one operation | Machine field |
|---|---|---|
| gates | 1 | `max_parallel_gates` |
| decoders | 1 | `decoders` |
| factories | 1 per state in production | `factories` |
| classical data | `ceil(1000 * bits / duration)` | `classical_data_bandwidth` |
| routing | `ceil(1000 * qubits / duration)` | `qubit_routing_bandwidth` |
| ancilla preparation | `ceil(1000 * qubits / reset)` | `ancilla_bandwidth` |

C6 checks the result: every dependence is ordered, every trip fits its period, and at every instant every
service is at most its capacity (`Capacity.capOK_sound` reduces "every instant" to the start times).
`Reorder.run_time_order` then gives the timed program the result of the program order.

These rules of the scheduler are always on.

- **Decode jobs** hold at most `classical_data_bandwidth * decoder_latency` bits
  (`Decode_batch.rounds_per_job`). A decode of symbolic width has two exclusive forms: a plain job while the
  bits arrive within the latency, and a job with an input phase above that.
- **Reaction time** is the sum of the transfer, the decoder latency and the wait for a free decoder. It is
  never an input.
- **Late placement of parities and decodes.** A record parity or a decode runs as late as its reader
  allows, when that does not raise a peak.
- **Facts.** The prover knows the unit's `requires` clauses (written by `prepare_qec --requires`), the frame
  facts of P5, the range of every loop index and the condition of every presence.
- **Exclusive presences** (`when x` and `when not x` on one classical value) become one `case`, so their
  services are a maximum.
- **Recursion.** A unit with `k` self calls per level, own work `T` and base case `B` gets its exact span:
  `r T + B` for `k = 1`, `(2^r - 1) T + 2^r B` for `k = 2`. When `T` depends on the rank, the span is the
  number of levels times the span of one level.
- **Pipelined loops** charge `ceil(S / P)` peaks for trips of span `S` started every `P`, as the VM does.
- **Footprints.** Accesses to more than 4,096 cells are kept as intervals, and at most 512 trips overlap,
  or `8192 / n` for a small body of `n` items.

### 4.6a Options

`--opt a,b` turns on options; without it the compiler runs the plain chain. The list is
`Compile_options.optimizations` in `driver/compile_options.ml`; the options with a value are parsed beside it. Code comments call the
group of `presence-split` and `dyadic-clocks` S3, `distance-loops` S4 and `call-ranges` S5.

How to read the tables:

- An option changes cost, not meaning, and the checks of this document run on its output like on any other.
  An option whose correctness rests on something else says so.
- "Refused" means that the compile stops. "With X" without "refused" means that the option has no effect
  without X.
- A cost is a consequence for the schedule, for qubits or for compile time. An empty cell means none is known.

**Expansion (P2).**

| Option | Effect | Conditions, refusals, cost |
|---|---|---|
| `colour-rounds` | Emits the checks of a round in a greedy coloring, so that checks without a common qubit run together. | |
| `route-rounds` | A round makes all requests, then all preparations, the ladders and all measurements, with one route when it fits the routing capacity. | Holds an ancilla for every check of the round at once. |
| `layered-rounds` | Runs the ladders of a round step by step. | With `route-rounds`. |
| `heavy-route` | In a round too large for one route, checks above 16 sites run after the others under their own route. | With both options above. Longer round. Test `heavy_route`. |
| `round-major` | Extracts several blocks round by round instead of block by block. | |
| `parallel-decode` | One decode job per block instead of one per extraction. | More decoders at once. |
| `cell-decode` | One decode job per independent cell of a block (`Code.decode_cells`). | With `parallel-decode`; literal rounds up to 256. Test `cell_decode`. |
| `independent-decodes` | Starts those jobs together without `pipeline-loops`. | With `parallel-decode`. |
| `cat-checks` | Measures a product check through a cat state: one qubit per member of a family (depth `ceil(log2 m)`), or chunks of 4 sites for a literal product above 8 sites. The size is capped by the classical capacity. | Extra ancillas. |
| `seam-layer` | The cat has one qubit per site, so the contact with the data is one layer. Also keeps wide powers symbolic. | With `cat-checks`. As many qubits as sites, in every round. |
| `seam-rounds` | Runs the checks of a merge and the extraction of its blocks in one loop, and prepares the next cat meanwhile (`Sysc_seam_rounds`). Implies `round-major`. | A shape it does not know stays serial. Test `seam_rounds`. |
| `contact-rounds` | Puts the cat contacts inside a variant of the round helper, `<helper>__ct<hash>`. | With the three options above. That the cat and the block are apart is not proved here; the VM decides. Can be slower. Test `contact_rounds`. |
| `cat-labels` | Measures a `mask=input` family with several logicals per block in one cat layer. | With `cat-checks` and `seam-layer`. Simulated whole up to 1,600 cat qubits (`FORMALRV_LABELLED_SIM_CELLS`), else on its first members plus `check_contacts`. Test `cat_labels`. |
| `extractors` | Measures a `mask=input` family with the canonical extractor of the code ([CANONICAL_LP_SURGERY.md](CANONICAL_LP_SURGERY.md)). | With `layered-windows`. C2 checks the unit and the merge. Test `extractor_merge`. |
| `lattice-surgery` | Measures an X or Z product of planar blocks through a seam strip (one or two blocks) or a bus (three or more, or a family), with low-weight checks in every round, so the distance is kept ([STIM_LER_EXPORT.md](STIM_LER_EXPORT.md)). | One code family. `mask=input` families, and families under explicit maintenance, keep the canonical product. Extra qubits for the strip. Test `lattice_merge`. |
| `defer-frames` | Holds a one-band frame update. A later lattice merge that anticommutes with it has its outcome flipped; a commuting destructive readout ends it; any other statement writes it first. | Test `defer_frames`. |
| `fan-ladders` | A representative ladder uses a fan-out workspace of `M` qubits (helper `fanLadder<K>`), `M` a power of two at most `min(256, max_parallel_gates)`. | `M` more qubits. The fan-out is not fault tolerant. Pays only where gates, not routes, set the time. Checked by `Dispatch_templates.fan_arm`. |
| `fan-literals` | Does the same for the fixed factors of a merge with symbolic factors. | With `fan-ladders`. Test `fan_literals`. |
| `frame-widths` | One frame helper per literal width, `logicalFrame<K>_c<w>`, so its classical demand is a number. | More helpers. Test `frame_widths`. |
| `literal-members` | Counts a family over a literal range as distinct members up to 4,096. | Test `literal_members`. |
| `clone-requires` | Reads the `requires` of a cloned gadget at the values in its name. | Test `clone_injective`. |
| `layered-windows` | Runs the round unit of a surgery window as one layered round and, with `parallel-decode`, one decode job per slot. | Test `lp_windows`. |
| `transversal-layers` | Starts together the pairs of a transversal gate whose permutation is not affine. | The pairs are declared apart to the scheduler and not proved apart; the VM decides. Test `transversal_gates`. |
| `reset-once` | A destructive readout followed at once by a preparation of the same block keeps one re-encoding, that of the preparation. | |
| `merge-prep` | A fresh block prepared right before a merge keeps only its physical layer. | Rests on the argument that the rounds of the merge establish the checks of the block; not proved here. |
| `local-rounds` | Rounds inside one planar patch have no route (`Expand_checks.local_round`). | L2b proves for every call that the round stays inside one block. A helper with a call that is not proved gets its routes back, and the compile runs again. Test `local_round_tiles`. |
| `wide-powers` | Keeps powers above native integers as powers. | |

**Between C2 and P4.**

| Option | Effect | Conditions, refusals, cost |
|---|---|---|
| `cat-gates` | Rewrites the program to CNOT, X and Z readout, and preparation of the zero and plus states (`Sysc_cat_gates`). `gate_alphabet LISTING.sysprog --cat` counts the result. | Refused for mixed windows, for CZ, CY or S outside a window, for H on data and for a control used again. Test `cat_gates`. |
| `cat-rotations-outside` | Leaves the units `synthItem..` as written and reports them. | With `cat-gates`. |
| `record-cases` | Prints a guard and its negation on one band as `case record <band>:` ([VM_RECORD_CASE_DRAFT.md](VM_RECORD_CASE_DRAFT.md)), so their services are a maximum. | Test `record_cases`. |
| `table-cert` | Walks a word of a bounded table with one trip per set bit, from the certificate tables of the point ([VM_TABLE_CERT_DRAFT.md](VM_TABLE_CERT_DRAFT.md); generator `compiler/analysis/residue_instance/gen_table_cert.ml`). | Refused when the point has no certificate or its sizes disagree. Test `table_cert`. |
| `table-slots` | Writes an if/else on a table bit as presences, so that no start time reads the table. | The slot of a zero bit stays reserved. Test `table_slots`. |
| `peel-first` | Writes the first trip of a loop separately when it differs from the others only by presences. | Longer listing. |
| `unroll-small` | Writes out literal loops of one trip, and of 2 to 8 trips with at most 64 statements and no group. | |
| `presence-split` | Cuts a loop where a presence changes its value. Proved twice, and the census of work is compared. | Test `presence_census`. |
| `scaled-presences` | Does the same for a presence of a scaled index, such as a partial last window. | Refused without `presence-split`. |
| `distance-loops` | Cuts a loop nest at the last distance whose word walk is not empty, also by recursion depth. | More proofs in C5 and C6; the qubit count is an upper bound. Test `distance_loops`. |
| `call-ranges` | Prints a loop of one call as index ranges chosen at the point, each with its own span. | Refused without `--point`. Limits: 200,000 trips, 20,000 values, 20 million evaluations, 1,024 points. Tests `call_ranges`, `range_census`. |

**Scheduling: what becomes one item of a segment.**

| Option | Effect | Conditions, refusals, cost |
|---|---|---|
| `pack-calls` | Schedules a call like an operation, with its footprint, numeric span, services, live ancillas and routes. | |
| `pack-loops` | Does the same for a loop with a literal trip count and for a guard. | |
| `case-windows` | Does the same for a `case` or presence loop with a numeric span. | With `pack-loops`. Test `case_windows`. |
| `call-windows` | Places the accesses of a packed call at the times at which the callee makes them, so a later call can start when the shared cell is free. | With `pack-calls`. |
| `guard-windows` | Does the same for a packed guard. | With `pack-loops` and `pipeline-loops`. Test `guard_windows`. |
| `guard-cuts` | Keeps every one-band guard as a barrier, as the expected-time mode of the VM needs ([VM_REACTIVE_EXPECTED_TIME.md](VM_REACTIVE_EXPECTED_TIME.md)). | The worst-case time can grow. Test `guard_cuts`. |
| `closed-spans` | Evaluates a span that is a sum over listing tables, so that its call can be packed. | Memory on programs with many such sums. Test `sysc_lane_options`. |
| `actual-services` | A packed call reserves the measured peaks of the callee instead of its authored contract. | Implied by `derive-contracts`. Alone it needs the VM mode `FORMALRV_VM_ACTUAL_SERVICES=1`. |
| `split-hulls` | Bounds an access whose length is "end minus base" by its two ends, not by its base plus its length. | |
| `coarse-footprints` | A footprint above 512 entries keeps one hull per group. | Less overlap. |
| `bounded-peaks` | Writes the live count of a unit with symbolic requests as an expression, instead of unknown. | An upper bound. |
| `printed-reservations` | Callers reserve the printed contract of a unit with symbolic services. | With `derive-contracts`. |

**Scheduling: loops that overlap their trips.**

| Option | Effect | Conditions, refusals, cost |
|---|---|---|
| `pipeline-loops` | Starts a trip every `P`, the least period with proved order and capacity. | Bodies up to 256 items. |
| `wide-loops` | Raises that bound to 1,024 items. | With `pipeline-loops`. Compile time grows with the square of the body. Test `wide_loops`. |
| `adaptive-pitch` | Runs all trips at once when no two conflict and they fit the machine, else at the period found. | |
| `independent-trips` | Does the same for a loop of calls that cannot be packed, when their footprints are disjoint at every distance. | |
| `spacelike-trips` | Keeps the footprint of a spacelike trip fine up to 4,096 entries, so that the next trip starts when the carry is handed over. | With `call-windows`, `case-windows` and `pipeline-carry` of `prepare_qec`. Test `spacelike_trips`. |
| `frame-layers` | Overlaps the trips of a loop that holds only frame updates, because frames commute. | |
| `split-parities` | A parity that reads more records at once than the classical link carries becomes one parity per record and a tree of parities of two. | Adds `2n - 1` records. Test `system/split_parities`. |
| `parity-hulls` | Reads a family of a parity by its affine hull. | Test `parity_hulls`. |
| `recursion-share` | A unit with `k` self calls per level schedules against `1/k` of every service. | Slower. It serves only a VM rule that adds the peaks of self calls at a symbolic rank. |
| `memory-tails` | Charges a trip in flight only for what it still holds ([VM_PEAK_STAIRCASE.md](VM_PEAK_STAIRCASE.md)). | Not with `adaptive-pitch`. The listing is valid only for the VM mode `--memory-tails`. Test `memory_tails`. |

**Scheduling: clocks and spans.**

| Option | Effect | Conditions, refusals, cost |
|---|---|---|
| `trip-clocks` | A loop whose trip span depends on its index declares `step S(v)` ([DECLARED_TRIP_CLOCKS.md](DECLARED_TRIP_CLOCKS.md)). | |
| `table-numbers` | Writes a clock that reads only the listing's tables, such as the length of a rotation word, as its number, and decides a trip's span at each index of a loop of at most 64 trips. | Test `system/table_numbers`. |
| `dyadic-clocks` | Gives a telescoping step to a loop whose span reads `A / 2^E`. | Lean: `ProverFacts.telescope_down`, `telescope_shift`, `Spans.clock_prefix`. |
| `exact-clocks` | Keeps a constant that is subtracted from such a span in the step, so no idle tail remains. | With `dyadic-clocks`. |
| `level-clocks` | Gives a telescoping step to a span `L * 2^E` whose factor `L` falls by a constant per trip. | With `dyadic-clocks`. Test `level_clocks`. |
| `set-bits` | A `case` on a table bit lasts as long as its selected arm. | The point must give the table entry by entry; the VM refuses a wrong table (`STEP_FIT`). Test `set_bits`. |
| `bit-slots` | Charges every table bit as set, so that no start time reads a table. | Longer spans. Test `bit_slots`. |
| `min-arms` | Charges a proved minimum as a minimum, not as its larger argument. | |

**Scheduling: placement in time.** All of the `late-` options, `prompt-releases` and `early-readouts` work
with `late-items`.

| Option | Effect | Conditions, refusals, cost |
|---|---|---|
| `late-items` | A second pass moves packed items that hold no ancillas, one-qubit gates, measurements, frames, requests and releases as late as the items after them allow, within the contract of the unit. | |
| `late-holders` | Also moves packed calls and loops that hold ancillas. | Helps some programs and slows others; compare. |
| `late-requests` | Also moves magic requests toward the item that uses the state. | Refused with `factory-supply`. The workspace release moves too. |
| `late-prep` | Also moves the rounds that follow a preparation (`Expand_maintenance.reencode`), so a fresh patch waits less. | Test `late_prep`. |
| `prompt-releases` | Keeps a release right after the last use. | Test `prompt_releases`. |
| `early-readouts` | Keeps the measurements of the program and of gadgets at their first start; check measurements of round helpers still move. | Less idle noise, no change in qubits. |
| `yield-decodes` | Slows the transfer of a decode so that later items can run beside it. | |
| `magic-in-apart` | Declares a delivered block (4.2) apart from the unit's own ancillas. | Declared, not proved; the VM decides. |

**Scheduling: decoders, frames, factories, maintenance.**

| Option | Effect | Conditions, refusals, cost |
|---|---|---|
| `stream-decodes` | Sends the syndrome to the decoder while it is measured ([STREAMED_DECODE.md](STREAMED_DECODE.md)). | A streamed job holds its decoder longer. Test `decoder_latency`. |
| `stream-records` | Does the same for record bands over two or more rounds. | With `stream-decodes`. Test `frame_records`. |
| `derive-decoders` | Derives the least decoder count that keeps up with maintenance, and `decode_batch_rounds`. | Background maintenance. Implied there by `derive-contracts`. Refused when the machine declares no `decoder_window_rounds`. |
| `software-frames` | A frame update is an entry of a table that the controller keeps, and guards wait for it ([VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md](VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md)). | No Lean proof. Test `software_frames`. |
| `factory-holds` | A request lasts as long as the latency of its own factory contract, not the machine-wide `magic_state_latency_ns` (`Sysc_machine.magic_hold`). For machines whose factories differ. | Valid for a VM that times a request in the same way. |
| `factory-supply` | Reads the factory contracts' `output_period` and `delivery`, for factories that produce in advance. | Refused when the period is below the latency. A machine that declares `output_period` is refused without this option. Test `factory_supply`. |
| `reserve-maintenance` | Keeps the background load of every data block out of the capacity that P6 uses. | Refused for a symbolic block count without a point, and when the load alone exceeds the machine. Slower schedule that the VM can admit. Test `patch_maintenance`. |
| `patch-loads` | Charges the maintenance of a patch from its request to its release inside the list scheduler. | With `reserve-maintenance`. Test `patch_loads`. |
| `merge-maintenance` | Does not charge the maintenance load of a block while a round helper runs on it. | The VM grants this only with the field `round_credit: 1 total` ([VM_MERGE_MAINTENANCE_PROPOSAL.md](VM_MERGE_MAINTENANCE_PROPOSAL.md)), which the compiler does not print. Test `merge_maintenance`. |
| `replan-once` | Stops planning again when C6 reports the same load twice. | |
| `program-room` | Caps the qubit budget of a gadget by what the program leaves free. | |

**Contracts.**

| Option | Effect | Conditions, refusals, cost |
|---|---|---|
| `derive-contracts` | Derives and prints every contract ([SYSPROG_GENERATED_CONTRACTS.md](SYSPROG_GENERATED_CONTRACTS.md)). | Refused without `--point`, with `--system-spec`, for a machine file that is not canonical, and under background maintenance when the machine declares no `decoder_window_rounds`. |
| `region-qubits` | Counts `qubits` per summarized region of calls, as the VM measures a loop of calls. | Refused without `derive-contracts`. |

**Checks and provers.** These options change what is proved, or how fast. They are not meant to change the
listing, except where the table says so.

| Option | Effect | Conditions, refusals, cost |
|---|---|---|
| `frame-order` | Runs C4c: the `.qec` records and the invented records of a call never meet. | Anything unproved is refused. Test `frame_order`. |
| `cover-overlap` | Refuses two transversal covers that may face one qubit at the same time (below). | Test `cover_overlap`. |
| `point-checks` | Lets C5, the C6 spans and L2 decide at the point what they cannot prove for all parameters; a C6 span also by its value at every call. The report counts such answers. | Refused without `--point`. Holds at the point only. Tests `c5_at_point`, `c6_at_point`, `l2_at_point`. |
| `point-ends` | C6 compares ends that are closed at the point by value. | Holds at the point only. |
| `exact-quotients` | Exact quotients in the linear prover. | Test `exact_quotients`. |
| `reuse-instances` | Derives an instance of a quantified `requires` clause once, in the outermost scope where it holds. | Sound; can prove less. |
| `fact-contexts` | Keeps a fact context and its answers between questions. | |
| `normal-keys`, `opaque-keys` | Compare expressions by a normal form, and opaque atoms by structure. | Can change a schedule. Test `keep_monus`. |
| `presence-cap`, `empty-ranges`, `atom-bounds` | Leave large presences unexpanded; drop a loop without a trip on any trip around it, and write a loop of one trip as its body when it starts at an expression (the index of a loop that counts down) or an inner bound reads its index; use the literal interval of an atom as a fact. | Test `sysc_lin_fact_atoms`. |
| `census-forms` | L2 compares census and demand after one normal form. | |
| `monus-keys` | K6 compares magic requests after rewriting nested truncated subtractions. | Test `k6_widths`. |
| `div-blocks`, `site-blocks` | L2b also accepts block arguments written as `(x / m) * n`, and formals to which every call passes one literal. | With `local-rounds`. |

**Options with a value.**

| Option | Effect | Refused |
|---|---|---|
| `adaptive-pitch=K`, `independent-trips=K` | At most `K` trips at once. | |
| `unit-share=N`, `share-roots=G1+G2` | Every unit but the program, or with `share-roots` only these units and their callees, schedules against `1/N` of every service. | |
| `footprint-limit=N` | Entries a footprint may keep (default 4,096). | |
| `round-room=K` | A round holds at most `K` check ancillas at once. | `K < 1`, or without `derive-contracts` |
| `maintenance-routing=K`, `maintenance-classical=K` | Caps the rates of the background rounds; the round gets longer. | Without background maintenance |
| `gate-headroom=K`, `decoder-headroom=K`, `classical-headroom=K`, `routing-headroom=K`, `ancilla-headroom=K` | Leaves `K` of a service unused. | When nothing is left |
| `keep-routes=H1+H2` | These round helpers keep their routes. | Without `local-rounds`, or for a name that is no round helper of the listing |
| `premise=NAME`, `premise=NAME@CODE`, `premise=NAME:GADGET` | Lowers a construction, or a call, by a premise contract of the machine ([PREMISE_LAYER.md](PREMISE_LAYER.md)). | An unknown name, code or gadget, and a premise the machine does not declare |

The kinds of `premise=NAME` are in `Expand_premise.premise_kinds`: `bridged_measure`, `in_block_measure`,
`one_round_prep`, `pipelined_round`, `expected_fixup` and `clifford_frame`.

#### The option `cover-overlap`

A transversal CNOT over logical rows faces every qubit of a cover. The compiler gives each cover a role
after P4 (`Sysc_cover_overlap.roles`) and compares their lifetimes after P6 (`Sysc_cover_overlap.check`).
It refuses two covers that may face one data qubit while both are alive, and two covers that it cannot
decide. The listing is the same with and without the option, and the VM does not know this rule. An example
of the refusal, from the test:

```
cover-overlap refused: program: the cover of `transversal CX LogicalAncilla[0] X[Data[0][0]]` is alive
from 0 ns to 6125 ns and the cover of ... from 0 ns to 16365 ns: both face data[7]
```

### 4.6b Shared trees and dispatched members

`fan-ladders` (4.6a) and the frame helpers (4.2a) give a merge or frame with a symbolic member one body per
declared row, printed as `case`. The scheduler charges the largest arm, and L1 compares each arm with its
row. The mutation controls `sysc_listing_mutants --fan` and `--family` plant faults in these bodies.

### 4.6c Conformance with the VM

The scheduler uses the charging rules of the VM, so that a listing it accepts is not refused for a
difference of rules:

- A decode splits into jobs that fit the decoder latency. The number of jobs is exact: the last, shorter job is
  present only when bits remain (F15).
- A pipelined loop of span `S` and period `P` charges `ceil(S / P)` trips (F59).
- A barrier call raises the service peaks of its caller (F33).
- A loop gets no declared trip clock when the trip count of a pipelined loop inside it reads its index. The VM
  walks such an inner loop with one step for every trip, and the overlapping trips do not fit that step. The
  outer loop then has the period of its widest trip. `level-clocks` lifts this rule for the spans it knows.

### 4.6d Late placement

The list scheduler starts every operation early. A second pass can move operations late, which shortens the
time for which a block or a decoder is held. Parities and decodes always move. The options `late-items` and
those that extend it move more. Moving a holder of ancillas (`late-holders`) helps where cells can then
overlap, as with transversal gates, and can lengthen the period of a surgery cell, so it is an option of its
own.

### 4.6e Explicit maintenance and unproved orders

Under `--maintenance explicit` the idle rounds of 4.3 are ordinary operations and pass every check.
When P6 cannot prove that two operations are apart, it orders them. The exceptions are the options that declare
blocks apart (see [Limits](#limits)).

### 4.7 Checks of the final listing

C2, C4 and C6 read one intermediate program, so a fault of a later pass is outside them. L1, L2 and L3 read the
final listing as the printer writes it, with the code, the machine and the `.qec`. They run on every
compile (`Listing_report.listing_report`, `listing/`) and refuse on failure.

**L1, helpers.** Every helper body is read in time order.

- An ancilla is used only between its request and its release, two operations never hold one qubit at once,
  and every two-qubit gate starts after a live route over both operands.
- In a round helper, the operations on one ancilla are one check. Each is simulated against the declared
  row of the syndrome bit it writes, and every row is written once. The order "an operation of one check
  precedes a non-commuting operation of another on a shared qubit" has no cycle, so the timed round equals
  the checks run one by one. `Ladder.round_measures` proves that
  the round of one check is the projective measurement of its row.
- In a representative helper, alternative `j` is exactly the controlled row, or frame update, `j`.
- The data register that the header declares is as wide as the blocks of the program need (F31).
- L1r and L2b replace the route rule under `local-rounds`: a gate without a route is accepted only in a
  round helper whose every call is proved to name one block.

**L2, demanded work.** A census per unit is computed from the `.qec` and from the listing. The listing must do
at least the demanded work, for all parameters and for each guard depth, so that work moved under a guard is
found.

| Entry | Demand in the `.qec` | Count in the listing |
|---|---|---|
| `rounds:data`, `rounds:port` | rounds of extractions, re-encodings, and explicit maintenance | calls of round helpers |
| `decoded:syndrome`, `decoded:c` | widths of the `decode` bands | bits read by decodes in the `.qec` frame |
| `decoded:syndrome+`, `decoded:c+` | re-encoding and maintenance: rounds times checks | bits read by decodes of invented bands |
| `magic:<state>` | magic statements | `request_magic` |
| `call:<unit>` | calls, and one walk per synthesized rotation | calls of the unit |

`Census.census_eq` proves that the structural count is the number of executed operations, and `census_keeps`
that K6 carries it back to the allocated program. The report lists entries that exceed the demand.

**L3, records.** Every band a decode reads is written, bit for bit, before the decode starts, and every syndrome
bit written is read by a decode. The checker matches chains of bands laid end to end, first in a scope,
then through loops, `case` arms and calls. A masked family decodes the whole declared band although it
writes only the present members; the report lists such units. `Records.group_exact`,
`read_bit_written_once` and `written_bit_read_once` prove what a match gives.

**The prover.** The checks ask `Sysc_prove` for inequalities between index expressions, for all
parameters. It writes an expression as a polynomial over atoms, splits cases on truncated subtractions, and
closes each case by a Farkas combination of the known facts (`Sysc_lin`). It is sound and incomplete: "not
proved" is a refusal, or an open entry of the report where section 3 says so.
`Certificate.checkTree_sound` proves the certificate check, and `ProverFacts` the facts about subtractions,
quotients, powers, prefix maxima and sums. `SYSC_CERT_OUT=FILE` writes the certificates as Lean terms.

### 4.8 The passes after C2 keep the operations

C2 judges the gates of the VPC. K4, K5 and K6 carry that judgement to the listing, unit by unit and for all
parameters (`keep/`). A failure refuses the compile.

| Check | Statement |
|---|---|
| K4 | The VSC without requests, releases and routes is the VPC, statement by statement. |
| K5 | The ASC is the VSC with every group at one base; a `.qec` record keeps its place in its frame. |
| K6 | In every scope the listing has the operations, calls and requests of the ASC as a multiset, and its loops, guards and dispatches in order with equal bounds, conditions and selectors. |

K6 knows three shapes that P6 introduces: a request split into batches, an operation of symbolic width
under a loop of at most one trip, and two exclusive presences merged into a `case`. `Keep.keeps_ops` proves
that related units execute the same operations up to order. The rewrites between C2 and P4 are not
compared by K4 to K6; L2 checks their effect on the work.

**C6, order** (`c6_order`). Two operations of one scope that share a qubit, or a record that one of them
writes, keep their program order. Addresses are compared by linear forms. A pair that cannot be compared is
counted in the report, and a proved violation refuses. Lean: `Order.check_sound`.

**C6, trips** (`c6_trips`). In a loop whose trips overlap, an operation of trip `v` ends before a dependent
operation of trip `v + d` starts, for every distance `d` at which the trips overlap. A proved conflict
refuses; a pair that is not decided is listed as `C6 trips unverified`, and the VM decides it at the point.
Lean: `Trips.trips_ordered`, `trips_ordered_bounded`, `trips_ordered_indexed`, `far_ordered`.

**C6, spans** (`c6_spans`). Every operation ends within the declared span of its unit. A loop ends in its last
trip; a loop with a declared step ends at the sum of its steps, once every trip is shown to fit its step; a
recursive unit is checked by induction, with a closed form of its span. An unproved end refuses. Lean:
`Spans.within_span`, `Monotone.nondecreasing_sound`.

## 7. Lean modules and the multi-code idle check

All modules are in `FormalRV/Compile/SysPasses` and are built by `FormalRV.Compile.SysPasses.All`. They
state a judgement at one parameter point and prove what an accepted unit satisfies. The checks of the final
listing and the prover are described in 4.7, the operation checks in 4.8.

| Module | OCaml | Main theorems |
|---|---|---|
| `Syscall`, `SyscallOrder` | `Sysc_check.syscalls` | `check_runs`, `check_unit_no_leak`, `time_order_runs` |
| `Reorder` | `Sysc_schedule` | `run_time_order` |
| `Capacity` | `Derived_contract.c6_segment` | `capOK_sound` |
| `Layout`, `Allocation` | `Sysc_alloc`, `Allocation_overlap.check` | `place_disjoint`, `place_within`, `bands_disjoint` |
| `Ladder` | `Sysc_templates` | `ctrl_list_prod`, `ctrl_neg`, `ctrl_conj`, `round_measures` |
| `Keep` | `Kept_addresses.k4`, `k5`, `k6` | `keeps_ops` |
| `Order`, `Trips`, `Spans`, `Monotone` | `Scope_order.c6_order`, `c6_trips`, `c6_spans`, `nondecreasing` | `check_sound`, `trips_ordered`, `within_span`, `nondecreasing_sound` |
| `Census`, `Records` | `Sysc_listing` | `census_eq`, `census_keeps`, `group_exact`, `check_sound` |
| `Certificate`, `ProverFacts` | `Sysc_prove`, `Sysc_lin` | `checkTree_sound`, one lemma per fact |
| `Chain` | `Sysc.compile_once` | `resource_sound`, `unit_resource_sound`, `loop_ordered`, `loop_trips_ordered` |

`Chain.resource_sound` joins them for one execution of a listing at one point. From the verdicts of K6, L2, C6
and C5 it concludes that the demanded work is executed, that dependent operations are ordered, that every
operation ends within the declared span and that the ancilla bands are disjoint.

**Several code families.** Round helpers and maintenance contracts carry the code in their name:
`surfaceRound__<Code>[__<phase>]` and `spec maintenance@<Code>[.<phase>]` with a field `blocks`. A helper of a
phase writes exactly the checks of its phase (`Code.phase_checks`), and L2 counts rounds per code and phase.
Under explicit maintenance, a phase of period `P` runs `ceil(rounds / P)` times, and an active extraction
gives an idle block of another family `ceil(rounds * wall / span)` rounds. L2 derives that demand from the
spans of the listing itself, so a dropped idle round of any family is refused. A separate check of C6 compares
the scheduled span of each extraction with the time that P2 assumed for it. When the listing has no round
helper of a family, L2 falls back to the demand of the `.qec` alone, which does not know the idle rounds. The
Python VM checks the idle rounds of listings with one code only (`ftq_vm/test_idle_maintenance.py`).

## Numbered rules

Code comments, tests and audit reports cite these rules by number. Other lists use the same style of number
with the name of a paper (for example "Pinnacle F22"); those are not in this table.

| Rule | Statement | Where |
|---|---|---|
| F5 | A route licenses the gates that follow it until another route, request or release touches one of its qubits. Scheduling keeps this per route. | `schedule/` |
| F15 | The last decode job of a split decode is present exactly when bits remain. | `Decode_batch`, `schedule/` |
| F16, F17, F18 | The VM does not judge the gate content of a listing (F16), whether it does the demanded work (F17), or whether decodes read the records they need (F18). L1, L2 and L3 do. | `listing/` |
| F20 | The gate content of units that are not helpers is judged by K4, K5 and K6 with C2. | `keep/` |
| F21 | Bits decoded from bands of the `.qec` and from invented bands are counted apart, so one cannot stand for the other. | L2 |
| F23 | A masked family extraction may decode slots of members that it did not write; L3 accepts such a unit only when the writes match with every member present, and lists it. | L3 |
| F26 | A copied loop renames its groups together with the base addresses that name them. | `loops/` |
| F31 | The declared data register is compared with the program's. When it is symbolic, the point decides; without a point the report says `NOT DECIDED`. | L1 |
| F32 | Operations of different trips of one loop keep their order. | `Trip_order.c6_trips` |
| F33 | A call that is a barrier raises the service peaks of its caller to those of the callee. | `schedule/` |
| F34 | C6 trips reads the later trip at its own index. | `c6_trips` |
| F35 | An atom depends on a loop index when its expression mentions the index. | `c6_trips` |
| F36 | Accesses whose symbolic terms differ are compared too: a proved conflict refuses, an undecided pair is listed. | `c6_trips` |
| F41 | A proved minimum of two spans is charged as the minimum. | `min-arms` |
| F42 | The background load of data blocks is held back from the capacity that P6 uses. | `reserve-maintenance` |
| F43 | Members of a family are distinct when a clause of the unit says that the index map is injective. | `expand_checks.ml` |
| F44 | The decoder count of the maintenance contract is the least one that keeps up. | `derive-decoders` |
| F50 | Measure qubits of maintained blocks count in the qubit budget. | test `program_point_budget` |
| F54 | Bases of fan-out workspaces are compared by linear forms. | `listing/` |
| F56 | At a symbolic distance, the pipeliner first decides which pairs of accesses can meet. | `schedule/` |
| F57 | F42 also covers programs with several code families and phased maintenance. | `reserve-maintenance` |
| F58 | Only an exact live peak may refuse a call; an estimate may not. | `schedule/` |
| F59 | The live peak of a pipelined loop is `ceil(S / P)` times that of a trip. | `schedule/` |
| F61 | Bases are also compared in the normal form of the printer. | `listing/` |
| F62 | The pipeliner tests the bound of an overlap window before it asks the prover. | `schedule/` |
| F63 | The width of a range of blocks does not depend on where the range is placed. | `extraction/member_range.ml` |
| F64 | Order facts for quotients by symbolic divisors and for prefix maxima. | `Sysc_prove.order_facts`, `ProverFacts`, test `order_facts` |
| F67 | A packed guard starts after the read of its selector. | test `guard_after_read` |
| F68 | L2b compares block arguments that are products with powers of two, using the preconditions of the unit. | test `pow_products` |
| F69 | A release stays at the last use of its group. | `prompt-releases` |
| F70 | Record frames of the `.qec` and of the compiler never meet. | `frame-order`, C4c |
| F71 | Checks above 16 sites get their own route in a round too large for one. | `heavy-route` |
| F72 | The extraction of a merge may select one check phase of its code (`Code.parent_phase`). | test `merge_phase` |
| F73 | One decode job per independent cell of a block. | `cell-decode` |
| F74 | A loop nest is cut at the last distance that has work. | `distance-loops`, test `distance_loops` |
| F75 | A trip in flight is charged what it still holds. | `memory-tails` |
| F76 | The rounds after a preparation move toward the first use of the block. | `late-prep` |
| F77 | Pipelined bodies of up to 1,024 items. | `wide-loops` |
| F78, F80 | A packed guard is placed by the times of its accesses. | `guard-windows` |
| F79 | C6 trips lists every loop that it cannot read, and counts the pairs that it examined. | `c6_trips` |
| F81 | K6 gives `(x - a) - b` one key, also for symbolic `a` and `b`. | `keep/`, test `keep_monus` |
| F82 | The decoder window of a streamed decode opens before its statement and is charged with everything placed there. | `stream-decodes`, test `decoder_latency` |
| F83 | The declared table `tSynth` of a point must equal the T counts of the certified words; otherwise the compile is refused. | `Rotation_synthesis.declared_t_mismatch`, test `staged_refusal_report` |
| F84 | The program's budget of live ancillas is evaluated at the point. | `driver/live_budgets.ml` |
| F85 | An instance of a quantified clause is derived once, in its outermost scope. | `reuse-instances` |
| F86 | A saved P6 result carries the listing tables that it refers to. | `SYSC_P6_CACHE` |
| F87 | A nested truncated subtraction that appears only after a common part cancels has one key too. | `normal-keys` |

## A heap budget

`FORMALRV_HEAP_BUDGET_MB=N` makes the compiler run a full collection when the major heap may exceed `N` MB
(`Compile_profile.heap_budget`). It bounds garbage, not live data: a program whose live data exceed `N` still
uses more. A malformed value is refused. The listing does not change. Test `heap_budget`.

## Shared folds and bounded identity memos

Index expressions are shared graphs, and their size as trees can be exponential in their size in memory. A
rewrite must therefore visit each node once:

- `Gexpr.fold_shared` folds an expression with a table keyed by node identity and returns the input itself when
  nothing changes.
- `Exact_forms.PhysMemo` is a bounded table keyed by node identity, for answers that several passes ask for.

A new pass over index expressions uses these and does not write a plain recursion. Test `fold_shared`.

## Diagnostics

These variables are for development. None is needed for a normal compile, and a listing for the record is
made without them.

| Variable | Effect |
|---|---|
| `SYSC_PROFILE=1` | Times of each pass and counts of the prover. |
| `SYSC_BACKTRACE=1` | The OCaml backtrace of a refusal. |
| `SYSC_DUMP_LISTING=FILE` | Saves the listing with what its checkers read. `compiler/tools/sysc_listing_replay` runs L1 to L3 on it, and `sysc_listing_mutants --dump FILE` plants faults in it. |
| `SYSC_C4=report`, `SYSC_LISTING_REPORT_ONLY=1`, `SYSC_KEEP_REPORT=1` | Report the findings of C4b, of the listing checks, and of K4 to K6, and do not refuse. |
| `SYSC_LISTING_CHECKS=off` | Skips the listing checks; the report says so. |
| `SYSC_P6_CACHE=DIR` | Saves the scheduled form of each unit and reads it in a later compile with the same key. |
| `SYSC_P6_ONLY=UNIT` | Schedules one unit. |
| `SYSC_PROVE_CHECK=1` | Evaluates every context-free "proved" answer at small random values. |
| `SYSC_POINTS_CHECK=1`, `SYSC_QUBITS_CHECK=1` | Repeat answers taken from a table with the full computation. |
| `SYSC_CERT_OUT=FILE` | Writes the prover's certificates as Lean terms. |

`sysc_listing_mutants` plants one fault at a time and expects a refusal: dropped, moved or overlapped
operations by default, and with `--fan`, `--family`, `--clocks`, `--spans` and `--routes` the faults of those
features. The test `listing_mutant_tests` runs every mode on small programs.

## Tests

The tests of the staged compiler are part of `dune test` in `compiler/` (`compiler/test/`); one test runs by
name, for example `dune build @test/qec_to_sys/runtest-cover_overlap`. The tables above name the test of an option where
there is one. These cover the chain itself:

| Test | Subject |
|---|---|
| `c4_routes`, `c2_recycle` | C4 and C2 |
| `c6_forms`, `k6_widths`, `keep_monus` | C6 and K6 |
| `pass_state`, `pass_state_reset` | a compile does not depend on an earlier one in the same process |
| `staged_refusal_report` | the JSON report of a refused compile |
| `derive_checks`, `sysc_lane_options` | derived contracts and scheduling options |
| `simplex_points`, `order_facts`, `pow_products` | the provers |

No test in `compiler/test` names `late-holders`, `reset-once`, `merge-prep`, `recursion-share`, `yield-decodes`,
`region-qubits`, `coarse-footprints`, `printed-reservations` or `bounded-peaks`.

The Lean modules build with `LEAN_NUM_THREADS=2 lake build FormalRV.Compile.SysPasses.All`.

## Limits

- The Lean theorems speak about models of the checkers. That the OCaml checkers compute those models, that the
  prover's answers are right and that the listing is read as intended rest on the OCaml code. A certificate from
  `SYSC_CERT_OUT` removes the prover from that list for the inequalities it covers.
- No Lean statement covers the stabilizer simulator of C2 and L1, check C4c, P1, P3, or most options.
- C2 judges the circuit without noise. Fault distance and logical error rates are other questions; see
  [SCHEDULE_NOISE_JUSTIFICATION.md](SCHEDULE_NOISE_JUSTIFICATION.md) and
  [STIM_LER_EXPORT.md](STIM_LER_EXPORT.md).
- C5 and C6 trips can leave entries open. They are in the report, and only the VM decides them, at one point.
- `transversal-layers`, `magic-in-apart` and `contact-rounds` tell the scheduler that blocks are apart without a
  proof. The VM checks ownership at the point.
- L2 counts work. It does not say on which block the work is done; L3 and C5 cover that for records and
  ancillas.
- Merges over families of symbolic size are simulated at small sizes only (4.2).
