# The frame table, the factory supply and the idle cadence: three rules of the resource VM

Status: 2026-11-02, written for the feature closure on the owner's approval of one edit of `ftq_vm/ocaml/resource_vm.ml`, with the condition that the rules be general and not affect soundness. Not installed in a stored row. Another rule, start-to-start reaction, was dropped under that condition: letting a guard read before its decode completes relaxes `RECORD_UNDECODED` with nothing to replace it, and a shorter reaction is already expressible as a smaller `decoder_latency_ns`.

The rules are selected by syntax. A listing with no `pauli_frame_update table`, no contract field `output_period` or `delivery` and no `idle_period` takes the same path as before: `test/expected.tsv` and every case file predating these rules pass unchanged. Any edit of the VM source changes the hash pinned in stored verdicts, so the stored points still need the VM once more.

**Further rules installed in the same edit (owner: "Approve all", 2 November 2026).** Each is opt-in by its syntax or option and has its own design note and cases: rule 3b, per-trip idle windows ([VM_IDLE_TRIPS_DRAFT.md](VM_IDLE_TRIPS_DRAFT.md), `idle_trips.cases`); rule 4, the reactive expected time (`--reactive-uniform`, [VM_REACTIVE_EXPECTED_TIME.md](VM_REACTIVE_EXPECTED_TIME.md), `reactive_time.cases`); rule 4b, a program's round of a data block is its maintenance round (`round_credit`, [VM_MERGE_MAINTENANCE_PROPOSAL.md](VM_MERGE_MAINTENANCE_PROPOSAL.md), `round_credit.cases`); the record case (`case record`, [VM_RECORD_CASE_DRAFT.md](VM_RECORD_CASE_DRAFT.md), `record_case.cases`); rule 5, one check basis (`check_bases`, [VM_ONE_BASIS_DRAFT.md](VM_ONE_BASIS_DRAFT.md), `one_basis.cases`); rule 7, set-bit certificates of bounded tables (`certificate T pop=… pos=… base=… width=… md5=…`, [VM_TABLE_CERT_DRAFT.md](VM_TABLE_CERT_DRAFT.md), `table_cert.cases`); the premise rule (`spec premise.NAME`, the section "The VM's premise rule" of [PREMISE_LAYER.md](PREMISE_LAYER.md), `premise.cases`). The independent reviews' listings are `review_r5.cases`, `review_r5b.cases`, `review_r5c.cases` and `review_r5d.cases` (the premise rule's and rule 7's). Rule 6, the reactive replay, was merged and reviewed, and is dropped from the edit by the owner's decision (2 November 2026); it is archived in `compiler/_scratch/r5-vm-2026-11-02/archive_rule6/`, and rule 7 keeps its number. Two older false refusals are fixed in the same edit: a timing base whose distance from the inherited one has no free symbol (explicit tables only) is taken at its value, not an interval that bounds each table read by the table's range; and a guard whose body runs nothing (`skip`) reads nothing and is not absorbed, where its summary's start, 0, had been taken as its read time (`rv_skip_guard_nested`).

## Rule 1: the frame table

```
c[0] -> pauli_frame_update table X data[1]
```

### What it adds

- The update writes one cell of a register of its own, `frame table`.
- In a listing that has any table update, every `when` reads that cell, through the existing record rules (`docs/design/VM_RECORD_READINESS.md`). A guard therefore waits for every update issued before it on the clock: in its frame, in a call, in another trip of a loop, or in a caller.
- A zero-target `pauli_frame_update`, which is how a guard's selection is printed, reads the cell too, and writes nothing. The compiler's ledger treats it the same way.
- A plain `pauli_frame_update` that names targets also writes the cell in such a listing, so mixing the two forms does not hide an update from a guard.
- A summary carries an update's window, from a lower bound of when it is issued to when it completes (`ports.fw`, at most 64 merged windows), where a record's write keeps only its completion and counts as issued at its statement's start. Without this, a guard in a pipelined loop was refused for a later trip's update that had not begun. Between trips of a loop, `repeat_record_check` decides by arithmetic whether a trip's read meets another trip's window; if it does, the loop is split, and above 4,096 trips it is refused.
- An ancilla target must be live. See below.
- A `--inputs` table named like a register (`c`, `syndrome`, `s`, `data`, `ancilla`, `d`, `a`) is refused in such a listing (`FRAME_TABLE`). A selector on an input table is a classical input, not a record, so a `case` is no guard.

One cell is used rather than one per address. A guard reads the whole table, so addresses would separate nothing, and they would bring in the parametric paths that assume two shapes disjoint.

### What it relaxes, and why that is safe

A table update holds no qubit: no `QUBIT_BUSY`, no borrow. That is the only relaxation. A frame update performs no physical operation on its target; the Pauli is applied by the controller's table. Its duration, its record reads (with their write and decode checks) and its classical bandwidth are charged exactly as for a plain update.

The relaxation removes two things a borrow gave, and both are replaced:

| What the borrow gave | Replaced by |
|---|---|
| A later reader of the outcome saw the update, because the qubit stayed busy through it | The guard's read of the table cell |
| The target had to be allocated | The liveness port below, and `REGISTER_BOUNDS` for every target |

### Liveness of an ancilla target

An ordinary operand proves it is allocated through its borrow, which also makes it busy. A table target must not be busy, so it travels as a read port of a register of its own, `frame live`. The ports already carry addresses and time windows across calls, loops, guards and arms.

The port's window runs through the update. At the end of each frame it is answered:

- inside a block the frame holds from the end of its reset, with no release within the window: answered;
- released within the window: `USE_AFTER_RELEASE`;
- touching anything else the frame allocates or frees, including during the block's reset: `USE_BEFORE_ALLOCATION`;
- apart from all of that: it goes to the caller;
- at the program, unanswered: `USE_BEFORE_ALLOCATION`.

A child's release is dated at the child's start, since it may release at any time in its span, and a child's storage is held from the child's end. This refuses some schedules that are fine.

Shapes that differ through a parameter are taken as apart under the same obligation qubit checks use, checked when the parameters are numbers. Reuse of a summary by translation is off in a listing with a table, because it does not move this register. Data targets are always live and only bounds-checked.

### Protocol findings and classical memory

The two registers are not records: they are left out of `read_unwritten`, `record_overwrite` and `record_rewritten_before_read`, and `--record-order` does not read them. A guard's read with no earlier update is an empty table, not an input.

Classical memory: `--classical-memory` already charges two bits per qubit of the peak as the Pauli frame for the whole run, for every listing. The table is that memory, so nothing is added.

### Trust boundary

- The VM checks only what the listing states. It does not check that the listing names every update of the program, or that a target is the right one: "classical SSA and protocol semantics are outside this resource-only mode" (the file's header). A zero-target `pauli_frame_update`, which is how a guard's selection is printed, writes nothing.
- The order that matters to the check is the clock. The listing's order is not the program's order, so an update issued after a guard's read on the clock is not waited for, whatever the source says. The compiler's ledger rule (`Sysc_schedule.software_frames`) keeps source order between guards and updates; the Lean proofs do not cover it.
- Windows are widened, never narrowed: beyond 64 trips of a loop, 64 windows in a frame, or any loop whose trips do not start at multiples of a declared exact period, they merge into hulls. The rule then refuses schedules that are fine, in the enclosing frame, not in the loop's own trips. This can cost `software-frames` part of its gain on a paper's listing.

### A wrong input

A guard placed too early is refused with `RECORD_NOT_READY`, or `LOOP_RECORD_NOT_READY` between trips. An update of a dead ancilla is refused as above. `table` on another opcode is refused by that opcode's own parse (`OPERAND`, `COUNT`).

## Rule 2: the factory supply

```
spec factory_ccz:
  resource { output_qubits: 3 total, workspace_qubits: 10 total, latency: 5000 ns, gates: 1 total, decoders: 1 total,
             classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us,
             output_period: 1000 ns, delivery: 100 ns }
```

A contract declares `output_period` P and `delivery` D together, both positive, with positive `latency` L, `output_qubits` and `workspace_qubits`, and all of `gates`, `decoders`, `classical_data_bandwidth` and `qubit_routing_bandwidth`. A missing one is `MISSING_SPEC`; a zero, or one of P and D without the other, is `FACTORY_SUPPLY`. The two fields exist only on `factory`, `factory_ccz`, `factory_autoccz` and `factory_y`: elsewhere they are `SPEC_FIELD`.

**P < L is refused** (`FACTORY_SUPPLY`). A factory makes one state per latency at best. A pipelined or batch factory declares more slots in the machine's `factories`, each with P = L and its per-slot fields rounded up. D > L is allowed, since a slow delivery only lengthens a hold. P > L is allowed: the factory is idle for part of its period.

Every field of a factory contract, under this rule and the old one, is read in the program's global scope, in a frame of its own. A loop binder or a gadget formal named like a variable of the contract changes nothing. Before this, the old rule read `latency` and `error_rate` in the request's scope: a binder named like them shortened the hold and could zero the error count.

**This is a bug fix that changes the verdict of listings with no new syntax**, when a contract field is an expression whose variable a formal or binder shadows. Such a listing can flip either way: `d05_factory_flip_to_accept` is now accepted because the global `x` is 1, and `d03_factory_binder_only`, whose variable only a formal binds, is now `UNBOUND_PARAMETER`. A grep of the factory contracts in the 542 tracked files that hold one found no field that is an expression, so no stored listing changes. Across four reviews, this fix is the one intended change that newly accepts a listing: `d05_factory_flip_to_accept` and the fourth review's `r4_s01_factory_shadow` (`factory_supply.cases`). The old VM refused both only because a binder shadowed a factory field (`r4_s01`: the loop binder p = 0 read as the latency, `FACTORY_LATENCY`).

### What it adds, and what it relaxes

For a `request_magic` served by such a contract, at time t:

| Before | With a supply |
|---|---|
| The output is held for L | **Relaxed:** held for D |
| One `factories` unit over the hold | One `factories` unit over [t, t + P) |
| Workspace, gates, decoders and bandwidth over the hold | **Replaced:** carried for the whole run, for every factory |
| Runtime as scheduled | **Added:** one latency of warm-up |

At the program's end, for every declared supply contract whether requested or not, and with F the machine's `factories`:

- qubits gain F × (`workspace_qubits` + `output_qubits`), since a factory keeps its finished state until a request takes it;
- gates, decoders, classical and routing bandwidth gain F × the contract's fields, and ancilla bandwidth gains F × the rate of preparing those qubits over L;
- the runtime gains the longest declared L;
- the location volume gains those qubits over the run.

All are compared with the machine and with `spec program`. The verdict states them under `factory_supply`.

### Why the relaxation is safe: the supply lemma

The model is online. Each factory free-runs: it finishes a state L after it starts, keeps that state until a request takes it, and starts the next one at the take. Request i goes to slot i mod F, which needs only the count of earlier requests, not knowledge of later ones. A guard decided late is fine: requests that do not run only remove windows, and the VM bounded the count with every guard taken.

With the program's times shifted by the warm-up L, a slot's state is ready at L for its first request, and otherwise at (previous take on that slot) + L. Suppose the requests are sorted, at most F of the windows [t_i, t_i + P) overlap at any instant, and P ≥ L. Then t_{i+F} ≥ t_i + P, since otherwise the F + 1 windows from i to i + F all contain t_{i+F}. So request i's slot was last taken by request i − F at or before t_i − P, and its next state is ready by t_i − P + L ≤ t_i.

Proved in `FormalRV/Resource/Runtime/FactorySupply.lean`, with no `sorry`: `windows_spaced`, `previous_on_slot` (the previous take on a slot is request i − F), `ready_by_request`, and `period_needed`, which shows that P ≥ L cannot be dropped. The Lean file proves the lemma; it does not prove that the VM computes the peak of those windows. `factory_supply.cases` tests that, as does a random comparison of loops with their trips written out (250 programs per rule, seed 20261102, a scratch script not kept), which found no loop validated whose written-out form is refused.

A **batch factory** of b states every T is b slots with P = L = T, and the machine's `factories` counts slots. Its per-slot fields are the batch's divided by b, rounded up. A request at r on the factories' clock takes batch ⌊r / T⌋, finished at ⌊r / T⌋ · T. `batch_takes_le` shows at most b requests take one batch, and `batch_taken_is_finished` that the batch exists and is finished, given a warm-up of T.

A batch factory that starts its next batch only once the last is consumed (CainXu2026's, Appendix F.1) can serve fewer schedules than free-running slots. From a validated listing with R requests, a pause of T before the first request of each batch after the first gives a schedule it serves: `consumed_batch_ready` (each batch is finished by its requests, counted from the take of the previous batch's last state), `first_batch_ready` (the warm-up), `pause_active` (what is active at an instant after a pause was active together at one instant before, so no checked peak rises) and `pause_keeps_order`. The runtime is then at most the VM's plus ⌊(R − 1) / b⌋ · T: `service_check batch` (`Factory_batch`) computes it from the verdict's runtime and its `magic |CCZ>` count. This bound is not the VM's verdict; the VM checked the schedule before the pauses.

### Several contracts

The factories are separated by construction: F means F factories of *every* supply contract, and each is charged for the whole run. All requests share one `factories` peak, so each contract's own windows also have a peak of at most F, and the lemma applies to each. This overcharges a mix of states in qubits and services; it does not undercharge. A plain contract in the same listing keeps its own hold in that peak, as before.

### Where an interval could be lost

The actual risk is a window that the summaries undercount. The window extends the frame's finish, so:

- a call whose declared span is shorter than its window is refused (`CALL_SPAN`), and otherwise the caller's box over the span holds the window;
- a loop's summary charges overlapping trips over the trip's whole span, which can count too many, never too few (`loop_over_approximates_the_limit`);
- `case` arms join at the larger arm, and a guard is charged as taken.

Each of these is a negative case in `ftq_vm/ocaml/test/cases/factory_supply.cases`.

### Trust boundary

- **Rejection and rates are machine values.** A rejecting factory is declared through its effective P and L. The VM checks the rate they imply under a deterministic schedule; it does not prove the tail of the rejection process, and a run can stall. `service_check` (`Factory_yield`) is an evaluator of that assumption, not part of the verdict.
- **A stored state's idling error is not charged.** A finished state may wait a long time in its factory. The contract's `error_rate` must cover that wait: this is an assumption on the input, and the VM cannot see it.
- **The factory is still a contract.** Its circuit is not compiled, and `error_rate` is charged per request as before.
- **The warm-up assumes** the factories can run before the program's first operation, with their qubits already counted.

### A wrong input

A burst above F in P is refused with `CAPACITY_NOT_ADMITTED`. A contract that omits one of the two fields is refused. A machine too small for the constant load is refused with `CAPACITY_NOT_ADMITTED`, and a `spec program` that omits the warm-up or the workspace with `PROGRAM_BUDGET`. A declared L or P below the factory's true values makes the figures wrong: the VM cannot see this, as with every machine value.

### What the rule buys

Little, in this sound form. A request that nothing delays already overlaps earlier work, and factories make one state per latency either way, so the rate is the same as under the old rule. The rule shortens a pipelined cell by what the old hold cost it, and it adds two periods at the ends: the warm-up and the last window. A sequence of unpipelined calls gains nothing, because each call's span holds its window. On the small chain of `compiler/test/factory_supply.ml`, the pitch falls from 20,501 ns to 16,907 ns, and 6 cells are slower overall while 200 are faster. The large gains measured earlier with factory latencies set to 1 µs came from assuming a rate that no VM check held.

## Rule 3: the idle cadence

```
spec maintenance:
  resource { block_qubits: 729 total, measure_qubits: 728 total, ..., round: 1003000 ns, idle_period: 8000000 ns }
  round_body surfaceRound(0, 0, 0)
```

This rule answers Zhou2025's finding F30. The paper runs a stored block's syndrome rounds every 8 ms, and a block in use about every 1 ms. Added 2026-11-02.

### Why the existing model cannot express it

- `round` must equal the round body's span (`MAINTENANCE_ROUND`), and every data block is charged one round per `round` for the whole run (`location.block_rounds` is the block volume over `round`). An 8 ms `round` would need an 8 ms round body, and it would count a block in use at 8 ms too. That is fewer rounds than the paper runs.
- A phase (`spec maintenance.<phase>`) adds one round every `period` on top of the base rounds. It never replaces them.
- `maintenance@<Code>` contracts divide the register statically. A block that moves between storage and computation would be charged the storage cadence while it computes, and nothing ties a code to idleness.
- Under `maintenance explicit`, the rounds are operations of the listing. The VM checks only that the round gadget is called once on the data register. It does not check that every block gets rounds, or how often.

So the cadence needs a rule of its own.

### What it adds

- The field `idle_period` P, in ns. It goes on `spec maintenance` only: one code, no phases. `spec inputs.maintenance` may restate it. On any other contract it is `SPEC_FIELD`.
- These are refused with `IDLE_MAINTENANCE`:
  - P ≤ 0;
  - no `round`;
  - P below `round`;
  - phases or per-code contracts;
  - no `round_body`;
  - a round body whose block does not start at a multiple of `block_qubits`.
- P is a model input. No round body verifies it. Under `--require-specs` it is restated in `spec inputs.maintenance` and pinned by the machine file, like every such maintenance field: `UNCHECKED_FIELD` if not, `MAINTENANCE_INPUT` if the restatement differs. The paper's 8 ms enters as a machine input, not as a VM constant. The verdict's `maintenance_rounds` lists it under `input_fields`.
- New fields under `location`:
  - `idle_period_ns`;
  - `idle_checked`;
  - `block_idle_ns`;
  - `idle_stretches`;
  - `idle_blocks_never_used`;
  - `block_rounds_idle`;
  - `block_rounds_active`.

  `block_rounds` keeps its meaning: every round at the active cadence.

### How a block is found idle

Block j is data[j·b, (j+1)·b), where b is `block_qubits`. It is busy over [at − slack, max(at, until)] of every action of the program's frame that names one of its qubits:

- a statement's operands, including a route's;
- a child's windows and unwindowed borrows.

These are the inputs of the qubit checker at the program frame, so they cover every structure:

- a loop's window spans all its trips;
- a guard counts as taken;
- a `case` joins its arms;
- a late region of a loop with a bounded step is lowered by its extra slack;
- a frame whose base moved exports its uses from a lower bound of their time.

A site with a symbolic address makes every block busy over its interval.

An idle stretch is a gap between busy intervals, or between one and an end of the run. For a stretch of s ns:

- it removes n = ⌊s / `round`⌋ − 2 active rounds, keeping the round into active service and the round out of it;
- the block is stored over the removed rounds' time, n · `round`, and is counted ⌈n · `round` / P⌉ idle rounds;
- the rest of the stretch stays active;
- a stretch with n ≤ 0 stays active throughout and is not counted.

`block_rounds_active` is `block_rounds` less the removed rounds of every stretch, and `block_rounds_idle` is the sum of the idle rounds. `idle_stretches` counts the stretches with n > 0, and `block_idle_ns` sums their stored time.

The counts have three properties, for P ≥ `round`:

- **Monotone active count.** n only grows as a stretch grows or as two stretches join, so a finer view of the same run never counts fewer removed rounds. The compact form's active count is therefore never below its written-out twin's.
- **Monotone total.** n − ⌈n · `round` / P⌉ also only grows as a stretch grows or as two join, so the compact form's active plus idle rounds is never below the twin's either.
- **Coverage.** The idle rounds cover the stored time, so active + idle · P / `round` is at least `block_rounds`: no part of the run goes uncounted.

The fourth review proposed ⌈(s − 2 · `round`) / P⌉ idle rounds per stretch, the whole interior. That count keeps the active count monotone but not the total. With P = `round` = 200 ns, one stretch of 1,300 ns gives 4 removed and 5 idle rounds. The same stretch split by a 100 ns use into two of 600 ns gives 2 removed and 2 idle: one round fewer in all for the coarser view. The fuzz found 15 such programs in 145, all with P = `round`. Counting the stored time n · `round` instead never undercounts.

Two conventions are conservative for V_active · ε_round + V_idle · ε_idle, where both counts are upper bounds, and they are kept:

- a guard counts as taken, so a guarded use splits a stretch (`r4_p01_guard_split` against `r4_p01_not_taken`);
- idle time is measured to the upper-bound runtime (`r4_h01_bt_tail` against its realisation `r4_h01_at_T1`).

`block_idle_ns` is therefore not a figure to report as achievable storage time. Only the two counts are results.

Other points:

- The run's end is the program's own. A factory supply's warm-up counts as active.
- Patch allocations (`request_ancilla … patch`) are always active.
- Without allocation admission (`--bounds-only`) no actions are kept: `idle_checked` is false, and nothing is idle. A sweep that would exceed 5 × 10⁷ (segment, use) pairs gives up the same way.

### What stays at the active cadence

- Services: each block's load is still charged for the whole run, as before. An idle round needs no more than an active one, so the rounds that run are covered.
- Classical memory: the decoder buffers and the stream peak.

### Why it is sound

The qubit checker relies on the same intervals. A use outside them would be one the checker could not see, and every interval is a lower bound of its use's start and an upper bound of its end. Each reported stretch therefore lies at least one round away from every real use of the block, whatever the realisation of a bounded table. The counts bound the rounds the machine runs on the schedule the VM certifies: the idle cadence inside the stretches, and the active cadence elsewhere.

### Trust boundary

- **Where a block lies.** The VM takes block j to be data[j·b, (j+1)·b). It checks that the round body's block is one of these. That every block of the program lies so is up to the compiler: Zhou2025's listing addresses `data[729*i + …]`. A listing whose blocks straddle these ranges would be misjudged.
- **The cadence is the paper's premise.** The VM does not derive that a block may wait P between rounds. It only counts the rounds. The success model must charge an idle round its own error (below).
- **Precision.** A child's uses of one piece are one window, so a call or a loop shows no idle gap inside it. A block is idle only across gaps at the program's frame.

### What the rule buys

On the cases, `idle_counts` has 4 blocks, round 200 ns and P = 1000 ns. It gives 40 idle rounds and 11 active, against 202 at the active cadence.

The structure cases show the limit:

- `idle_call`: the gap inside each call is lost.
- `idle_loop_hull`: no block is idle inside a loop, 0 idle rounds against 120 written out.

On Zhou2025 the program's frame is one call (`zhRecycled`). Every block that call names is therefore busy from its first use to its last, and only the ends of a block's lifetime can be idle. The paper's listing was not run (owner's rule: no full-paper runs).

### Changes this rule needs elsewhere (made 2026-11-02, round 4)

- **Compiler.**
  - A machine file whose `spec inputs.maintenance` declares `idle_period: P ns` gets the field on `spec maintenance`, and the compiler lists it among the required machine inputs (`Sysc_machine.idle_period`; `docs/design/QEC_TO_SYS_PASSES.md`, "The storage cadence"). A phased code is refused with it.
  - The QPPM option `root-inline` (`compiler/lib/qppm_passes/root_inline.ml`, test `compiler/test/root_inline.ml`) lays the program's frame as its phases: the program body's calls become their gadgets' bodies, `FORMALRV_ROOT_INLINE_DEPTH` levels. It reaches only the program frame: a loop there is still one window per block over all its trips. At the paper's point the frame is `zhRecycled`'s loop over the exponent windows, so idle stretches inside it stay invisible until the VM keeps several windows per piece (a VM change this rule does not make).
  - Measured on Zhou2025's own `gLaRunwayAt` (bits = 8, d = 27, the small point's recipe, `RESOURCE_VALIDATED`, `--require-specs`, 8-ms machine input): without `root-inline`, 97,174 active and 106,370 storage rounds against 944,854 at the active cadence (179 stretches; 80 blocks of the point's layout are never used); with it, 96,031 and 100,888 against 899,967 (187 stretches), and the runtime 7,373.4 → 7,013.3 ms, since the program frame then schedules the three phases itself. Under factory supply: 7,539.5 → 7,179.3 ms.
- **Lean success model** (`FormalRV/Descent/Passes/Noise/IdleCadence.lean`, `FormalRV/Audit/Zhou2025/Semantic/Compilation/IdleCadence.lean`).
  - Today: L = Σ_k V_k ε_k, with V the location count (`block_rounds`) and ε the error of one round at distance d.
  - With the idle cadence: V_active · ε_round(d) + V_idle · ε_idle(d, P) (`idleSplit`, `idleSplit_budget`), where ε_idle is the logical error of one storage round after P of idling. ε_idle is a separate premise, the paper's storage error, and is never ε_round.
  - `idleSplit_ge`: with the VM's coverage V ≤ V_active + V_idle · P/R, once a storage round's budget is at least P/R active rounds', the split charges at least the all-active budget. Zhou2025 states no storage error; both readings of its "idle error comparable to gate errors" give ε_idle ≥ 1.73·10⁻¹⁴ (its Eq. (4) CNOT step), and at that premise `zh_idle_not_cheaper` holds: the 8-ms cadence cannot raise the stored row's success bound. What it saves is syndrome rounds, which no runtime or success figure prices.
  - Using `block_rounds_active` with ε_round and dropping V_idle would be more generous than the paper. A row without an ε_idle keeps `block_rounds`.

### Tests

- **Cases.** `ftq_vm/ocaml/test/cases/idle_cadence.cases` holds 39 cases:
  - the counts;
  - the opt-in;
  - `--bounds-only`;
  - every refusal above;
  - the model input;
  - a moved base, a bounded step, a call, a guarded `case`, a loop, a supply and a route, each with its written-out twin;
  - the fourth review's `r4_*` listings: `r4_j01` (a call with a tiny gap) and `r4_j02` (a loop of tiny gaps), each with a twin that now counts the same; `r4_j03`, whose active count is `block_rounds`; `r4_p01` with its control; `r4_h01` with a realisation.
- **Fuzz.** The differential fuzz (`fuzz.py idle`) generates programs with:
  - step loops, including steps read from bounded tables;
  - `every` loops, moved bases, calls, guards and `case` arms.

  It checks every reported stretch against the uses of the unrolled program, at a random realisation of each table. It also compares the counts with the written-out twin's, the twin padded with a decode to the compact form's horizon: active at least the twin's, active plus idle at least the twin's, and active · `round` + idle · P at least `block_rounds` · `round`. Under the current count, over 6,000 programs, 2,707 were accepted, 1,722 of them with bounded steps. About 261,000 stretches on used blocks were checked, none came within one round of a use, and all three properties held in all 2,707. (Under the first count, 6,000 programs, 2,730 accepted and about 294,000 stretches, also with none near a use.)
- **Mutants.** The fuzz flags two mutants of the VM. These were built from the first count; where a stretch lies is unchanged since.
  - with the children's windows dropped, 102 of 109 accepted programs are flagged;
  - with the late regions' lowering and the frame's slack both dropped, 53 programs are flagged.

  Dropping the frame's slack alone is not flagged, and that is correct. In these programs the program frame's slack comes only from late regions, whose windows are already lowered by it. Subtracting it again costs precision, not soundness: `idle_bounded_step_verdict` loses block 0's gap between trips 0 and 1.
- **Corpus.** The 626 listings keep every verdict and location figure, with and without `--require-specs`.

The fourth independent review covered this rule. It found no invalid listing accepted, and one counting defect: each stretch added an active round, so `block_rounds_active` could fall below its written-out twin's, or exceed `block_rounds`. The count above replaces it.

## Older record defects fixed in the same edit

The second review found that these rules' windows inherited defects of the record checks, and that plain records had them too, in listings with no new syntax. Each made the VM accept a program it refuses written out. All tighten: where the prover cannot show a read and a write apart, the loop is partitioned or the listing refused, as `VM_RECORD_READINESS.md` says.

| Defect | Listing, as a case | Fix |
|---|---|---|
| A read in a frame whose base moved was laid later than it really reads, so its first time was not a lower bound | `c01_rec_read_moved`, `a02_base_trip`, `a08_call_lifted` | What a frame exports is widened by its own base's slack (`rec_event.rslack`), the laid position less a lower bound of the real one. Comparisons inside the frame keep the laid clock, on which its statements keep their order. |
| A step loop's last trip was taken to start one `width` before the horizon, though its step may be shorter | `c02_rec_write_hull_short_last`, `a18_step_hull_short_last`, `a19_step_read_hull_short_last` | The last trip starts at most one shortest step before the horizon, and no time of a trip exceeds the horizon. This also applies to qubit windows, which had the same defect. |
| A guard read at its earliest arm only, for a body that starts with a `case` | `c03_rec_case_under_guard`, `a30_case_under_guard`, `a30d_table_arm_guard`, `a30b_abstract_arm_guard` | A guard's read now runs to the first operation its body surely executes (`summary.first_off`), the latest of a `case`'s arms. A body with none known reads through its end. |
| Update windows and multiples of a period | `a06_update_in_moved_trip`, `a20_gap_base_update`, `a22b_bounded_step`, `a38_deep_step_in_call`, `a09_uniform_step`, `a10_uniform_case`, `a39_nested_step_every` | Specific to `ports.fw`. A window's issue is a lower bound, and trips are laid at multiples of a period only for a declared `every` with an exact period. |

The second round of review found six more, fixed the same way and kept as cases:

| Defect | Listing | Fix |
|---|---|---|
| A step loop read from a bounded table checked each trip's width, not where its events sit from its origin, and was laid at the upper step, so real earlier trips overlapped | `bm3`, `bm3x`, `bm5`, `bm6`, `sb1` | Every trip's events, at every table value, must lie within the shortest step from its origin (`STEP_FIT`), so no two trips overlap. The loop keeps its hull for exports and gives up the services and memory staircases, whose trip starts are upper bounds. The per-trip step path makes the same width-only check but absorbs every trip at its exact time as a statement of its own, where the enclosing frame compares it with every other: harmless there. |
| Residue classes kept the first class's `first_off` | `r2`, `r3`, `r4` | No first operation is known for the merged classes. |
| A `case` whose selector may take a value with no arm counted an arm as sure | `u1`, `u2`, `u3`, `u4` | A selector with a value, or a bounded interval, that no arm covers makes the case optional; so does a selector bounded by an input table. |
| Qubit windows, borrows and allocation windows in a frame whose base moved were not widened | `q1`, `q5`, `q6` | As for records: every action carries its frame's slack (`frame_action.aslack`), and an exported use starts by that much earlier. |
| Maintenance contract fields, and every gadget contract field, were read in the walk's scope, where a loop binder shadows them | `m3p`, `m2` | Every contract field is read in its contract's own scope (`with_contract_scope`): its formals and the globals. |
| Table updates in a maintenance round body escaped rule 1 | `rb2` | Refused: a round body may not update the frame table (`MAINTENANCE_ROUND`). |

The third round found five more. The cases are named `r3_*` in `frame_table.cases`, `record_windows.cases` and `factory_supply.cases`.

| Defect | Listing | Fix |
|---|---|---|
| A `case` join was cached by its line alone, so a gadget walked first with every arm sure kept that `first_off` when a later call could miss an arm | `r3_cj1`, `r3_cj1b`, `r3_cj2`, `r3_cj2b` | The cache is keyed on the line and on whether an arm may be missing. |
| A loop whose step reads a bounded table and is split into trips or regions was laid at the upper step, so a late region really starts up to `(first − lo) × (upper − shortest)` earlier. Its windows were not lower bounds. | `r3_bs2` (qubits), `r3_bs3` (frame table), `r3_bs4` (ancilla bandwidth), `r3_bs5` (supply), `r3_fz_decoders` (decoders, found by the reviewer's fuzz) | Each late region runs with that amount as extra slack. Frames, qubit windows, records, reads, update windows and decode windows are lowered by it, and boxes and services start at the lowered time. The memory and services staircases are off for such a loop. The regions of one loop share an owner, so a region is not compared with a lowered copy of its neighbour. Storage the region gives back keeps its laid window. |
| A streamed decode in a frame whose base moved charged its window from its laid time | `r3_sd4` | The window and its `DECODE_WINDOW` check start at the laid time less the frame's slack. |
| In a table listing a round body could still hold a plain targeted update, an update with no targets, or one reading a record | `r3_rb_a1`, `r3_rb_a3`, `r3_rb_a3b` (control `r3_rb_a0`) | In a listing that declares the table, any `pauli_frame_update` in a round body, or in anything it calls, is refused (`MAINTENANCE_ROUND`). |
| A contract field read in its own scope still saw the walk's pins, so a maintenance field that reads a bounded table took the value pinned at one step | `r3_mp1` (realised `r3_mp1r`) | `with_contract_scope` clears the pins too, and `spec_value` and `spec_time` read every field in that scope. |

Each listing was accepted before, though a written-out twin or a realisation at one table value is refused, and each is now refused. The twins that are short enough to write are cases too: `r3_cj1w`, `r3_sd4w` and `r3_bs2r`. The reviewer's `r3_fz_decoders` reported 2 decoders where its written-out twin `r3_fz_decoders_written` needs 3; it is now refused, because the lowered trip meets a qubit window. `r3_bs4` is accepted: the late trip's ancilla bandwidth is charged from its lower start, and it still fits. `r3_mp1r` is accepted at one realisation, where the field has one value.

### A false refusal of the second round's fit, fixed

The `STEP_FIT` of the second round refused `trip-clocks`' frame fan, which the stored Gidney2025 and Gidney2025Fixed listings each hold twice:

```
for 0 <= k < 64 step 40*(Tanf[..]/2^j%2) ns:
  for 0 <= g < Tanf[..]/2^j%2 every 40 ns:
    @t ns  pauli_frame_update  Z data[..]
  for 0 <= e < 1 - Tanf[..]/2^j%2 every 0 ns:
    skip
```

At a table bit of 0 the step is 0. The body's count is the same pinned bit, so that trip runs nothing. Its body still entered the extent, starting at the frame's clock 0, so the reported span ("5,681,934 ns from its origin") was measured from the frame and compared with a shortest step of 0.

Now a choice whose trip runs no operation, no service, no storage and no port is left out of the extent and out of the shortest step it is compared with. This is sound: a trip with no events overlaps nothing, and between two trips that run lies at least the earlier one's own step, since steps are naturals. The shortest step of all, 0 here, still bounds how early a late trip really starts.

Cases in `record_windows.cases`:

| Case | Expected |
|---|---|
| `r4_fan`, its twin `r4_fan_written`, and `r4_fan_after` | accepted |
| `r4_fan_lowered`: a use that meets trip 0's update when the later trips run nothing | `QUBIT_BUSY`, as its twin |
| `r4_fan_other_bit`: the count reads another table | `STEP_FIT` |
| `r4_fan_unconditional`: an update on every trip | `STEP_FIT` |
| `r4_fan_both_run`: both values run at different offsets | `STEP_FIT` (the second-round rule); its twin is `QUBIT_BUSY` |

On the g25b group's small-point listing `e0` this VM gives `RESOURCE_VALIDATED` at 90,455,357 ns, its contract. Its `v3` passes the fit and then meets the frame-ledger defect that group fixed in the compiler.

Step loops whose step reads a table in the stored audit listings (a grep):

- Only Gidney2025 and Gidney2025Fixed hold a step read from a universally bounded table: `Tanf` fans of the form above, two in each main listing (6 and 2 over all their listings), which the fixed check accepts.
- The others read `synth*` and `rv*` tables, which the stored inputs give as concrete values, not bounds, so this check does not apply to them: Beverland2022 21, CainXu2026 18, Gidney2025 12, Gidney2025Fixed 4, GidneyEkera2021 14, GidneyEkera2021Fixed 28, Jacinto2026 40, Pinnacle 1, Textbook 7, Zhou2025 8.

### A false refusal of the frame's slack, fixed (issue #28; owner's approval, 3 November 2026)

The second round widened every exported use of a frame whose base moved by the frame's slack (`q1`, `q5`, `q6`). The slack is the laid base less a lower bound of the real one. That lower bound is `sinterval` of b − ib over the region, and after an inner loop whose span is a nested table sum it can lie far below the base's least value. Then a later use is widened to before the loop itself. In z4, Zhou2025's readout loop cut to 15 lines, the bound is 1,010 ns low. The trip's measurement of data[0] was widened to −910 ns, onto the H that holds data[0] over [0, 100). The VM refused at the loop with `QUBIT_BUSY`, though no two operations overlap. On Zhou2025's listing the window starts 222.1 s before its readout loop. Records had the same defect: a guard's read was widened to before the write it reads (`RECORD_NOT_READY`).

The fix bounds the base from below by structure as well: no base lies before the start of the statement that first moved one (`first_moved`). The slack is therefore at most the laid base less that start. Every user of the slack gets the tighter value:

- qubit windows, borrows and allocation windows (`frame_action.aslack`);
- records (`rec_event.rslack`);
- streamed decode windows;
- a step loop's fit;
- the idle cadence.

Each uses the slack only as a bound of how much earlier than laid an action may run, so a smaller bound that still holds keeps each of them sound.

Why it holds, in the frame's own clock, whose oldest base is the inherited one (ib, laid at ilb) or the frame's 0:

0. **No value is negative.** Every value of the language is a natural number: subtraction stops at 0 (`@(100 - 200) ns` is `@0`), and a negative table value is refused (`INPUT_VALUE`). So every offset, step, span and duration is ≥ 0.
1. **The first move is exact.**
   - A call that moves the base is declared from the oldest base at an offset c ≥ 0 (`CHAIN` refuses c < 0). Its laid start ilb + c is where it really starts, ib + c.
   - A loop or guard that moves the base is laid at its child's earliest event (`child.start`). That event is exact, or pulled earlier by the child's late regions, which only lowers the floor.
   - A gap base is laid only in a frame with no base at all. It is at least the lower bound it was laid from, which is what `first_moved` keeps for it.
2. **Bases never go back.** Every later move comes from a statement declared from the newest base at an offset ≥ 0; a statement declared from an older base never moves the base.
   - The guarantee is the end-of-statement check in `advance`: a move is made only when the statement's duration is at least `before − time` at every point of the region, where `before` is at least the newest base's laid end.
   - `STEP_FIT` is not what guarantees it. The per-trip path skips `STEP_FIT` when a trip's end is symbolic.
   - The first move needs only a duration ≥ 0, which point 0 gives.
3. **Hence** b − ib ≥ `first_moved` − ilb ≥ 0 at every point of the region. (lb − ilb) less the larger of the two lower bounds is still at least the laid-minus-real of every statement of the frame, since the newest base's is at least an older one's, as before. The fallback for a difference with no interval, which assumed b ≥ ib, takes the same floor.
4. **Inherited bases.** A child walked with its parent's base measures its own slack against that base, and the parent widens the child's ports by its own slack. Each floor is stated in its own frame's terms, so they compose as the two slacks did (`i28_guard_inherited`).
5. **Late regions.** A late region's `extra_slack` is added to the slack as before and is not floored. Its windows keep `lowered`, which already stops at 0.

A floor at the frame's own start would not clear z4. The loop's trips start at clock 0, as the H does, and only the start of the inner loop, 100 ns, clears the H. The rule keeps the widening of uses that really run earlier than laid but after their frame's start (`i28_call_moved_overlap`), and of a use at the floor itself (`i28_floor_overlap`).

Cases in `record_windows.cases`:

| Case | Expected | VM of record |
|---|---|---|
| `i28_z4` and its twin `i28_z4_written` | accepted, 3,520 ns | `i28_z4` refused |
| `i28_z4_overlap` and its twin: the H ends at 101 ns, after the inner loop's first use | `QUBIT_BUSY` at the loop | refused at the H |
| `i28_z3`: the same under a guard and a frame update | accepted, 4,200 ns | refused |
| `i28_floor` and its twin: no inner trip at i = 0, so the measurement is at the floor itself | accepted | refused |
| `i28_floor_overlap` and its twin: the H ends 1 ns after the floor | `QUBIT_BUSY` | refused at the H |
| `i28_guard_read`, `i28_guard_read_floor` and its twin: a guard's read in such a loop | accepted | `RECORD_NOT_READY` |
| `i28_guard_read_floor_late` and its twin: the decode completes 1 ns after the floor | `RECORD_UNDECODED` | `RECORD_NOT_READY` |
| `i28_call_moved` and `i28_call_moved_overlap`: in a call, a use laid at 500 ns runs at 300 ns, after the call's start at 200 ns | accepted at 200 ns; `QUBIT_BUSY` at 201 ns | the same |
| `i28_guard_inherited` and `i28_guard_inherited_overlap`: a guard walked with a moved base moves it again | accepted at 200 ns; `QUBIT_BUSY` at 201 ns | the same |

Checks:

- The `ftq_vm/ocaml` dune tests pass (3,698 rows and cases).
- `vm_equiv` against the VM of record moves no verdict on the fixtures, the 1,002 case listings, or the 560 listings of `FormalRV/Examples` under 1 MiB.
- A differential fuzz writes each program out at its numeric times. It ran 1,800 programs in z4's shape: an inner loop of calls with table spans, its trip count growing with k, and the use inline, under a guard or in a call. It ran 1,800 more with one table sum, including guard bodies that move the base again.
  - No program the draft accepts is refused written out.
  - In z4's shape, the VM of record refuses 789 of 1,198 valid programs, 157 of them with every H ended before the loop, and 107 with `RECORD_NOT_READY`. The draft refuses 501, none of either kind. Its remaining refusals are inside the loop's span: the hull of a window over all its trips, and the widening still left between the floor and a use that really runs later.
  - With the widening removed, the same fuzz finds 15 false acceptances in 600 programs.
- **The independent adversarial review** found no false acceptance.
  - **The floor itself:** a probed copy of the VM checked the floor at every base move and every slack: about 40,000 checks, none below the real b − ib.
  - **Its fuzz:** about 10,700 programs, each with a written-out twin. They covered nested table sums, guards and calls as movers, second moves, calls longer than their body, loops with no trip, statements declared from the older base, and gap bases in `every` loops. The case suite and 25 hand-built listings were run too, including `case` arms and three levels of inherited, re-moved bases.
  - **Precision:** no program the VM of record accepts is refused by the fix. 62 that it refused are accepted, all valid when written out.
  - **What it changed here:** points 0, 1 and 2 above, the argument corrected as it asked.
- No paper's listing was run with this rule before its install. The paper-scale probes on #28 (Jacinto2026's stored figures exactly, Beverland2022 past its refused line) used the widening removed, not this rule.

### Not covered by either review

The two reviews and the fuzzers exercised records, the frame table, qubits, gates, factories and the supply in step, `every` and residue loops, moved and gap bases, `case`, guards and calls. They did not cover the following, which the rules touch or sit beside:

- memory tails (`--memory-tails`) and the memory staircase;
- exact footprints (`exact_footprints`);
- classical-memory figures (`--classical-memory`), beyond one case;
- maintenance phases (`spec maintenance.<phase>`) and several codes' contracts;
- streamed decodes and their windows, beyond the moved base of `r3_sd4`;
- parity families;
- routes and the `gate_without_route` finding;
- abstract table arguments and abstract `case` selectors, beyond one case;
- the 64-window cap of `ports.fw` and of read ports, where windows merge;
- gadget service windows (`service_window`);
- recursion and recursive contracts;
- `RECORD_REWRITTEN` and `--record-order`, and the other protocol findings, which leave out the two frame registers.

What this may cost: a stored listing that reads a record right after a step loop's window, or in a moved frame, against a write of the same bits, could now be refused. `vm_equiv` on the fixture corpus shows no change, but no paper's listing has been run. A differential fuzz compares each accepted program with its loops unrolled, for step loops of varying spans, moved bases, nested step under every, `case` under `when` and calls hiding each; its record form finds accepted-but-refused programs in the VM before these fixes and none after. A few of the shapes it found are cases in `ftq_vm/ocaml/test/cases/record_windows.cases`. After the second round: 8,000 programs in record, table, liveness and qubit forms (the qubit form places a use on a qubit of the unrolled program, and finds accepted-but-refused programs in the VM before these fixes), the second reviewer's generator in four modes with residue-class loops and absent `case` arms switched on (2,757 programs), and the old VM against the new on the 626 listings under `FormalRV/Examples` and the fixtures, with and without `--require-specs`: no accepted program is refused written out, and the 626 listings keep every verdict and figure. After the third round the same checks were run again: 6,000 programs in the four forms, the reviewer's generator in four modes (1,965 programs, its bounded-table mode included) and the 626 listings against the VM of `ca0a837f8`, with the same result.

## The compiler

- `software-frames` prints `pauli_frame_update  table <targets>` (`Sys_ast.PauliFrameTable`). The K6 and C6 walks leave a table update's targets out of what the operation holds (`Sys_ast.held_sites`).
- `factory-supply` (`Sysc_machine.factory_supply`) matches rule 2: the request holds for D, `place_op` charges the slot over P, the request's workspace goes, the carried load comes off every service through `background_reserve`, and the program contract gains the factories' qubits and the warm-up. A machine whose contract declares a supply must be compiled with it, and P < L is refused here as in the VM. It does not go with `late-requests`, which moves a request by a latency it no longer has.
